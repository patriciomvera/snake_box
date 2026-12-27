import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 110016824881924623630630988) (lf 882793497424855054) (lf 57349)) (node (lf 12550660251) (lf 3326271) (lf 6936804531906789441586) (lf 12550660251)) (node (lf 4094107701) (lf 837764092583575592) (lf 4094107701) (lf 4094107701)) (node (lf 8707854109071898132620) (lf 1071979316391034894) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 79791760605869320014209030) (lf 132507057856689) (lf 7231970434992514236436) (lf 79791760605869320014209030)) (node (lf 10847144912193109417990) (lf 3178869) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 94300641405253634983526424) (lf 6863008545114027376684) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728707) (lf 950363986925699122) (lf 1728707) (lf 1728707))) (node (node (lf 113810124972175) (lf 8389615675) (lf 1071960076145508412) (lf 113810124972175)) (node (lf 4094009357) (lf 9150359758868735950864) (lf 4094009357) (lf 4094009357)) (node (lf 34638576148511) (lf 136347898544180) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 801728703729385480) (lf 1827037) (lf 1827037))) (node (node (lf 46732801155093) (lf 3293461) (lf 8781713119864653971494) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 1116976278525083672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933703852101) (lf 131949851967552) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 1335431) (lf 1080994217999302828) (lf 7010609502809062080526) (lf 1335431)) (node (lf 14832607373) (lf 3391821) (lf 7010609525898806263864) (lf 14832607373)) (node (lf 65425170161703) (lf 116553870114856) (lf 65425170161703) (lf 65425170161703)) (node (lf 131405532717255) (lf 116010826072120) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 1006739467) (lf 16577880243) (lf 855775199403425830) (lf 1006739467)) (node (lf 57727112241161) (lf 3244417) (lf 57727112241161) (lf 57727112241161)) (node (lf 94905178124558541550665754) (lf 819750793988456494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002017000365523092) (lf 1044957721713770556) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 26939175854093) (lf 8523849841) (lf 1099005863165591656) (lf 26939175854093)) (node (lf 1062946280693907596) (lf 900799095143661584) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 105015844192430) (lf 100064014860342) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321741) (lf 7674593206973476683784) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080563219) (lf 3309861) (lf 7010609518202224869418) (lf 2080563219)) (node (lf 35737416605713) (lf 783713199668396062) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107132035269) (lf 112158642536524) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 765699906978791436) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4630683653) (lf 1080995317913796814) (lf 936836693356052500) (lf 4630683653)) (node (lf 87421577519247) (lf 3408215) (lf 8781505966376422457404) (lf 87421577519247)) (node (lf 100617327796375) (lf 8322023464) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750412305) (lf 1004403883113906214) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 9887797105876965343236) (lf 1117027414004498644) (lf 1071950180540858410) (lf 9887797105876965343236)) (node (lf 10994736874783114616842) (lf 131954482479168) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 102816351084699) (lf 95665968349230) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 5239505895649074839560) (lf 1728711) (lf 1728711))) (node (node (lf 97316511015053) (lf 8121098305) (lf 6789203551122010554406) (lf 97316511015053)) (node (lf 25841409253391) (lf 918813497277120528) (lf 25841409253391) (lf 25841409253391)) (node (lf 614467) (lf 102262903668794) (lf 614467) (lf 614467)) (node (lf 876645) (lf 7674638242969750470664) (lf 876645) (lf 876645))) (node (node (lf 10330573028832560988180) (lf 3440943) (lf 7231925414389403238448) (lf 10330573028832560988180)) (node (lf 132503030833297) (lf 783713205037154334) (lf 132503030833297) (lf 132503030833297)) (node (lf 5302231115) (lf 131949851967584) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 6789167508031340363788) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 11208302727) (lf 62129856716849) (lf 6789194534027151147028) (lf 11208302727)) (node (lf 6778363945) (lf 3228009) (lf 9002947961154144174142) (lf 6778363945)) (node (lf 66524816023607) (lf 1117024657037197352) (lf 66524816023607) (lf 66524816023607)) (node (lf 114912858316945) (lf 1044951123436044330) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 13758734477) (lf 113643491687329514818043960) (lf 936846589766008882) (lf 13758734477)) (node (lf 3288703019) (lf 6346391609265000529936) (lf 3288703019) (lf 3288703019)) (node (lf 11658900734477227950124) (lf 109959619084340) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 5973286937) (lf 7674485120582419595272) (lf 5973286937) (lf 5973286937))) (node (node (lf 114910844559497) (lf 3293449) (lf 8560136018197622521894) (lf 114910844559497)) (node (lf 97318524477583) (lf 79173293932560) (lf 97318524477583) (lf 97318524477583)) (node (lf 8412670172896167502018) (lf 954876376337989696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 7674692286165279014920) (lf 1990891) (lf 1990891))) (node (node (lf 119309428072601) (lf 3408183) (lf 8781496952580097933360) (lf 119309428072601)) (node (lf 133603213631667) (lf 86869874835486) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724082885) (lf 1004417075240370184) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 7674692288364302270476) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 90119) (lf 110016824881924623227781164) (lf 1098966279539032078) (lf 90119)) (node (lf 10403094669) (lf 3522881) (lf 8707691962986127622194) (lf 10403094669)) (node (lf 7852204085) (lf 95661001654312) (lf 7852204085) (lf 7852204085)) (node (lf 61028331806735) (lf 950357387842568212) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 110511187370119) (lf 1085498367919587504) (lf 9002857866071852417044) (lf 110511187370119)) (node (lf 819750800901554310) (lf 3342709) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16644513974) (lf 94566322012204) (lf 16644513974) (lf 16644513974)) (node (lf 64327135043605) (lf 1044957721042681906) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 96217938911367) (lf 138004951548090) (lf 1062953976402378814) (lf 96217938911367)) (node (lf 103915728511147) (lf 783705506442493968) (lf 103915728511147) (lf 103915728511147)) (node (lf 69823216705567) (lf 927841584031465526) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 936836692550746120) (lf 1810587) (lf 1810587))) (node (node (lf 10182981059645083369476) (lf 3473689) (lf 6789194546121779052586) (lf 10182981059645083369476)) (node (lf 8781505959233624260750) (lf 900803493190172696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259970569) (lf 918844281589432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 5460875833932270125068) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 1597579) (lf 69826438094895) (lf 8707709957593427836942) (lf 1597579)) (node (lf 990895282853200012) (lf 3440975) (lf 8707709980683172020280) (lf 990895282853200012)) (node (lf 93696104730989123407757334) (lf 1116992771199516712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8781650092566125297862) (lf 122608298491966) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 9597722763) (lf 64329148440629) (lf 1062940782262845478) (lf 9597722763)) (node (lf 3825541129) (lf 10939760680) (lf 3825541129) (lf 3825541129)) (node (lf 105016045559963) (lf 927837185984954414) (lf 105016045559963) (lf 105016045559963)) (node (lf 729111) (lf 1062972120223285308) (lf 729111) (lf 729111))) (node (node (lf 44533509398543) (lf 8523817057) (lf 6494019617145101828134) (lf 44533509398543)) (node (lf 1433647) (lf 79171280175120) (lf 1433647) (lf 1433647)) (node (lf 35738356260921) (lf 102261024358458) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 6494019600652427411464) (lf 8389369933) (lf 8389369933))) (node (node (lf 10671562903) (lf 3227943) (lf 8707709972986590625834) (lf 10671562903)) (node (lf 62126769446953) (lf 900806791724859422) (lf 62126769446953) (lf 62126769446953)) (node (lf 128106595131529) (lf 113258019946574) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 855771899526365196) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 13221568645) (lf 1080995317645164718) (lf 1098966279941685268) (lf 13221568645)) (node (lf 8191210140627843104910) (lf 3318163) (lf 8707746011679214305340) (lf 8191210140627843104910)) (node (lf 7010591510958326464662) (lf 112156629106728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192781) (lf 1044951123167608870) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 9887797121270329483268) (lf 8523800631) (lf 846773497706807344) (lf 9887797121270329483268)) (node (lf 96218878664843) (lf 13087260736) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224227824150620029082) (lf 102258876825652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023647) (lf 6493884492663606050824) (lf 2023647) (lf 2023647))) (node (node (lf 114908697059465) (lf 3162371) (lf 8560090982201348735014) (lf 114908697059465)) (node (lf 61026049810447) (lf 927820696531877904) (lf 61026049810447) (lf 61026049810447)) (node (lf 1613893) (lf 918844280247222336) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 7674647250169005228040) (lf 942183) (lf 942183))) (node (node (lf 84122774184073) (lf 3211569) (lf 6936804530807277813808) (lf 84122774184073)) (node (lf 1080961229026328720) (lf 6863008537417445982238) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 13758980235) (lf 1117024657439916144) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 8707628891700623392780) (lf 136905372803273) (lf 136905372803273)))) (node (node (node (lf 13355835527) (lf 7584194641) (lf 8560081965106489327636) (lf 13355835527)) (node (lf 6778429485) (lf 3195245) (lf 6778429485) (lf 6778429485)) (node (lf 35737953542185) (lf 136347898544168) (lf 35737953542185) (lf 35737953542185)) (node (lf 132505178579145) (lf 1004403883784994864) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 25840603766799) (lf 136905641238745) (lf 1098976176351641650) (lf 25840603766799)) (node (lf 4094009387) (lf 711647914417700880) (lf 4094009387) (lf 4094009387)) (node (lf 1564735) (lf 954876376337989684) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 6272559592575707807752) (lf 14564368537) (lf 14564368537))) (node (node (lf 7674638247921714299016) (lf 3244301) (lf 7231979452087373643814) (lf 7674638247921714299016)) (node (lf 131403519221903) (lf 711652312329994264) (lf 131403519221903) (lf 131403519221903)) (node (lf 8412670172895966150788) (lf 113258019799104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 9002857859474782650376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7969822190145161576596) (lf 3178809) (lf 8707718983484380266544) (lf 7969822190145161576596)) (node (lf 1089973376620322978) (lf 918821191845249054) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 112713566560397) (lf 950356287794053132) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 7231979437793722482700) (lf 16846282987) (lf 16846282987))))) (node (node (node (node (lf 9518817189505810874372) (lf 132507057823949) (lf 8781397854696597929998) (lf 9518817189505810874372)) (node (lf 12684894357) (lf 3227973) (lf 8707709977384637136946) (lf 12684894357)) (node (lf 7852171285) (lf 95663954444328) (lf 7852171285) (lf 7852171285)) (node (lf 100949364644900102929432590) (lf 116009618112550) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110511187435657) (lf 1085497268139327664) (lf 9002866873271107174420) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16644513944) (lf 94566456492076) (lf 16644513944) (lf 16644513944)) (node (lf 134704738771141) (lf 1004407182856798264) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 6420178585566483398790) (lf 8389566525) (lf 1044942876427747396) (lf 6420178585566483398790)) (node (lf 130304812884139) (lf 79169132593168) (lf 130304812884139) (lf 130304812884139)) (node (lf 69823216607263) (lf 100063880151094) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 1098966279136378888) (lf 1728715) (lf 1728715))) (node (node (lf 10268876933) (lf 3440927) (lf 8707655929791062081578) (lf 10268876933)) (node (lf 26941189365777) (lf 83571339952152) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877768) (lf 109959485063240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 6936615359831718608908) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 872488965) (lf 110621361578709332567638062) (lf 747685509006147604) (lf 872488965)) (node (lf 10551960965571011592206) (lf 3293521) (lf 7674701319752812838968) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 102262903357480) (lf 135802102669491) (lf 135802102669491)) (node (lf 8781650092016033906830) (lf 122609506451536) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 11476787339) (lf 68727329169461) (lf 801734202898137130) (lf 11476787339)) (node (lf 57728186064937) (lf 107214061436974) (lf 57728186064937) (lf 57728186064937)) (node (lf 138001394393267) (lf 95665833639982) (lf 138001394393267) (lf 138001394393267)) (node (lf 581655) (lf 1004410481794383934) (lf 581655) (lf 581655))) (node (node (lf 44533509398537) (lf 8523620417) (lf 6567833615037838524454) (lf 44533509398537)) (node (lf 61026184060971) (lf 79173293441040) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362592313) (lf 102263037624378) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719))) (node (node (lf 12282159251) (lf 3457321) (lf 8560172049193664806954) (lf 12282159251)) (node (lf 91882494649641645491191848) (lf 86869874638878) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 128107668906121) (lf 113258154393678) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1062937482385784844) (lf 1908841) (lf 1908841)))) (node (node (node (lf 882786900221427845) (lf 7584211053) (lf 6936723450620822208532) (lf 882786900221427845)) (node (lf 10805829777) (lf 3473761) (lf 8781587031169715273788) (lf 10805829777)) (node (lf 9076653869361651826838) (lf 1080977167783411752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750363153) (lf 950357389318963242) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 13758472331) (lf 16577880247) (lf 1044931881311469616) (lf 13758472331)) (node (lf 102816082649227) (lf 13087260768) (lf 102816082649227) (lf 102816082649227)) (node (lf 1548349) (lf 116553870213172) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 7674476113383164837896) (lf 2023575) (lf 2023575))) (node (node (lf 88520417976457) (lf 3252619) (lf 7231952430489609371686) (lf 88520417976457)) (node (lf 61027123585039) (lf 1116971880478933008) (lf 61027123585039) (lf 61027123585039)) (node (lf 97926681115943859833552900) (lf 1117002666804314176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 7010591485112017682440) (lf 1892581) (lf 1892581))) (node (node (lf 101715094462601) (lf 3195187) (lf 8560118009296671146032) (lf 101715094462601)) (node (lf 32439284441139) (lf 819742002056183838) (lf 32439284441139) (lf 32439284441139)) (node (lf 8634004080183119200394) (lf 1004393985495842824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 7010555458514021908492) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 1122313) (lf 62129454063665) (lf 7010564470111323176980) (lf 1122313)) (node (lf 1315106070263562244) (lf 3162479) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 66524279119913) (lf 783720897457799212) (lf 66524279119913) (lf 66524279119913)) (node (lf 941365585509941392) (lf 1004406082808283184) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 81605370723237347941498886) (lf 1121531563521933528) (lf 1044936279357980728) (lf 81605370723237347941498886)) (node (lf 59927477723179) (lf 918813493921382416) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823350956091) (lf 1117009263874179124) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 7010429355525432049672) (lf 761931) (lf 761931))) (node (node (lf 1204243) (lf 3293455) (lf 8560172046994641551398) (lf 1204243)) (node (lf 105015105904783) (lf 83569326489624) (lf 105015105904783) (lf 105015105904783)) (node (lf 15503794375) (lf 116556554731584) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 9002866866674037407752) (lf 7047258181) (lf 7047258181))) (node (node (lf 1269787) (lf 3391803) (lf 8781532981377116962864) (lf 1269787)) (node (lf 3825639475) (lf 927828392979054622) (lf 3825639475) (lf 3825639475)) (node (lf 130306960662733) (lf 1004407179904008204) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 720657313769357326) (lf 15772246187) (lf 15772246187))))) (node (node (node (node (lf 1335429) (lf 1080994218402152620) (lf 7674638246268285353998) (lf 1335429)) (node (lf 14832607393) (lf 3375433) (lf 9002866889763781591090) (lf 14832607393)) (node (lf 31339772796967) (lf 95665967710248) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858300559) (lf 116010289201200) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 900803497552822404) (lf 16577896691) (lf 765703206855852070) (lf 900803497552822404)) (node (lf 7046766631) (lf 3441021) (lf 7046766631) (lf 7046766631)) (node (lf 33539064487979) (lf 918829986595897390) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002018649834406084) (lf 1004410481660166204) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7600842271574581174406) (lf 114852565098911132447113276) (lf 1062963872007028816) (lf 7600842271574581174406)) (node (lf 130304007577741) (lf 1116971880478572560) (lf 130304007577741) (lf 130304007577741)) (node (lf 105015911309471) (lf 1080963973644025910) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 6789149491433807593480) (lf 1663131) (lf 1663131))) (node (node (lf 1237015) (lf 3178789) (lf 8707664936990316838954) (lf 1237015)) (node (lf 62125695688721) (lf 954846690329395224) (lf 62125695688721) (lf 62125695688721)) (node (lf 110514274869385) (lf 954875277631717452) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 6493920523659648335884) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1409392645) (lf 132507192058063) (lf 828750302298963988) (lf 1409392645)) (node (lf 88521357615247) (lf 3473749) (lf 7231979464182001549372) (lf 88521357615247)) (node (lf 101717107859607) (lf 113254932676648) (lf 101717107859607) (lf 101717107859607)) (node (lf 44535523155985) (lf 134154579869812) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 7453250302387237781643) (lf 136905641320661) (lf 882798996190953514) (lf 7453250302387237781643)) (node (lf 1400875) (lf 109962102112308) (lf 1400875) (lf 1400875)) (node (lf 105015911276699) (lf 1116988373153349678) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827033) (lf 1098994320709419076) (lf 1827033) (lf 1827033))) (node (node (lf 10035389090457605750792) (lf 8389533793) (lf 7231916401692590342182) (lf 10035389090457605750792)) (node (lf 34637904994319) (lf 900799098633388048) (lf 34637904994319) (lf 34637904994319)) (node (lf 4362575921) (lf 927843786141843514) (lf 4362575921) (lf 4362575921)) (node (lf 1827023) (lf 6789194527430081380360) (lf 1827023) (lf 1827023))) (node (node (lf 1253401) (lf 3260715) (lf 9003083058147849257002) (lf 1253401)) (node (lf 91882494649641645356941328) (lf 6862972508620426952734) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8560262138234951729288) (lf 1117009264277127252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 6936723446222775697420) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 2617368583) (lf 62129856913489) (lf 9002758786880050085908) (lf 2617368583)) (node (lf 1368227) (lf 3195235) (lf 9003056046445689634876) (lf 1368227)) (node (lf 31339772813353) (lf 131948912312360) (lf 31339772813353) (lf 31339772813353)) (node (lf 101553901350691461298454544) (lf 950363986388828202) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 13758505101) (lf 8121131113) (lf 828760198708920370) (lf 13758505101)) (node (lf 8633859947400709554314) (lf 7379382255796850196496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68723839311925) (lf 8322023476) (lf 68723839311925) (lf 68723839311925)) (node (lf 5973385289) (lf 6493893499862860808200) (lf 5973385289) (lf 5973385289))) (node (node (lf 114909770817677) (lf 3350935) (lf 9002839861568947552294) (lf 114909770817677)) (node (lf 105015240155307) (lf 1080943083728535568) (lf 105015240155307) (lf 105015240155307)) (node (lf 125908377215173) (lf 954875276826345536) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 8707691939896383438856) (lf 1925351) (lf 1925351))) (node (node (lf 119307280490633) (lf 3326259) (lf 7231970450385677025328) (lf 119307280490633)) (node (lf 11289920813158069854226) (lf 837756400565698590) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 59928820162573) (lf 950362884595482632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 7674647252368028483596) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 40134926082057) (lf 132507192074449) (lf 7010591491709087449108) (lf 40134926082057)) (node (lf 10846928735012546469894) (lf 3309935) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 66524816023577) (lf 94562295382060) (lf 66524816023577) (lf 66524816023577)) (node (lf 1080978823225868432) (lf 1044957720908464176) (lf 1080978823225868432) (lf 1080978823225868432))) (node (node (lf 87420906365063) (lf 1121531562716496056) (lf 882808891795603516) (lf 87420906365063)) (node (lf 7315267629) (lf 79173159026704) (lf 7315267629) (lf 7315267629)) (node (lf 35738356146207) (lf 8322285620) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 9002677715489687502856) (lf 1007691) (lf 1007691))) (node (node (lf 12013723795) (lf 3457297) (lf 9002947947960004640806) (lf 12013723795)) (node (lf 131404458746023) (lf 6862963498122637312024) (lf 131404458746023) (lf 131404458746023)) (node (lf 15503777927) (lf 8322285632) (lf 15503777927) (lf 15503777927)) (node (lf 893029) (lf 8560226073697495678984) (lf 893029) (lf 893029))) (node (node (lf 1269899) (lf 3162431) (lf 9002947953457562779696) (lf 1269899)) (node (lf 64325524299827) (lf 86869875097630) (lf 64325524299827) (lf 64325524299827)) (node (lf 130306960629901) (lf 1004399483456716814) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 792721504877281294) (lf 68727060930637) (lf 68727060930637)))))) (node (node (node (node (node (lf 90117) (lf 110016824881924623630630956) (lf 936836692953399310) (lf 90117)) (node (lf 12550627475) (lf 3350935) (lf 7010591508201761865778) (lf 12550627475)) (node (lf 33538930286613) (lf 94562295316520) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854107422429315212) (lf 116009215361044) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 79791760605869320014209028) (lf 132507057660081) (lf 7674692292762348781588) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 3228021) (lf 100617059360903) (lf 100617059360903)) (node (lf 94300641436780481642561560) (lf 9150422824656682041388) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1990867) (lf 1004407182454145074) (lf 1990867) (lf 1990867))) (node (node (lf 113811198713999) (lf 8523833403) (lf 1098981673909780540) (lf 113811198713999)) (node (lf 7315365933) (lf 774698309201002512) (lf 7315365933) (lf 7315365933)) (node (lf 69823216705591) (lf 8456732724) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 828750301493657608) (lf 1810643) (lf 1810643))) (node (node (lf 10182836929063844724740) (lf 3375385) (lf 9003074048749571244070) (lf 10182836929063844724740)) (node (lf 8781442908838841073806) (lf 819738699360550936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729796874309) (lf 136347764326464) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8781695088973470040072) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 1597575) (lf 1957999) (lf 7231970431693979353102) (lf 1597575)) (node (lf 846764701211852940) (lf 3457357) (lf 7231970454783723536440) (lf 846764701211852940)) (node (lf 93694038668630720082395158) (lf 136347495333928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 113813078204559) (lf 122607895838776) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 2885787659) (lf 16846315699) (lf 882796797167697958) (lf 2885787659)) (node (lf 3825606697) (lf 100066497314856) (lf 3825606697) (lf 3825606697)) (node (lf 94905178124558541550600218) (lf 837765192497971246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729171) (lf 1062952873400885308) (lf 729171) (lf 729171))) (node (node (lf 44531361898509) (lf 8523849825) (lf 1071986464424575084) (lf 44531361898509)) (node (lf 8707709976289488486540) (lf 918813493921579024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 105015844192414) (lf 900822184887844922) (lf 105015844192414) (lf 105015844192414)) (node (lf 8389402717) (lf 8560036922513145774088) (lf 8389402717) (lf 8389402717))) (node (node (lf 2080563207) (lf 3326245) (lf 7231970447087142141994) (lf 2080563207)) (node (lf 62126769446957) (lf 819741997224230942) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912455598217) (lf 112158642765900) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 792721504743063564) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 565253) (lf 1080995317913796782) (lf 1044923084413141012) (lf 565253)) (node (lf 105014031999119) (lf 3424599) (lf 9002866895261339729980) (lf 105014031999119)) (node (lf 135801968418983) (lf 8456241192) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750395977) (lf 950362886608748582) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 81000834017446539126980612) (lf 134706416615636) (lf 1098971778305130538) (lf 81000834017446539126980612)) (node (lf 10994736881380184383498) (lf 10939760704) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 138001260109995) (lf 100059853537332) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 114908697059469) (lf 8120967233) (lf 6936777503711955402790) (lf 114908697059469)) (node (lf 61026049810471) (lf 927820694518611984) (lf 61026049810471) (lf 61026049810471)) (node (lf 1614019) (lf 102263037886522) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 8560081958509419560968) (lf 942181) (lf 942181))) (node (node (lf 84628054252196339615170568) (lf 3457327) (lf 7674647272159237783600) (lf 84628054252196339615170568)) (node (lf 97318457409680) (lf 837756396002246686) (lf 97318457409680) (lf 97318457409680)) (node (lf 7181295691) (lf 136347764326496) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 6936741460621285212172) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 13355786375) (lf 7584194665) (lf 6936768486617095995412) (lf 13355786375)) (node (lf 6778429481) (lf 3309929) (lf 9003083069142965534782) (lf 6778429481)) (node (lf 31339772715033) (lf 131949717749800) (lf 31339772715033) (lf 31339772715033)) (node (lf 132505178595529) (lf 1062965521945559082) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 7527046280383705464964) (lf 136905775554793) (lf 1044932980823097394) (lf 7527046280383705464964)) (node (lf 33538393350187) (lf 711647910256951312) (lf 33538393350187) (lf 33538393350187)) (node (lf 11658900736126696718380) (lf 954875276826345524) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8120901657) (lf 8781289765007005958152) (lf 8120901657) (lf 8120901657))) (node (node (lf 114910844690577) (lf 3326217) (lf 8707709970787567370278) (lf 114910844690577)) (node (lf 131403519221927) (lf 711652306692849688) (lf 131403519221927) (lf 131403519221927)) (node (lf 7822338331541218279556) (lf 113256140750912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8560136001704948105224) (lf 1925315) (lf 1925315))) (node (node (lf 119309428007049) (lf 3424567) (lf 9002857881465015205936) (lf 119309428007049)) (node (lf 133602945163411) (lf 900806793335734302) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306155323595) (lf 1044957718224109576) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 8560136003903971360780) (lf 16846266603) (lf 16846266603))))) (node (node (node (node (lf 155655) (lf 132507057873101) (lf 6936723447322287325198) (lf 155655)) (node (lf 12684845205) (lf 3547567) (lf 9002839868166017318962) (lf 12684845205)) (node (lf 4094074901) (lf 819750793317302312) (lf 4094074901) (lf 4094074901)) (node (lf 100949364644900102929465414) (lf 950362885400789012) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 84122371432581) (lf 8892402629997261095088) (lf 7231979442191768993812) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 3252619) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 136351858475160) (lf 94566456229932) (lf 136351858475160) (lf 136351858475160)) (node (lf 102762974726248130400632900) (lf 1099000916571226162) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 113810124955783) (lf 8389615725) (lf 1071961175657136190) (lf 113810124955783)) (node (lf 97318390292621) (lf 8855220860888101011472) (lf 97318390292621) (lf 97318390292621)) (node (lf 34638307647519) (lf 100062001102902) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 1044923083607834632) (lf 1827019) (lf 1827019))) (node (node (lf 10182981059645284720644) (lf 3522841) (lf 6936768498711723900970) (lf 10182981059645284720644)) (node (lf 1450033) (lf 83569326686232) (lf 1450033) (lf 1450033)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 720654015100207116) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1597587) (lf 110621361578709332567834702) (lf 8781496933888400261134) (lf 1597587)) (node (lf 990895282450497676) (lf 3457359) (lf 8781496956978144444472) (lf 990895282450497676)) (node (lf 105015777091763) (lf 100063880069160) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191291231262545068174) (lf 116011631378500) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 10403029131) (lf 68727597867093) (lf 1071947981517602854) (lf 10403029131)) (node (lf 7046897705) (lf 10939777064) (lf 7046897705) (lf 7046897705)) (node (lf 138001528627387) (lf 95663954591790) (lf 138001528627387) (lf 138001528627387)) (node (lf 680007) (lf 1071972722408276028) (lf 680007) (lf 680007))) (node (node (lf 26939175837705) (lf 8523817025) (lf 6936741474914936373286) (lf 26939175837705)) (node (lf 26941189349415) (lf 1080943082922835984) (lf 26941189349415) (lf 26941189349415)) (node (lf 35738356260913) (lf 1080966172667019322) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 6789167505832317108232) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268893319) (lf 3260711) (lf 8781496949281563050026) (lf 10268893319)) (node (lf 62125695639569) (lf 927828389891735582) (lf 62125695639569) (lf 62125695639569)) (node (lf 128107668971721) (lf 113258154164302) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 882793497290637324) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 10000375941) (lf 1076488969238724782) (lf 6494001592850987663380) (lf 10000375941)) (node (lf 8191210140627843072142) (lf 3375457) (lf 8781532987974186729532) (lf 8191210140627843072142)) (node (lf 9076653869361651925158) (lf 1080976068271767592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53331750395921) (lf 1044957720237375526) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 9731940491) (lf 16712130803) (lf 855780696961564720) (lf 9731940491)) (node (lf 129204361732267) (lf 10939760736) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224227824150619963546) (lf 102263037575220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 6789032397843495747592) (lf 1826967) (lf 1826967))) (node (node (lf 97317584773263) (lf 3187075) (lf 9002812839971183280166) (lf 97317584773263)) (node (lf 34637770711055) (lf 954842292282884112) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734412161093) (lf 927851479636181056) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8560090965708674318344) (lf 942187) (lf 942187))) (node (node (lf 101715094462613) (lf 3244337) (lf 7010591507102250238000) (lf 101715094462613)) (node (lf 131953275027600) (lf 819741997895434270) (lf 131953275027600) (lf 131953275027600)) (node (lf 15772278987) (lf 131949852065904) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 6567833600744187363340) (lf 9150666052579048063176) (lf 9150666052579048063176)))) (node (node (node (lf 11208417415) (lf 7584194609) (lf 9002803822876323872788) (lf 11208417415)) (node (lf 1315079681447624708) (lf 3244397) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 35737953542169) (lf 8456732712) (lf 35737953542169) (lf 35737953542169)) (node (lf 114912724066449) (lf 846773492539424816) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 43432789811215) (lf 136905641238713) (lf 846777895753318456) (lf 43432789811215)) (node (lf 3020251149) (lf 774698303698042896) (lf 3020251149) (lf 3020251149)) (node (lf 35738356244535) (lf 113258154016820) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 6567707497755597504520) (lf 16711885001) (lf 16711885001))) (node (node (lf 7674638256168252850316) (lf 3293453) (lf 8560145025396877279270) (lf 7674638256168252850316)) (node (lf 105015105904807) (lf 83566373699608) (lf 105015105904807) (lf 105015105904807)) (node (lf 1630279) (lf 113258154016832) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7674701293364533772296) (lf 1876069) (lf 1876069))) (node (node (lf 7969822186296669536392) (lf 3211577) (lf 9002866888664269963312) (lf 7969822186296669536392)) (node (lf 1089971177395601554) (lf 918821193724297246) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 130305886871693) (lf 1004399483322499084) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 8560226075896518934540) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1106053) (lf 132507057823917) (lf 6936741461720796839950) (lf 1106053)) (node (lf 14832378005) (lf 3260741) (lf 9002857882564526833714) (lf 14832378005)) (node (lf 93091568025198314593337364) (lf 1080959575597105192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 122606687879206) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 684626317392527492) (lf 1990771) (lf 7674728321559367811092) (lf 684626317392527492)) (node (lf 3288670247) (lf 3219847) (lf 3288670247) (lf 3288670247)) (node (lf 1531963) (lf 1080958476891324460) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 1044957721445335096) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7600770206283894702214) (lf 8389500989) (lf 1062957274937262148) (lf 7600770206283894702214)) (node (lf 130303739125901) (lf 900799095143563280) (lf 130303739125901) (lf 130303739125901)) (node (lf 96114251527134608856891438) (lf 100064014368822) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 14295441557) (lf 3473695) (lf 9002803834970951778346) (lf 14295441557)) (node (lf 35737416622121) (lf 900803494800850968) (lf 35737416622121) (lf 35737416622121)) (node (lf 99135754527527676485861384) (lf 109959619280968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986815079) (lf 7674485122781442850828) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 1409359877) (lf 110621361578709332299202606) (lf 765699907515662356) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 3375445) (lf 9002866893062316474424) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 102263037575208) (lf 105015777091751) (lf 105015777091751)) (node (lf 1712209) (lf 129756533358700) (lf 1712209) (lf 1712209))) (node (node (lf 13624270987) (lf 112434676557187077582389300) (lf 828755800662409258) (lf 13624270987)) (node (lf 57727649128457) (lf 107214061666350) (lf 57727649128457) (lf 57727649128457)) (node (lf 103916399583387) (lf 95665967857710) (lf 103916399583387) (lf 103916399583387)) (node (lf 974871) (lf 1044957721847988286) (lf 974871) (lf 974871))) (node (node (lf 10035244958226898321416) (lf 8389599345) (lf 6789194543922755797030) (lf 10035244958226898321416)) (node (lf 34637904994343) (lf 7527172381168909221904) (lf 34637904994343) (lf 34637904994343)) (node (lf 4362592305) (lf 900822188377571386) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 7674611221371986198536) (lf 778319) (lf 778319))) (node (node (lf 10671546503) (lf 3162411) (lf 8560226092389193351210) (lf 10671546503)) (node (lf 91882494582086001678942224) (lf 6420241643651337650206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8560262142083443769540) (lf 116556554829908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 1098966279404814348) (lf 108807751488355205487820872) (lf 108807751488355205487820872)))) (node (node (node (lf 1105927) (lf 62129856946257) (lf 7231871355800711905300) (lf 1105927)) (node (lf 88521357598865) (lf 3514795) (lf 9002947960054632546364) (lf 88521357598865)) (node (lf 9076653868811560468630) (lf 113258019799080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843385361) (lf 950360687853895722) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 9731940485) (lf 16577781943) (lf 1062946279820984368) (lf 9731940485)) (node (lf 129205167055019) (lf 10939777148) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738222026805) (lf 6442975284) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002143725928598) (lf 8559919828922833928200) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 97316510998665) (lf 3285391) (lf 7674674288259443916838) (lf 97316510998665)) (node (lf 91276186993368266130636814) (lf 79173159485456) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 117111747322053) (lf 109959484866624) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 7231952413996934955016) (lf 1925349) (lf 1925349))) (node (node (lf 88520954912905) (lf 3227955) (lf 8781478938181588418608) (lf 88520954912905)) (node (lf 32439150206995) (lf 837756396404949022) (lf 32439150206995) (lf 32439150206995)) (node (lf 1679437) (lf 950352988990685192) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 7674638245168773726220) (lf 1117024664621465800) (lf 1117024664621465800)))) (node (node (node (lf 22541666230281) (lf 132507192107241) (lf 7674647256766074994708) (lf 22541666230281)) (node (lf 1315106070263595012) (lf 3211631) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 66524279119897) (lf 7527055302971760164908) (lf 66524279119897) (lf 66524279119897)) (node (lf 8855378520966094717072) (lf 950363986791481392) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 87420906365067) (lf 1121531563521933496) (lf 1062950677867495480) (lf 87420906365067)) (node (lf 59926403964941) (lf 927820693310341136) (lf 59926403964941) (lf 59926403964941)) (node (lf 35738356211759) (lf 116556554731572) (lf 35738356211759) (lf 35738356211759)) (node (lf 761883) (lf 7674512142180183867400) (lf 761883) (lf 761883))) (node (node (lf 3422724115) (lf 3326223) (lf 8781532975879558823974) (lf 3422724115)) (node (lf 131404458746027) (lf 1116976278524985368) (lf 131404458746027) (lf 131404458746027)) (node (lf 13490512007) (lf 116556688949312) (lf 13490512007) (lf 13490512007)) (node (lf 860261) (lf 7674728314962298044424) (lf 860261) (lf 860261))) (node (node (lf 3959676955) (lf 3178813) (lf 9002893910262034235440) (lf 3959676955)) (node (lf 64325255864371) (lf 954849990743326750) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510062301325) (lf 1062972117002059788) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023324234301610) (lf 6936642382528994508814) (lf 9224444023324234301610) (lf 9224444023324234301610))))) (node (node (node (node (lf 1597573) (lf 8855504637150434525356) (lf 6936777490517815869454) (lf 1597573)) (node (lf 12684796045) (lf 3408201) (lf 8560226096787239862322) (lf 12684796045)) (node (lf 34638441930791) (lf 102258474123304) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405666967751) (lf 122607358967856) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 900803498022609030) (lf 16846332147) (lf 792724804620124198) (lf 900803498022609030)) (node (lf 31339370061863) (lf 3539325) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576115755) (lf 95665833541678) (lf 34638576115755) (lf 34638576115755)) (node (lf 8117540287063797563540) (lf 950373883201585212) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7600842271574514024582) (lf 8523735103) (lf 1071971071261786192) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 79173293342736) (lf 130304812884109) (lf 130304812884109)) (node (lf 105015911243935) (lf 100063880413238) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056347) (lf 6936723444023752441864) (lf 2056347) (lf 2056347))) (node (node (lf 2080579607) (lf 3195173) (lf 6936804527508742930474) (lf 2080579607)) (node (lf 35737416605737) (lf 83571205996568) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107132035271) (lf 954875279510765644) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 106501) (lf 132507192058031) (lf 846764700808478740) (lf 106501)) (node (lf 88521357582479) (lf 3490133) (lf 7674701321951836094524) (lf 88521357582479)) (node (lf 135802102669479) (lf 6442975272) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750412361) (lf 134155385176180) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1155085) (lf 136905641205973) (lf 936842191719497770) (lf 1155085)) (node (lf 32438747488267) (lf 112163272884276) (lf 32438747488267) (lf 32438747488267)) (node (lf 138001528610995) (lf 95665833902126) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777863) (lf 1044957723055947856) (lf 1777863) (lf 1777863))) (node (node (lf 10035389090457605734408) (lf 8389533761) (lf 7674638259462424887334) (lf 10035389090457605734408)) (node (lf 61027123601455) (lf 900799098767605776) (lf 61027123601455) (lf 61027123601455)) (node (lf 4362543153) (lf 927843786276061242) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 6936768480020026228744) (lf 1826975) (lf 1826975))) (node (node (lf 31337759285257) (lf 3309867) (lf 6789203556619568693296) (lf 31337759285257)) (node (lf 97318524526737) (lf 783713200876404766) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262142083443769480) (lf 116556689277012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 8560036924712169029644) (lf 108807751488355205487591464) (lf 108807751488355205487591464)))) (node (node (node (lf 4765048839) (lf 62129856913457) (lf 6494019607249497178132) (lf 4765048839)) (node (lf 1400995) (lf 3228003) (lf 8781713131959281877052) (lf 1400995)) (node (lf 31339772813337) (lf 136347495694376) (lf 31339772813337) (lf 31339772813337)) (node (lf 101553901350691461164236816) (lf 1004407181917274154) (lf 101553901350691461164236816) (lf 101553901350691461164236816))) (node (node (lf 112711552868493) (lf 8121131065) (lf 846774597218435122) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 684626314640162832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68723570810925) (lf 8456241204) (lf 68723570810925) (lf 68723570810925)) (node (lf 5973385241) (lf 6789041405042750504968) (lf 5973385241) (lf 5973385241))) (node (node (lf 114910844559501) (lf 3547567) (lf 7010609516003201613862) (lf 114910844559501)) (node (lf 97318524510351) (lf 1080943083862753296) (lf 97318524510351) (lf 97318524510351)) (node (lf 117111478853765) (lf 112156629106752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887))) (node (node (lf 119309428007061) (lf 3375413) (lf 7674692308155511570480) (lf 119309428007061)) (node (lf 11289920815357093109778) (lf 927828389891932190) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 59928551661581) (lf 1004406080123928584) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 79790579942186610048679940) (lf 132507192074417) (lf 7674674278363839266836) (lf 79790579942186610048679940)) (node (lf 10847144912193109426215) (lf 3342703) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 66524279021593) (lf 918828887084269612) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728595) (lf 1062972119417978928) (lf 1728595) (lf 1728595))) (node (node (lf 96216999387271) (lf 1121530463204868280) (lf 936852087324147772) (lf 96216999387271)) (node (lf 33538393350157) (lf 79173293244432) (lf 33538393350157) (lf 33538393350157)) (node (lf 69823350956079) (lf 8456503348) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 747685508200841224) (lf 614427) (lf 614427))) (node (node (lf 12013756563) (lf 3522833) (lf 8707908129171172032550) (lf 12013756563)) (node (lf 131403384938639) (lf 83567179104280) (lf 131403384938639) (lf 131403384938639)) (node (lf 8486430125394151096454) (lf 8456503360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 8707800026287440527368) (lf 7852564549) (lf 7852564549))) (node (node (lf 1532059) (lf 3211583) (lf 8781695110963702595632) (lf 1532059)) (node (lf 3557187605) (lf 1080950780444147742) (lf 3557187605) (lf 3557187605)) (node (lf 8707854109071898132676) (lf 950362884998135822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 801728704132038670) (lf 62129722466349) (lf 62129722466349)))))) (node (node (node (node (node (lf 155653) (lf 110016382146554406048989228) (lf 1062937482520002574) (lf 155653)) (node (lf 12550627467) (lf 3375425) (lf 7674674294856513683506) (lf 12550627467)) (node (lf 64325524332597) (lf 94564442800168) (lf 64325524332597) (lf 64325524332597)) (node (lf 8707854109071898083468) (lf 122606285127700) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 84122371432583) (lf 132506789224625) (lf 8560136008302017871892) (lf 84122371432583)) (node (lf 127005875364007) (lf 3277173) (lf 127005875364007) (lf 127005875364007)) (node (lf 136901614297241) (lf 918828887084367916) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728659) (lf 950367285460631602) (lf 1728659) (lf 1728659))) (node (node (lf 96217938911371) (lf 16846315707) (lf 882809991307231294) (lf 96217938911371)) (node (lf 7315234829) (lf 783705504295010320) (lf 7315234829) (lf 7315234829)) (node (lf 34638576082975) (lf 837769590544482358) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 846764700003172360) (lf 1810635) (lf 1810635))) (node (node (lf 10182981044251920580612) (lf 3408153) (lf 9003083055948826001446) (lf 10182981044251920580612)) (node (lf 8781505959783715651726) (lf 819738701508034584) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535120437257) (lf 136347898544192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 9003056017858387312648) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1204363) (lf 69826572574799) (lf 7674692289463813898254) (lf 1204363)) (node (lf 990879889287708812) (lf 3359055) (lf 7674692312553558081592) (lf 990879889287708812)) (node (lf 93696104730989123407855654) (lf 8321925160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131405532717199) (lf 122608164274236) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 2885804043) (lf 9224480056519836713138) (lf 936839992696242214) (lf 2885804043)) (node (lf 3288670217) (lf 10939269160) (lf 3288670217) (lf 3288670217)) (node (lf 105016045559987) (lf 837765196658720814) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 1062965523153518652) (lf 729159) (lf 729159))) (node (node (lf 26939175854089) (lf 8523849793) (lf 1099008062188847212) (lf 26939175854089)) (node (lf 1062952877763674252) (lf 927820693310537744) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 105015844126878) (lf 927843783054721082) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 8707610875103090622472) (lf 6241820749) (lf 6241820749))) (node (node (lf 3691241495) (lf 3162407) (lf 7674692304856976687146) (lf 3691241495)) (node (lf 62125695672337) (lf 837756396002148382) (lf 62125695672337) (lf 62125695672337)) (node (lf 128107668906181) (lf 954876379156611150) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 828750301762093068) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 9463472261) (lf 8855513644349823500462) (lf 1062937482922655764) (lf 9463472261)) (node (lf 8191075032088930599054) (lf 3359067) (lf 7674728343549600366652) (lf 8191075032088930599054)) (node (lf 105015642742935) (lf 109957605818408) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843418185) (lf 1004406082137194534) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 9887797121270329483274) (lf 136355885383892) (lf 801737501433020464) (lf 9887797121270329483274)) (node (lf 10994736881380318601226) (lf 13087244352) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 7010609527555859234970) (lf 100062001020980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728663) (lf 720652915320127496) (lf 1728663) (lf 1728663))) (node (node (lf 88520417992841) (lf 7584096321) (lf 7231925408891845099558) (lf 88520417992841)) (node (lf 34637770743823) (lf 8855364976076177129488) (lf 34637770743823) (lf 34637770743823)) (node (lf 1630403) (lf 1116994970625966138) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 6789203534629336137736) (lf 827459) (lf 827459))) (node (node (lf 10330573028832560988168) (lf 3522863) (lf 8560090987698906873904) (lf 10330573028832560988168)) (node (lf 131953275027628) (lf 954849988058710046) (lf 131953275027628) (lf 131953275027628)) (node (lf 13893214411) (lf 136347898544224) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 7674611223571009454092) (lf 136905372803301) (lf 136905372803301)))) (node (node (node (lf 10134610055) (lf 62129722695761) (lf 7010555462912068419604) (lf 10134610055)) (node (lf 6778331141) (lf 3342697) (lf 9002947964452679057476) (lf 6778331141)) (node (lf 66524279136297) (lf 131949851967528) (lf 66524279136297) (lf 66524279136297)) (node (lf 114912858284177) (lf 1071972721200316458) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1171471) (lf 136905775554745) (lf 1062947379332612146) (lf 1171471)) (node (lf 26941055131661) (lf 711647912404434960) (lf 26941055131661) (lf 26941055131661)) (node (lf 12685107373) (lf 1117004865827602484) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 720657313366704136) (lf 14564368585) (lf 14564368585))) (node (node (lf 6493974569610265067656) (lf 3178765) (lf 8781496947082539794470) (lf 6493974569610265067656)) (node (lf 105015240155279) (lf 7379409281792660979736) (lf 105015240155279) (lf 105015240155279)) (node (lf 8412634141899923931268) (lf 1080977167783411776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 8707709954294892953608) (lf 1925283) (lf 1925283))) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 7231979457584931782704) (lf 6789122479188201341064)) (node (lf 133603213598867) (lf 8855337962174994251806) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912724082829) (lf 950352989259120652) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 8707709956493916209164) (lf 15906726091) (lf 15906726091))))) (node (node (node (node (lf 155659) (lf 132507057873069) (lf 8560036925811680657422) (lf 155659)) (node (lf 12684845197) (lf 3178821) (lf 7010609522600271380530) (lf 12684845197)) (node (lf 7852236853) (lf 95661806960680) (lf 7852236853) (lf 7852236853)) (node (lf 100948774286038799349235726) (lf 1004407180440879124) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 110510650499205) (lf 1085498367919390896) (lf 7674701299961603538964) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 3449251) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 136351858475160) (lf 1080958476085887020) (lf 136351858475160) (lf 136351858475160)) (node (lf 102762089264516544363790356) (lf 1004406083345154104) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 113811198697607) (lf 8389615677) (lf 1098982773421408318) (lf 113811198697607)) (node (lf 130304007577771) (lf 783705508321542160) (lf 130304007577771) (lf 130304007577771)) (node (lf 69823216672815) (lf 1080963973643763766) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415))) (node (node (lf 10268876947) (lf 3359007) (lf 7674638261661448142890) (lf 10268876947)) (node (lf 26941189365801) (lf 1116976278525181976) (lf 26941189365801) (lf 26941189365801)) (node (lf 99135754527527676485877828) (lf 927851482857455688) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1099008067021611204) (lf 6493893502061884063756) (lf 1099008067021611204) (lf 1099008067021611204)))) (node (node (node (lf 7158066364012550996100) (lf 110621361578709332567834670) (lf 9002857862773317533710) (lf 7158066364012550996100)) (node (lf 990895282853150860) (lf 3539279) (lf 9002857885863061717048) (lf 990895282853150860)) (node (lf 101717107957927) (lf 100064014286888) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125297806) (lf 122608701145156) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 11476770955) (lf 68727597867061) (lf 1098969579281874982) (lf 11476770955)) (node (lf 7046766601) (lf 107214061174830) (lf 7046766601) (lf 7046766601)) (node (lf 103916399648939) (lf 1080959575597252654) (lf 103916399648939) (lf 103916399648939)) (node (lf 679959) (lf 1071979319478042684) (lf 679959) (lf 679959))) (node (node (lf 44531361882121) (lf 8523751521) (lf 7674611237864660615206) (lf 44531361882121)) (node (lf 34637904994347) (lf 1116971880478670864) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362592317) (lf 1116994970222854202) (lf 4362592317) (lf 4362592317)) (node (lf 1810645) (lf 6936741458422261956616) (lf 1810645) (lf 1810645))) (node (node (lf 12282175639) (lf 3309863) (lf 8707718980185845383210) (lf 12282175639)) (node (lf 62126769446929) (lf 86867861372958) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311039013001) (lf 1080977168723214414) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 936836692819181580) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13221601413) (lf 1974385) (lf 6567788569145960087572) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 3408225) (lf 8560226102284798001212) (lf 8191210140077751713934)) (node (lf 9076653869361651925142) (lf 112158642372648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843418129) (lf 950356289807319082) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 95117487743115) (lf 16712130791) (lf 882802294725836848) (lf 95117487743115)) (node (lf 102815948431499) (lf 13087244384) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224218816401005428890) (lf 112155286831156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023623) (lf 6936606350433440595976) (lf 2023623) (lf 2023623))) (node (node (lf 114909770817679) (lf 3195139) (lf 6936804525309719674918) (lf 114909770817679)) (node (lf 61027123585063) (lf 954842294161932304) (lf 61027123585063) (lf 61027123585063)) (node (lf 97926681079912863791333380) (lf 109957605818432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 9002812823478508863496) (lf 942147) (lf 942147))) (node (node (lf 88520954929289) (lf 3326257) (lf 7231952435987167510576) (lf 88520954929289)) (node (lf 131953275011216) (lf 819742000042917918) (lf 131953275011216) (lf 131953275011216)) (node (lf 13893197963) (lf 136347898577016) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465828) (lf 6789194529629104635916) (lf 1117024664621465828) (lf 1117024664621465828)))) (node (node (node (lf 13356032135) (lf 7584161873) (lf 6789203541226405904404) (lf 13356032135)) (node (lf 1315106070263595048) (lf 3309933) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 66524816023605) (lf 783720896652492844) (lf 66524816023605) (lf 66524816023605)) (node (lf 132505178579089) (lf 950362887279837232) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 43433863553039) (lf 136905641107641) (lf 855785095008075832) (lf 43433863553039)) (node (lf 7315234859) (lf 79169132494864) (lf 7315234859) (lf 7315234859)) (node (lf 35738356244527) (lf 116554675683380) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 6789068426640514777096) (lf 14564270233) (lf 14564270233))) (node (node (lf 7674638256168252850312) (lf 3326221) (lf 8707718977986822127654) (lf 7674638256168252850312)) (node (lf 96218744414351) (lf 819738698689347608) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198343) (lf 116554675683392) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 8560145008904202862600) (lf 7315726437) (lf 7315726437))) (node (node (lf 7969822190145161576584) (lf 3277113) (lf 7674728336952530599984) (lf 7969822190145161576584)) (node (lf 1089973376418857106) (lf 927828391100006430) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 130306155323589) (lf 950362884863918092) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 9002947933666353479692) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1138821) (lf 132507057627309) (lf 6789194530728616263694) (lf 1138821)) (node (lf 12684894349) (lf 3293509) (lf 7674701316454277955634) (lf 12684894349)) (node (lf 1499191) (lf 1116988373152940072) (lf 1499191) (lf 1499191)) (node (lf 114912858300615) (lf 116009886548010) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 7379382255801213173892) (lf 7852679219) (lf 8560226080294565445652) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 3375485) (lf 3825541159) (lf 3825541159)) (node (lf 34638710399027) (lf 94566456721452) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771093) (lf 1004407183125233724) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7600842263877932630150) (lf 8389369917) (lf 1071964474192019524) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 918813493921480720) (lf 103915728511117) (lf 103915728511117)) (node (lf 96114251527134608856825886) (lf 927841587252805686) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1728667) (lf 6494001586253917896712) (lf 1728667) (lf 1728667))) (node (node (lf 14295408773) (lf 3490079) (lf 7231925411090868355114) (lf 14295408773)) (node (lf 26941189333009) (lf 900803496814116888) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912455614661) (lf 1117002667207360584) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 6124985642184786214924) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 73733) (lf 132507192090831) (lf 792721505279934484) (lf 73733)) (node (lf 10551960982613777399822) (lf 3391829) (lf 7674728341350577111096) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 109955995140136) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523156041) (lf 129757338665068) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 11476885643) (lf 112434528969722038816768052) (lf 846770199171924010) (lf 11476885643)) (node (lf 57728185999369) (lf 100066497314868) (lf 57728185999369) (lf 57728185999369)) (node (lf 138001394393259) (lf 927837189072076846) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038938879508502) (lf 1071979319612260414) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10035389073414974177288) (lf 8389599329) (lf 6936768496512700645414) (lf 10035389073414974177288)) (node (lf 26941189316623) (lf 900799096754339856) (lf 26941189316623) (lf 26941189316623)) (node (lf 35738222010417) (lf 900822188511789114) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479))) (node (node (lf 12282224791) (lf 3195179) (lf 8781695107665167712298) (lf 12282224791)) (node (lf 91882494649641645491191824) (lf 783713200071098398) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7969930299079227113608) (lf 116556689047636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 6494001588452941152268) (lf 108807751488355205487820840) (lf 108807751488355205487820840)))) (node (node (node (lf 1006706695) (lf 62129856946225) (lf 7674593213570546450452) (lf 1006706695)) (node (lf 10805780625) (lf 3539297) (lf 8707908141265799938108) (lf 10805780625)) (node (lf 1515577) (lf 113258154016808) (lf 1515577) (lf 1515577)) (node (lf 62128917192721) (lf 950362886877184042) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 95117487743109) (lf 1117028513516142774) (lf 1071953479075741744) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 13087260796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68723570860085) (lf 131948912050228) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 720654014831771656) (lf 1777753) (lf 1777753))) (node (node (lf 114908697043081) (lf 3293443) (lf 8560118003799113007142) (lf 114908697043081)) (node (lf 91277957943850287122137102) (lf 79173293703184) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 125907840344261) (lf 109959619084352) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7674674271766769500168) (lf 1990885) (lf 1990885))) (node (node (lf 101715631349909) (lf 3277107) (lf 9002839867066505691184) (lf 101715631349909)) (node (lf 11289668611578937106450) (lf 837756398552432670) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 59928820162629) (lf 1004399483054063624) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621449416) (lf 8560081960708442816524) (lf 1117024664621449416) (lf 1117024664621449416)))) (node (node (node (lf 40133852274697) (lf 132507192107217) (lf 9002812830075578630164) (lf 40133852274697)) (node (lf 1368103) (lf 3244399) (lf 1368103) (lf 1368103)) (node (lf 35737953443865) (lf 783720901484331052) (lf 35737953443865) (lf 35737953443865)) (node (lf 1080978823360118928) (lf 1004407182319927344) (lf 1080978823360118928) (lf 1080978823360118928))) (node (node (lf 96216999387275) (lf 1121531563521802424) (lf 1098979474886524984) (lf 96216999387275)) (node (lf 4094042157) (lf 79171279978512) (lf 4094042157) (lf 4094042157)) (node (lf 35738356211743) (lf 116556688949300) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 8559955857719852957704) (lf 680011) (lf 680011))) (node (node (lf 10134659219) (lf 3375377) (lf 8560226090190170095654) (lf 10134659219)) (node (lf 131403384971407) (lf 83571205537816) (lf 131403384971407) (lf 131403384971407)) (node (lf 15503843527) (lf 131948912312384) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117))) (node (node (lf 1302683) (lf 3244349) (lf 8560226095687728234544) (lf 1302683)) (node (lf 4094074931) (lf 1116979577060327454) (lf 4094074931) (lf 4094074931)) (node (lf 130306960629957) (lf 122606285078542) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 747685508603494414) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1138823) (lf 1080994218401956012) (lf 6936804512115580141582) (lf 1138823)) (node (lf 14832279693) (lf 3424585) (lf 9002947954557074407474) (lf 14832279693)) (node (lf 34638307680295) (lf 4295393320) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858267791) (lf 116010423418930) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 900803498022609028) (lf 16443662515) (lf 801732003874881574) (lf 900803498022609028)) (node (lf 26940786663433) (lf 3383707) (lf 26940786663433) (lf 26940786663433)) (node (lf 94902964506261946789871642) (lf 95665967759406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9003002018649834406036) (lf 1004417078730031164) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1187857) (lf 115457101795695841518534718) (lf 1098992669026058320) (lf 1187857)) (node (lf 846773498580123788) (lf 837748699823554576) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 105015642808479) (lf 100064014630966) (lf 105015642808479) (lf 105015642808479)) (node (lf 9224371956932425629850) (lf 7010510420318724866056) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1677910023) (lf 3227941) (lf 7231952432688632627242) (lf 1677910023)) (node (lf 26941055115281) (lf 83571340214296) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912455614601) (lf 1080976068271931468) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 7674512144379207122956) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 4630618117) (lf 132507191861423) (lf 855771900063236116) (lf 4630618117)) (node (lf 105014166282391) (lf 3539285) (lf 8560145037491505184828) (lf 105014166282391)) (node (lf 105015642841255) (lf 131948912050216) (lf 105015642841255) (lf 105015642841255)) (node (lf 44535523123217) (lf 950352991003951142) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 42334217707533) (lf 136355885498596) (lf 1044928582776586282) (lf 42334217707533)) (node (lf 10994520702001000833034) (lf 10939531328) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 105015911211163) (lf 95665968119854) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 1099005866588143720) (lf 2023641) (lf 2023641))) (node (node (lf 79724190736521) (lf 8389402689) (lf 8560081975002093977638) (lf 79724190736521)) (node (lf 61026184060943) (lf 918813495263854608) (lf 61026184060943) (lf 61026184060943)) (node (lf 11806208975238779568176) (lf 954865383906115642) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10330428896601853558792) (lf 3326251) (lf 6936777509209513541680) (lf 10330428896601853558792)) (node (lf 132503030849709) (lf 783713203023888414) (lf 132503030849709) (lf 132503030849709)) (node (lf 8560262142083443753096) (lf 1117024657037197408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 6494019602851450667020) (lf 108807751488355205353373736) (lf 108807751488355205353373736)))) (node (node (node (lf 9597689991) (lf 7584211025) (lf 8560054943508725055508) (lf 9597689991)) (node (lf 1466531) (lf 3178857) (lf 9003074060844199149628) (lf 1466531)) (node (lf 66524279136309) (lf 8322285608) (lf 66524279136309) (lf 66524279136309)) (node (lf 114912858317001) (lf 950367284923760682) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 11610988677) (lf 66528306077753) (lf 855781796473192498) (lf 11610988677)) (node (lf 8633913991695749628042) (lf 684626316519211024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 11658630518499585720364) (lf 1117002666804314164) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510288969) (lf 6936615357632695353352) (lf 6510288969) (lf 6510288969))) (node (node (lf 97317584773257) (lf 3211529) (lf 7231970444888118886438) (lf 97317584773257)) (node (lf 131403519221931) (lf 1116971880747565072) (lf 131403519221931) (lf 131403519221931)) (node (lf 125908377247941) (lf 112158508154944) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 7010609499510527197192) (lf 1892547) (lf 1892547))) (node (node (lf 101715631349897) (lf 3506485) (lf 8560136023695180660784) (lf 101715631349897)) (node (lf 11289920815357227327506) (lf 86867861569566) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 100344827939109294114947140) (lf 1004407179635572744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 7010609501709550452748) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 79791760605864921497911300) (lf 132507191877809) (lf 9002839851673342902292) (lf 79791760605864921497911300)) (node (lf 10847144907794660253702) (lf 3482023) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 94298575369917379513745432) (lf 1116987273641361452) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 696403) (lf 1071979318672736304) (lf 696403) (lf 696403))) (node (node (lf 113809185431687) (lf 2056315) (lf 1044938478381236284) (lf 113809185431687)) (node (lf 59927477755949) (lf 774698305040252944) (lf 59927477755949) (lf 59927477755949)) (node (lf 69823350956063) (lf 131949717749812) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 765699906710355976) (lf 1007643) (lf 1007643))) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 8781695105466144456742) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 954846689523826712) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 1117024657037197376) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 8781587002582412951560) (lf 958565) (lf 958565))) (node (node (lf 10671579283) (lf 3244351) (lf 9003056039848619868208) (lf 10671579283)) (node (lf 7852171315) (lf 1116979577328959518) (lf 7852171315) (lf 7852171315)) (node (lf 8117504253868195217548) (lf 1004406080526581774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930162339885) (lf 846764700405825550) (lf 59930162339885) (lf 59930162339885)))))) (node (node (node (node (node (lf 548869) (lf 110016824868412175078228012) (lf 1071944681774759950) (lf 548869)) (node (lf 10805797005) (lf 3506497) (lf 8560118010396182773810) (lf 10805797005)) (node (lf 3825639445) (lf 94566321848360) (lf 3825639445) (lf 3825639445)) (node (lf 1695823) (lf 950352989795991572) (lf 1695823) (lf 1695823))) (node (node (lf 110510650499207) (lf 1085498367919587536) (lf 8707709960891962720276) (lf 110510650499207)) (node (lf 127005338427527) (lf 3309941) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416630936) (lf 94564442964012) (lf 12416630936) (lf 12416630936)) (node (lf 1744981) (lf 1044951123972915250) (lf 1744981) (lf 1744981))) (node (node (lf 113810124955787) (lf 16846250171) (lf 936853186835775550) (lf 113810124955787)) (node (lf 59927477723149) (lf 7600842263873569800208) (lf 59927477723149) (lf 59927477723149)) (node (lf 69823216705583) (lf 837769594705231926) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 855771899257929736) (lf 2056413) (lf 2056413))) (node (node (lf 83418980840614172431630340) (lf 3424537) (lf 6567833617236861780010) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 9150404799263056248856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933166948361) (lf 8456732736) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 1335435) (lf 69826438324303) (lf 8560136005003482988558) (lf 1335435)) (node (lf 990895282853200020) (lf 3408207) (lf 8560136028093227171896) (lf 990895282853200020)) (node (lf 93696104730989123407855638) (lf 100059853537320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405532684431) (lf 116011228725310) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 5033517067) (lf 2007157) (lf 1044926383753330726) (lf 5033517067)) (node (lf 7046832169) (lf 13087014952) (lf 7046832169) (lf 7046832169)) (node (lf 105016045559979) (lf 918829986595995694) (lf 105016045559979) (lf 105016045559979)) (node (lf 974937) (lf 1062952873400983612) (lf 974937) (lf 974937))) (node (node (lf 44531361898505) (lf 8523817073) (lf 1099009161700474990) (lf 44531361898505)) (node (lf 1062952877965025420) (lf 954842291477413904) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 105015575691422) (lf 954865381221597242) (lf 105015575691422) (lf 105015575691422)) (node (lf 8389369941) (lf 8781397851398063046664) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268893331) (lf 3211559) (lf 8560136020396645777450) (lf 10268893331)) (node (lf 35737416572945) (lf 86865713889310) (lf 35737416572945) (lf 35737416572945)) (node (lf 119310502109321) (lf 1080977167783559246) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 846764700271607820) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10000343173) (lf 1080995317913600174) (lf 1071944682177413140) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 3391835) (lf 8560172059089269456956) (lf 8191210140627843104918)) (node (lf 135802505322663) (lf 109959619084328) (lf 135802505322663) (lf 135802505322663)) (node (lf 44535388905489) (lf 1004407181648838694) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 9887797121270128132100) (lf 2023543) (lf 828759099197292592) (lf 9887797121270128132100)) (node (lf 102816082665643) (lf 10939777088) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224227824150620029098) (lf 1116992771199516724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827015) (lf 6124949611188743929864) (lf 1827015) (lf 1827015))) (node (node (lf 97316511015049) (lf 14167666970339759226944) (lf 7674647266661679644710) (lf 97316511015049)) (node (lf 61027123585067) (lf 927820696397660176) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663171) (lf 102263038115898) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 6936777487219280986120) (lf 876647) (lf 876647))) (node (node (lf 10330573028832560971784) (lf 3178801) (lf 9002812845468741419056) (lf 10330573028832560971784)) (node (lf 1080961229026328720) (lf 86869874737182) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15772262603) (lf 8456732768) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 8560054939110678544396) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 11208351879) (lf 62129722695729) (lf 7674638249566820237332) (lf 11208351879)) (node (lf 3557138437) (lf 3178861) (lf 3557138437) (lf 3557138437)) (node (lf 66524279136281) (lf 136347764326440) (lf 66524279136281) (lf 66524279136281)) (node (lf 132505178595473) (lf 1098994318964588586) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 43431850270731) (lf 136905775456441) (lf 1071954578587369522) (lf 43431850270731)) (node (lf 59926672416811) (lf 711647914283483152) (lf 59926672416811) (lf 59926672416811)) (node (lf 12685099180) (lf 112158508154932) (lf 12685099180) (lf 12685099180)) (node (lf 16711885013) (lf 6124985639985762959368) (lf 16711885013) (lf 16711885013))) (node (node (lf 7674566190327676371080) (lf 3195149) (lf 9002857875967457067046) (lf 7674566190327676371080)) (node (lf 131404458762415) (lf 711652310450946072) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670170696942895236) (lf 1117005965339246656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 8781496930589865377800) (lf 1990851) (lf 1990851))) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 8560145030894435418160) (lf 7969714099905612644488)) (node (lf 837769598262853778) (lf 900806795214782494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130305886871749) (lf 1004396184787566604) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8781496932788888633356) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 548883) (lf 130307900154029) (lf 8707610878401625505806) (lf 548883)) (node (lf 10805747853) (lf 3195205) (lf 8560136024794692288562) (lf 10805747853)) (node (lf 64325524299797) (lf 927837185984806952) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644900102929465358) (lf 950367283447365652) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 110511187370117) (lf 1085498367650955440) (lf 8707718968091217477652) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 3473785) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 136351858475160) (lf 94566322274348) (lf 136351858475160) (lf 136351858475160)) (node (lf 102762974726248130400632852) (lf 950363987328352312) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 113811198828687) (lf 8389566573) (lf 936856485370658884) (lf 113811198828687)) (node (lf 103915460059277) (lf 783705508455759888) (lf 103915460059277) (lf 103915460059277)) (node (lf 69823216672799) (lf 1116992771199598646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 1071944681372106760) (lf 1826971) (lf 1826971))) (node (node (lf 14295408787) (lf 3408159) (lf 8560081977201117233194) (lf 14295408787)) (node (lf 35737416622125) (lf 83571205734424) (lf 35737416622125) (lf 35737416622125)) (node (lf 99135164195684672269221896) (lf 1080973869248675912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 6567680478356856487948) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1089541) (lf 110620845065368920025317422) (lf 8781713106670514438158) (lf 1089541)) (node (lf 1302559) (lf 3244369) (lf 7231979461982978293816) (lf 1302559)) (node (lf 101717107957911) (lf 102258876825640) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092566125265038) (lf 116012436684880) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 13624254603) (lf 66528305913909) (lf 792727003643379754) (lf 13624254603)) (node (lf 31339370061833) (lf 918841538044854318) (lf 31339370061833) (lf 31339370061833)) (node (lf 103916399648923) (lf 1116988373153087534) (lf 103916399648923) (lf 103916399648923)) (node (lf 974919) (lf 950367286265937982) (lf 974919) (lf 974919))) (node (node (lf 44533509398541) (lf 8523751489) (lf 8560054953404329705510) (lf 44533509398541)) (node (lf 26941189349391) (lf 79173159223312) (lf 26941189349391) (lf 26941189349391)) (node (lf 35738356228145) (lf 102262903406650) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 7010528434717234380808) (lf 1810637) (lf 1810637))) (node (node (lf 10671546515) (lf 3326247) (lf 9002866885365735079978) (lf 10671546515)) (node (lf 91880723694654925561987088) (lf 86869740421150) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107132035209) (lf 1117005965742243918) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1044923083876270092) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 13221666949) (lf 62129856946281) (lf 6789149498030877360148) (lf 13221666949)) (node (lf 10805829785) (lf 3440993) (lf 8707800054874742849596) (lf 10805829785)) (node (lf 9076626847213796245654) (lf 113256140750888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192777) (lf 1004399485335765034) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 11610988683) (lf 16712130743) (lf 936845490254381104) (lf 11610988683)) (node (lf 129205167038635) (lf 10939777120) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224227823600260169882) (lf 113254932676660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1630359) (lf 7231754255613330292744) (lf 1630359) (lf 1630359))) (node (node (lf 114910844559503) (lf 3219847) (lf 7010591501604692099110) (lf 114910844559503)) (node (lf 61026049777679) (lf 1080943082923098128) (lf 61026049777679) (lf 61026049777679)) (node (lf 97926681115941660810297348) (lf 1080973869248479296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13060808272824844976194) (lf 6936804508817045258248) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 101715631349911) (lf 3162419) (lf 7674674293757002055728) (lf 101715631349911)) (node (lf 1466419) (lf 819742001921966110) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 116009886015530) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 6936768482219049484300) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 7305658333200028598407) (lf 7584161841) (lf 6936777493816350752788) (lf 7305658333200028598407)) (node (lf 1315106069726691332) (lf 3342701) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 31339638497305) (lf 6862972516317008347180) (lf 31339638497305) (lf 31339638497305)) (node (lf 132505178546321) (lf 846773493344731184) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 43433863667727) (lf 136904835801273) (lf 936849888300892216) (lf 43433863667727)) (node (lf 33538124898317) (lf 900799095143464976) (lf 33538124898317) (lf 33538124898317)) (node (lf 35738356244511) (lf 1080980466318344244) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 6936642379230459625480) (lf 16711884953) (lf 16711884953))) (node (node (lf 7674638256168252833928) (lf 3211535) (lf 7674728331454972461094) (lf 7674638256168252833928)) (node (lf 131403384971431) (lf 83567179005976) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893181639) (lf 1117009263874179136) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 8781505937789120135176) (lf 7852597349) (lf 7852597349))) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 8560172052492199690288) (lf 7969822190145161560200)) (node (lf 8929061901273685835922) (lf 8855364983772758523934) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724033677) (lf 1004406080392364044) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155))))) (node (node (node (node (lf 1204357) (lf 1080994218402152652) (lf 6936768483318561112078) (lf 1204357)) (node (lf 14832377997) (lf 3342661) (lf 8707718984583891894322) (lf 14832377997)) (node (lf 34638441930803) (lf 95665833492520) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405666967755) (lf 122606956314666) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 900799099506311300) (lf 111830139851395719213236274) (lf 9002947938064399990804) (lf 900799099506311300)) (node (lf 2751782921) (lf 3416479) (lf 2751782921) (lf 2751782921)) (node (lf 34638710399019) (lf 837765192095268910) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704470204565) (lf 950367286131720252) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7600842271574581174410) (lf 68727329366077) (lf 1098986071956291652) (lf 7600842271574581174410)) (node (lf 130304812916909) (lf 79171280076816) (lf 130304812916909) (lf 130304812916909)) (node (lf 105015911309487) (lf 954863184882860086) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056395) (lf 6567788562548890320904) (lf 2056395) (lf 2056395))) (node (node (lf 954846693886673028) (lf 3522847) (lf 8560090984400371990570) (lf 954846693886673028)) (node (lf 35737416622097) (lf 918817893310365720) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595147973) (lf 109959619510344) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 6272559594774731063308) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 4630585349) (lf 132507192090799) (lf 801728704534691860) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 3424597) (lf 9003056044246666379320) (lf 10551960982613777367054)) (node (lf 135802505339063) (lf 112155286831144) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412365) (lf 130856850292846) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 13624500363) (lf 112434676543674628493180980) (lf 855777398426681386) (lf 13624500363)) (node (lf 89464347826477860678582280) (lf 13086752820) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 105015911276715) (lf 927837189206294574) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 950373883738456132) (lf 1777875) (lf 1777875))) (node (node (lf 10035389090457605750796) (lf 8389599297) (lf 7010555472807673069606) (lf 10035389090457605750796)) (node (lf 61026184060967) (lf 8855337954478412857360) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362575929) (lf 918836586887086138) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 8781415865796572561416) (lf 778271) (lf 778271))) (node (node (lf 12282159239) (lf 3244331) (lf 9003056036550084984874) (lf 12282159239)) (node (lf 91882494649641645491159056) (lf 6715398556030482104350) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8560226109437932765320) (lf 1080980467123880020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 6789149493632830849036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 2617319431) (lf 7584211049) (lf 8560036929110215540756) (lf 2617319431)) (node (lf 88521290481808) (lf 3162467) (lf 8781695117560772362300) (lf 88521290481808)) (node (lf 35737953558581) (lf 116554675683368) (lf 35737953558581) (lf 35737953558581)) (node (lf 101553901283135817486237712) (lf 1004406082405629994) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 11611021453) (lf 2039929) (lf 1098975076840013872) (lf 11611021453)) (node (lf 8633913991695816810658) (lf 684626312492679184) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 35738221977645) (lf 136347495432244) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510288981) (lf 6272532570977943535624) (lf 6510288981) (lf 6510288981))) (node (node (lf 97317584773261) (lf 3318163) (lf 8707691956389057855526) (lf 97317584773261)) (node (lf 97318524510375) (lf 9150666003643397701648) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713432342661) (lf 927853678659469376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8560117987306438590472) (lf 1876131) (lf 1876131))) (node (node (lf 101715094446217) (lf 3309875) (lf 7010609521500759752752) (lf 101715094446217)) (node (lf 11289920815357227335731) (lf 837756400431480862) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 44535388872717) (lf 1004403881100640264) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227)))) (node (node (node (lf 40134926016521) (lf 132507192107185) (lf 6936804515414115024916) (lf 40134926016521)) (node (lf 30239724216359) (lf 3285391) (lf 30239724216359) (lf 30239724216359)) (node (lf 66524816023593) (lf 783720901618548780) (lf 66524816023593) (lf 66524816023593)) (node (lf 1080978823360086160) (lf 1044951123838697520) (lf 1080978823360086160) (lf 1080978823360086160))) (node (node (lf 113809185431691) (lf 9187586568371679461560) (lf 855787294031331388) (lf 113809185431691)) (node (lf 3288702989) (lf 1080943082922639376) (lf 3288702989) (lf 3288702989)) (node (lf 69823350956087) (lf 136347495694388) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 8707529810309797806088) (lf 679963) (lf 679963))) (node (node (lf 12013707411) (lf 3440913) (lf 8781587019075087368230) (lf 12013707411)) (node (lf 105015105872015) (lf 83571339755544) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165191) (lf 136347495694400) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269907) (lf 3277117) (lf 8781587024572645507120) (lf 1269907)) (node (lf 33538661834773) (lf 86869740879902) (lf 33538661834773) (lf 33538661834773)) (node (lf 130305886822541) (lf 950352989393338382) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 765699907113009166) (lf 59930564993069) (lf 59930564993069))))) (node (node (node (node (lf 1204359) (lf 1067481769849749676) (lf 7674674275065304383502) (lf 1204359)) (node (lf 14832607381) (lf 3375437) (lf 9003056040948131495986) (lf 14832607381)) (node (lf 34638307581975) (lf 112155286732840) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405666967695) (lf 122607493185586) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 1138699) (lf 16846348531) (lf 846768000148668454) (lf 1138699)) (node (lf 57727649128487) (lf 3473791) (lf 57727649128487) (lf 57727649128487)) (node (lf 94905178124558541550665770) (lf 6863008546213539004462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9002984002601856041108) (lf 1044951124644003900) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 9346855575561) (lf 8523849849) (lf 1062977066146562152) (lf 9346855575561)) (node (lf 1062952877965025450) (lf 837748703850086416) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 860289795624386718) (lf 1080963974449463350) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749))) (node (node (lf 3691192343) (lf 3260709) (lf 8707691958588081111082) (lf 3691192343)) (node (lf 62125695672361) (lf 83571340443672) (lf 62125695672361) (lf 62125695672361)) (node (lf 128106595147913) (lf 112158508318796) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 747685508469276684) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 172037) (lf 131407143362735) (lf 882793497827508244) (lf 172037)) (node (lf 105014166282383) (lf 3359063) (lf 8707718990081450033212) (lf 105014166282383)) (node (lf 105015642841239) (lf 136347495432232) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192783) (lf 1004399485067329574) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 9887652990688889487364) (lf 136355885498580) (lf 1062942981286101034) (lf 9887652990688889487364)) (node (lf 10994736881380318609451) (lf 13087014976) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 138001528610987) (lf 1116988373421981742) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 1099005867393450088) (lf 1777815) (lf 1777815))) (node (node (lf 88520417992845) (lf 8121098337) (lf 9002803832771928522790) (lf 88520417992845)) (node (lf 34637770743847) (lf 8855355968876922372112) (lf 34637770743847) (lf 34637770743847)) (node (lf 565315) (lf 954865384040333370) (lf 565315) (lf 565315)) (node (lf 843877) (lf 7231916385199915925512) (lf 843877) (lf 843877))) (node (node (lf 10330573011789929414664) (lf 3408175) (lf 7010564485504485965872) (lf 10330573011789929414664)) (node (lf 132503030849681) (lf 783713204902936606) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663051) (lf 131949717749856) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 6567806579146423091212) (lf 136905372803303) (lf 136905372803303)))) (node (node (node (lf 10134560903) (lf 7584210993) (lf 6567833605142233874452) (lf 10134560903)) (node (lf 3557138473) (lf 3211625) (lf 8560172060188781084734) (lf 3557138473)) (node (lf 35737953558553) (lf 8456503336) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178595533) (lf 950373881993625642) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 13758472325) (lf 8121032761) (lf 882803394237464626) (lf 13758472325)) (node (lf 1417261) (lf 684626316653428752) (lf 1417261) (lf 1417261)) (node (lf 95509714830349899919687724) (lf 109959484866612) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510288921) (lf 7010402333927667777544) (lf 6510288921) (lf 6510288921))) (node (node (lf 114909770817673) (lf 3227913) (lf 7674692302657953431590) (lf 114909770817673)) (node (lf 105015240155303) (lf 1116971880881782800) (lf 105015240155303) (lf 105015240155303)) (node (lf 117111747289221) (lf 112158642372672) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 7231970428395444469768) (lf 1892515) (lf 1892515))) (node (node (lf 119307817394313) (lf 3359031) (lf 8707709976285125509168) (lf 119307817394313)) (node (lf 102816619585683) (lf 86869740617758) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344237589254090412032012) (lf 950373879711924232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 7231970430594467725324) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 79791760605869319544422404) (lf 132507057856721) (lf 7010609506107596963860) (lf 79791760605869319544422404)) (node (lf 10847144912192706764806) (lf 3391859) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 94300641436780481776877608) (lf 94566321913900) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1745107) (lf 950362887414054962) (lf 1745107) (lf 1745107))) (node (node (lf 96217938927759) (lf 8523849851) (lf 1062952876890751036) (lf 96217938927759)) (node (lf 59926672416781) (lf 8855211853688846254096) (lf 59926672416781) (lf 59926672416781)) (node (lf 34638576148527) (lf 131949851967540) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 792721504474628104) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1220629) (lf 3277077) (lf 9003056034351061729318) (lf 1220629)) (node (lf 7010555477762724118670) (lf 83569326587928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 40136939708425) (lf 131949717749824) (lf 40136939708425) (lf 40136939708425)) (node (lf 827461) (lf 9002947931467330224136) (lf 827461) (lf 827461))) (node (node (lf 10671579275) (lf 3277119) (lf 9003083061446384140336) (lf 10671579275)) (node (lf 64324987412501) (lf 86869875327006) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707800064226900869260) (lf 1004407180038225934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 855771899660582926) (lf 68726792233005) (lf 68726792233005)))))))
set_option maxRecDepth 524288 in
private def p40918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10242088f551de610b4145828f24ce0ef403588a125421f3a9cfc7850f4609646ef8de1273e3dfc204840d08223d547b08ef3085a0c5c145828f24ce019c03588a1070a4a8443987cea73f1e149cf53a18ed61df43bf8f7f1ee64e7e44e88bd118623ac34b8f55080e3bca220c7a304b2377c6f082730ed61de43be877f1ef63dfc7b9889d0a861da440687cd0f9e238c950844100d60a3a9cdd3971ef21e8c12c89990076126c9cd82730e861dac3bc877d0efe0f5c1ed8f7b1efe3dcc20a841702e60a3c7aa8ef3002623ac94b88150f994e6e9cb8f790f4628341f883fb07fa3d547798f7f11d61e0c3e8857d27363dcc9cec69711894e6e01d853f0efe153c34388c4a72f0964533899912ca028c01d877304de09cc15382ab1e823d5454483171ef64e5c427884d1efa1ea41b183cb0516047421680c31e92174c2ed9399a71e3dca9cbc7db1bbe378440288032566174c7b9938f1e9210b424484870dde4e4c4878f7ea72b01b41475393885a096444e88e507d6007c0bc828f27231eb4369538f87f60ff47798f7f271b013c94b4a8984b23d8495583f5081a3d247bf842d113a499a4acc8df1ea923ee4ac8a8891e723cc35e88faa717272c9c4ca8b14c10816102820300594e1e43783b0a70b21bc3da5383934a26cc13e938180120b029bfc85f07614df648b8c9aa6f721ac7bd447f8762249c23f53799efa0df47705377936e4c4c95753758fba3df24a5c9b3129627cc26e4949929200429b9c91109bd4dc619d83b0a6df1f9c40c4abb9da23dec2a18f730bfe176c55d536d88320f5a9afc32926ba01647b5935f04f94dae44e8f7ea6d308fc784536791863dfa9b1d3631efd4d967bd9363922e13829b0c32904f609f420e80591ed60dc4770535f8f320dcc7be535d8652106c13d82790f3201647be83751dc14d6e42d87b4a6b31fbc38e5357951629aa9aad305076d4d4e985881ea6a33b449a7c2151e114d3634386891ee64d2e2a193498bee15a22fac53f0ef61a242a845e78bea179c38e498b9522273a4adc95b13154d1e38b8600a68b22dc0c48a8792ae2a1a9a1c9d3151626da99ec8b70ba64cf29a0c3791ed54cfe9888490a67b1a1c344933b8ad23dca99cc0690da54cde2a18568a66b01b4369533394264cc653b8a8492a705cc44a8a0d1426252c4a989cf12fe2a141ec88b508ce061a959c7db0146176c959532f93662a44506532d95262722995cf7d1dc24ca60588848a64f0a24145801d0eb20b72992c7a31ef14ace95982c0a5734ae4160532382ee4b32990c57d0acd4c7e4ac8a6ea63b2a444d2531ba5d60b0a98cc7750a7e00f42ed85511162201a98bc27d00b23b8298ac5d3018d4c4e4a889a8a623075478446278a8a01a431387a70af54af695e8f32a61f1f6c15f530d902e4c2e3f187e50e394c267998f41254e0cb421e8f6aa60f087c38e5305934a2a444e34aaf9da23dec2a18f730bfe176c55752ed895a4bb2981c89d11794c0605182e505794bfe4d392fd952626d297dc013002a0a343ac82d8a5f305cc1ea52f781460b143eb87dd0fb63df47bd887710314ad619f92b51e654bd648d8512a5e7254c4ea52f183f6132295ac329069a0d2c95a52ef8ec22062976c7e705b5255e4ab8980a5d72a444d952e9934e2a4c4e852e782ae3c22972c21b1ec14b8e76892e1841e3c22302c6bf08a117fe30287050bfd4b7e00f8573032e1bb42dd52dd900e4b6e06392d994da4b5e524896aa5ab1b94969c72d0d394ae695c89b2a5a325a4967ca8b14214ae64a592b8a59b22741f652cb86b20b52964ca6b258f2a2c4ce52c580ce0a32961c779007e09ca960c7f1016e0b6a95fc177113a12b41f652bd895a3d8295dcef325560fec7a484ad09cd4ae64b280c6a56f254452d874ea56b3b847be80b10fda0b62959c80513662a4453352b18636207640e875310414abe02c834104f94ab654e898c82333e046bf4117822e007408c52ab9ec2102c779446188ee118423c8b6ca10b3d8429b8f549f0324cc48f89371b013dbe12e81f703f60fb2769cf751f02176c7694f37881a10448424f2f80ae1e5c13e4ee383f202dc38e4edf81621f9c16e4ed79dbe3b5c77183451e6d3b5e1a883471dad3b7e7978edf06923dba954c3c101ae05aa953cf211e820cac79947d581f24a923e9c7d50ea21f4a77cc3fd07f63be2952c1f504894a8e39c9286a54316942cb86d2a53f1fbc16c489f8da61c7444f88d4a53b241c4828768a53749e4126929983fe00b22dec79704fd16de2de86bb0b6d4a5e2a186970f1615a23f4c7eb0fd21c7294ac1f703f200b2949c6ed03d94a4652687bd952e28d23ddc7bd0e7e1eea947c1ff01714a362e085dea517173431852898e7215bc2e2865d0c554a1e2b7862ea50b17142fd48498fda0b72423c8490eb2211a941c1c52503263454e8982a4ff1214263c6ef03d907be16a82d903f61fbc3f8871c83cb07bc35f81e4896712cc05a82da898b131c38d84c4a4fb1f6c401527b8f221f744175279835e07f412652778402091a93ac45709d60f44213527387a2134c209527189ea49b2937c48903d148560fa8246998f0f4490a4b87970e331c687845b19ad2e1e5c68b8708ae2e02663c46b08be331a936c1a5046549ae7be8f7b10aa3d02055c0ab015e1c72934c347092e0afa933c17707d5) (ReplayFast.packedGroup 6 0x218c93e53c78fb6201a9e2c79f0ed14c5e12e931705ba009405883ef1dc2105402c827ea62f0ca41ad9316a7870c2c16d53bf8ae600b29ddc0a3018d4dce449875b0eaa1df49b987cd11ae244445953738efa213443d88811efa3dec48b9372a73714fc344854e929f3d044a782931e4210b412e82a71ef21e8c147806b00da007c6ef8de107d61d5445086d311de123437687d0929f3d0412e894f085a4efc24993bb1e664e6c147875b0f521e8c7be8f790ee64f1a9cdc49300ce4f14770889d27363dfa9ddcf41129e4efc9e1832906de0dac2568f7d1ed63d8417a885f27754f0e216825d27864f1414453c784ba0b8419887dd057e26dc545899d04de00fc9338ef2a78b10b412e801f07d54f0e216825d0eb60a2a9cdc77d065e0b8405282bd136e2a2c4ce939b04da09bc7b0841127651d7e3af8290a78309743ac87610522007c1f753bf929e10b412e93c10ebe4efa9e0c94f085a09743ad83e8a68302949a053bf929e10b412e828ea77b3df47b592698fba49a29ddd39b0a564ee64cd932d07614d0617a82c118361f7424b93411ef94ede00e802505221d6c1f7494f9e820974790894f06520cd4953833706663b847be8f6b01621fb425b82dc929f3d044a78a9113324e6c7b092ed274e4ed413752fd82ee097493383ed082a124c25682791e66269c97e82bca74f1df47bf889d274d4bb612e82df05ee0b8417c8ed11e663dec05692eca74f1dac3b993a71ef14ed601f93b380764ebe77993ad84363b429cdc25d09a20bd44a88f7f113a4e6c9d68f7b0ef209b413792ab005e010c01d926702ee3dcc768878b0d2e065c460820f24fd4eb612e889d2736377c6f08787269209ac13792ab0efe1dcc9338f731ef210c42a1804f0d2e4a842b353498f0e00bc021803f00763dcc7798ed10a861a5c9a449518efa1034136494f9e423d044a78950a6e71f64401534d8142048405f494f9366269412e8415129e10ac13c878f0e7e1d1c3cc8f6b0002002402c8f7d1dc24d3413782c113363ccc54987ed06ea02c44e482dd095a3d8429583b1109a210a9a6c25d05be0bdc17a82e11da23d8479980ad095a0dd416a49519e423d0412e895107ce0fac44e8f7f275e1df4249933d1e6612dc2568f6b1ec214ac206826d133a2a2c4fa9372a67b26cc4d282bf057a1d1c004827c92a326cc7908f4104ba009400b802b02e205ec0bc81771de600fc4a893ad07d21d543b088931146228444e8f7f0efa1044138899d133e2a2c53b8a6b12fe2a149d8934d05b64cf47b083111ef64ecc48788b6a7671df46ef8de10d0e1a247b985670ad24a842e98f7910ce201299ec4110efa4ecc7bd8917267a201a9d9c411007e377c6f081890d0e1a247b985e70ad14d3601f84110efa09c44cf8a7712fe26cc4d28f411e664e0c15f82c10f32002405180a51efa09e47688ee127664ed418f934d03114ed601f84110efa09c44ce8a8b14d60c6c7bd886b121e49f29d9cc6d06fa3dac2758c78a7630b7c17082db1e654eb69d693af85ea0b8495e53ad89263bcc01f82bf1e6612dc2568f6b1ec24aac295939704d525460bb8ef3007e26cc4d28f211e821d043a3827b04fa002402c8ee112a2124c60d8f33096e12b47b58f6125560bd42958271272f267454589f509b9306e17082bc92a31d043eb81771de600fc0128f4104ba0fa43aa889d1efe1044138899b133a2a4c54589c912d225447bd8c0918364e5c79987dd1efa0df47b584eb183925463eb87db12a20b747995397807e0dc416d83131ed60b7c1888ed11ec214ac06383b10ba6213440b49518fb61f6479983751ef9253e20a842d1e420a4c13d4597814600ec7b589990b2e0b0415e87410fb6124c24b849b04de3dec7b08f49062e09747a082a705460a4c7bc8f551e421e8c216828f0ebf007c1f34597933200ec7b58ddf1bc226dc4a889d3272e3c844a7827304d61d0c3b587790efa1dcc3bf8293052a3dec7bf8f791ee63d047aa88eb11020c5c3e987cd1ec2165c2d2875b0ebe1e7c24b86d327363d2420e83d6a73710bc0bc83ea929f26dc4a889d3272e3c844da894f134e299c506899900763dac6ef8de127363dec3ed877904de0a5414c8f551ef24acc7bf83fd08224c647a48ef31ee6150c3c2804f2756239c48788070ba61594950842f0396121a9d5c78509121244217843103b64e8695086d30f421f42959cf21133200ec3bc826f05323de414a8f5511d61e0c2448491035a4e847a4845307f6234c4688ef32566230434b8f72a7431e0c9d5539ba7363dfc3c393a104de1cfc3b9827b1ef2107420d8f491eaa4eae44e93a791d622f29d0c7871bbe3784149829505323d047aa8f7911020c5c4758f6125561f343e983f50eb61d7c3d0879f1e92499c460842f273f1b94369539b8efa10341378f6105260c5c7a05397941a266415c803b01763dac6ef8de104b24e5c7bc87a327363d2422093a104de4e7c7b992b31ef64e9c7bf840908223d54779842d051e499c035806d11421b4c4778488a74f1e047b9889d274e22047a088bd05464ea64758f54a74f1e0429f87cf0afa153c34388c2a56714fc01d8a67141a1f6c95985db263221342a68f7f0afa4e8e3c187cea73f09649cf8321064a4e8c7bf93a71eaa101c779817709ca4b329d3c8eb274b10b424453a38f0a1e8c12c8ddf1bc2)) (q (ReplayFast.packedGroup 6 0x3dac3b383e1086210bc249894f04ba4e9c25684b1095e3ccc19f84e1257a3dec98789b7151626744b58ed10436377c6f08ef3007e4b0c208826f1efe0a647bc92b38f064ca24b5cf6b1e420cfc98789bd140629bc4dd8a4912d626d45498a73136e2a2c508899d13662a443ed8ddf1bc200ec051859727b609bc95982991efe3de4208931927be3bcc7b983cd0a86013c9508785023a15942e980c2a57b0c5c95e821b1da200ec9b982bd136e26ec5458a49133a25ac13782991ef222049fb83cca57b377c6f08ef327ca00fc7bf841127b513869e9876687cb1d9c2708f7b07ca0c0c17692bc87cb0f94a008f7f0efa1d9c249894f04ba500c768803b27da3d8425684a51e663dac9ea93db08223bcc9888486a7db500c768803b09c23dec1f294011efe1df43b3849327f6245c9f6540389c23dec1f294011efe1df43b38493129e500c18a8f6127f6245ca0393eca6d3004c9b48110a80f13847bd894f28060c2c79987db07ca50047bf83151ec2245c9fd877d0ece124c12e8003007e0b0c77989b724ce2a2c4498a831166235c244540389c23dec1f294011efe500c01f8ef304363d849fd8c7f922e31faa01c3e528023dfca0193fb082250167b0821b1de5500e2708f7b07ca50047bf877d0ece124c139899d151627d4a018f33095a12dc7b08f6b122e14b426f5403933a2a2c5358999152226cc2708f7b07ca50047bf877d0ece124c4a7825d0fb64c3c161832927aa02947b58ee1094a05047b083c9122e213493e53ffa5d62662270c76727fe07ec270540184ba22741f553d5868a0cfc9ea8ee100ce3c829ffc3e512cb097445183ea89c30f943b3894f04ba377c6f084e10ba6179c9b18f731da21dfc021937327b225929feca4914294f66175830125792596249825d018e25a44b28a8b152226744d9827327f60fac7b0875b095a12947998f6b057a0ca419f828b1e414dce04f80a301423ccc770830d0fce4c6e1ad82d889c30f943b38493129e4f6416f8317061a0c647b08f331da200ec051931b26e60b0c3eb93f51ef24fac4ce8a8b13ea4fe427093fb84ba10349b583eaa7f3205c3c389111efd4fde08e80bea7eb1e0440b5373807626dc4de8a8b140626745418a6f27d63de4784894f1ec20f9412e83eb090e22740ea8f7f25564dca98dc30d1e660c6476880a300760c5c16f888110ee3de47be93eb0fba4c6c4cc53f3a63a26629f8cf7d1ed622047bc82990a5a246c62153ef86520d9c9ba82bea7d71dcc9f553ed84e6267454589f509c14fae139826f15124f9a9ecc3e504ba0fac9c9c7550ec2207a1f2c767004a005c0bd83e527263d849e9c4ad27a63cca9c9c2df0ece253c12e8ddf1bc20c0417483031da23ccc7bd84c30fce0b649b180e3077e20729b1c5eb0bf21c721f2c1771de61d9c1f2817127264aac9b18f7b27b23dfc3c393e9807e22f446188eb0d0e3de40c48773130326041398a4913414f6601f877d27b14d8e0bb939325563d84779876709264b0c4ce8a8b13ea4d8c0bb939325563bcc961899d151627d45358f6102e24fa49f581b909194fae961899f14ee25fc01f8182a7d31de43b3849311d63de4431891309be49f42968f33096e3daa9c9c1771de600fc3b383e502f6007c249894f04ba377c6f093a7095a12942588f331ed64f549ed84111efe4f947bd930f136e2a2c4ce826f091223ac4768f7927264f9e14c8f20a7cb0c5c3c388bd118623b4396869b0e3a179c3f2881ea7b709cc4cc8a9113664c3c15f82bd1ef61f7405283171efa3b841b48c6ca7ab0ca419f82891e414e863ed80a30b2e4bac160532991d64e82542c1d509211d9e9ea825d27b61054215842d1ed63c843b38a8527ca3de43b98797053209bc4cc8a91134a09fc13d805906520cfc1a68ee11e664ca47be53e5a7b610c4217825d1bbe37849f28f7f113a4b34475878302ee4e8646084910e5a1ba49d0869aa7cb1d9c20684111ec24f8e779931784223c22542c25d007e00ec7798ed102ee086c9668f61081a3dfa3b3d3db085a3c842158f6b086210bc20a93d5129e09746ef8de1262e0fb496687550ece228c7bf877d150a09cc136802f008600fc01d82991ee63bcc7688f7925420874104856527c317a438e4a858ec2266454889a5150a3de43cb82990b7a09ec02c8329067e3b8479980b105b92a164cf8a77150a26745458a6b13322a44538877d11261d6c3aa93731ec24f7c3e688d71166243c27383171ef54f7e426887b11023df47bd87990fb20d3448d882ca62f4f6c2168f2108563dac218842f082a4f544a78017005605c40bb83e31de600fc9ef8f7f262e230c343818912fe29dc4cf93a704e54c5e3a9876b0f0609cc7bc89990f2e0a6454889a5262d4f7e01f825d0efa09cc4cc899d133e2a445458a77134a25a44bf81890d0e1a247b993dd0ea61e147bc879705324c5e98b827b067e3cca9eecddf1bc215a42b385d325423de43cb82990b7a09ec00492b5018e038476853dba7aa09741f483e7113a05c40bb8f7f1de61df401f841127b309cc4cf8a7712fe060c9ebc1b9090d4f5612e894f27863ccc1748f6127a70bac9a853c385be4f0c2738f60a7870c0418193c31da14f4618082e906063b4479993c39ef602b43f393c2a79f0d6c7be8ee10f324f3602c8280a7970cfc24b82bf057a1d1c0048280a793) (q (ReplayFast.packedGroup 6 0x27cc2cb844109be3b4402183191ee63dec2a18785122e4dac3b44c8598f63c842718f3305be0b447aa8317062a31fc7bd8ed106be10f43bc87db00760b044db8a8b133a09cc137846908b2328263dc4e31e660b7c1688f55052a2abc63d8ee1014a0d0402c8c75080e10242008ef31efe3d8444e92fc98eb01641a08c8504fa1cfc3a3826d27fe31d2642c9a5134e2a445498999136a09b43a08c74955f0a5416f8f6b067e106c63f8f6108022abc548899912a309b44a8826b0ef23dfc9a48f7a98ff0b7c18b83151ef64e847684c7b9e12052c542c23f04ad27de53b89f692974cc4459476789c63ccc16f82d11eaa1f5c3b38ed106320c547bd8f610ef210044a58f21052a09b44cc8a91134a26cc5428f6b18e63df41b38c751dc2377c6f08c7b09723c2410b87e898f73c2411f852498eb02941a082c098e70d0c3cc9382950b106c9e5494b85a23d543b38ed1062a3d8420083191ef61de43eb875909c63ccc16f8a8504e6000c6368f6b0a52125c4a582c298db09741af843d05152a1618a8f610fae0b7c4cc8a9113662a141618493129d2a164ce8a8b13ea0b447aa83151ec2100418c8f7b0eb20b7c12e80a51dc2019c1b08291087a3dac29484971303244c26f494f8fae0b0c16084970652253c7b547678fae138c79982df05a23d5401d80a30ece3dec18b87e11ec23df4200844113322a444d982c3058249a4249832906863dac790894f887a4f02220c2df05a23d54139826b0ee60a547bc84411e411d9e05d84e30fea0c943bc803b0ec20b7c1688f5504ba1d9c34384e507da05c40bb8ef3080e26040c4476789c61de479980a300761f5c3b187610ea60b7c1688f5504ba253c2ed87671ee6005c0278ef3080e09cc4cc8a9113660b0c24983ec929f1de401d87610ea6031c4b48a8b133a09cc2049366900f244c40347678ba6176c99d44e386163b441848f6105be0c347bd891309c515a6036828c89c71de401d82d11eaa3d842008273133a2a2c4fa908509c513861ab83591e423dac14a935c8983065c396822887cb02c498d42d189c23d841f2842d1e4210ac7b5876707be0f84218842f082a253c12e8ddf1bc20b4477992ab007e31cc79984c1098615a454282df27b20c0c95a8ed11ef602b49b187e705b20d741ad8f7d27e23b843cc881b00b21e041408f79134a0a6455dca91133209c2542cc731e664aac7b08493150a26644ce8a91151626944fa8abb1efe31d495a8c6d06ba4f3a63ac30d26c92aee7798ddf1bc24acc7bc82990f2e09ec13f92b500a6002c186830b059a2aec01680510f164fa22b4cddf1bc21df43b98568950b3bcc01f92ab1bbe37845424c739de600fc9558f611bbe37841748aaf15222664542c27327d61df42b4cf7925663dfa168c4e11ec20f942168f2108563dac20a894f05a215a416f830d06323ccc768833f155e2a442cb456985a213847b087671bbe37842b48f7318ea3ccc1748de11bbe1d9c27082d10ad23dcc63a8f3307ca10b4790842b1ed63d8420a8aaf1522266498c8c7327d61df45424c758f12130426187e70bce207a639c4e11ec2377c6f0827327d61034542cf791efe23ac9d5456985a213847b083e5085a3c842158f6b0ece0f8420a894f0a921dfc02185691e660ba4542899915222abe4d289b327952a167b0827327d610347bc8f7f11d622043c09310942b0ba493482bd1efa02941b48ee08ad309741f2842d1e4210ac16884e10ece10544a7856927b24b8a2b4cf6b256a3d842b48c6d18e2136463a456980861dfc7b0835d06b63df49f88ee10f32016414089a51522266413993eb081a3de47bf83cd11d64b9c542816685a313847b083e5085a3c842158f6b0ece0f7c218842f082a253c12e8f7b0ef20c0c95e8999133a2a4454589a5136629ac4b492e127963b447998569256a0b447b985ff0bb631cc6428c7b06ba13647be87d9100d0b4695a8ed100763d847bd8303082a150c0278a1526e6065c16880b103aa059c1e14a159ec23dec18186971efe103463f456984ba1d9c1f2842f08560f7c2168f2109c23dec95e8999152226949708ed1007610547b0830313663dac9e58f331342292450a87790862377c6f082cd155e0d2c77085690d0e25ac7b98543009e1a4c99c802c8ad30f9420a84e11ec20c0c95e8999152226cc2168f2108563dac4d293cb1e661d9c16382cd04ba253c1ef92e11da22674545896914d629c465385d30bb63dcc2a1804f0ad2158c016878525bd329e01d80c70192002408e8ca704fe0a641e593df1ef1329e3bc8747100a326642683ca955f0f9420a84e11ec23dec18192bd13322a444d9842d1e4210ac7b589a527963ccc3b382c7059a097421783df25c23b4401d89a1149228544ce8a8b12d229ac3bc8431155e4ca49b98f730bfe176c6538c99018e1364004880726fb1d1c1405373809e00b402993dd05021e143cb8f78a65300ec7bd87791ec21a1c4b58f730d2e3dfc206937ca57b4af498cc03b25c54af695e8a8b14ea13847b083030ef20f942168f2108563dac3b383e1129e377c6f0827327d610347bc8f7f11d61e0c9d593df262323043e687d30d2a1e842da52bd89c23d84181877907ca1d9c1f08ddf1bc228449708ed1007609cc9f5840d1ef23dfc4758783275623047b9868712d714fc2ed855089c30f942168f210856) (ReplayFast.packedGroup 6 0x27cc15e809f014a300655d8ee0955f110c1688f55052a0aac7908aaf1ef127ce6f08ddf088612ec25c9363096e3ccc21f825d065227cc00e80a917673b841a483411efa3c843d4843d052127ce1948abb13e63b8255dc14126d2038a4f9c3491efa21dc40e4443888627cc9ec8ed11bbe37840fd934f1ec20c0c1748f7b1e66130c9b192e7088627cc9ec8ed1087e0b447aa825d095a02b47b080e308020c0c017804d1ef63dcc3f3877f05b20d5c2708f21134a0a5455d4b7986520d5c50a8f3293e73dac21f82d11eaa27cc2988c7893e73dac21f82d11eaa0974203840908023bcc7bf8f61257e3ccc2988c03052a0aac7908f79194e3b846458345123631c41b18f7c93d31dfc3bc8f731ef6013c2f3929689c7254413593b51ec1110e2218f6b087e0b447aa825d09c60a541558bb31e423de47998ca71dc20d1405289e91ec214a49e8849716f20af46378463136a0d8c5498f7d13f64bd24f4c2d11eaa0aac7bc843f1bbe37846368f7b11021e0440c881d0ec21f943f1872f1ede1c72271c9e91ed5110e2208f6b04ba110c7b093d113e63ccc2718bb3887e0b447aa825d052a0aac7908f790f462eca4f9c25d27a20b447aa8529087e377c6f0849718020a541558f211ef21e8c6538ee1068a029463782bd06c626d47be8a9313f627cc20a92f493e7300412e8c81051e119400f806d00d6320c1f786ef11421b4a2cbc7a91dc2019c14844e392a226644cd8a91152626944f5859688873dac21f82d11eaa110c7bd84e31e4227a41558f7911021e043d187cf13e609541e649f384ba07949498177035a0f9a4f4c2d11eaa14c42208c1c92b322043c087a30f99138e0dc8441087e0b447aa825d052a106c95a895913d227b45488a77134a267c13d82790e7e0004138444388823dac21f82d11eaa09743bc84431ef231b427189e913da2a4453b89a5133e09b413889f300023c8420d92b504f131b63bc8441087e0b447aa825d052a3c843d18ca71dc227cc5d98f330fb602941a282c1136e2a2c4ce827325864eca5d9c35705aa007414649f385da0c147998ed106ae02b416a44e39ed6110c7bc84e30ef206e42208f6b05a23d5412e826d13322a444d289b30b2e3ccc3ed8959082a106c79087a3194e0a2c770832919092566298847c8b2f06e42208f6b087e0b447aa825d1bc2138416a82d7003a0054012802901621d843f683ef1dc23df420a81ad06a211f494d8c6f09de2eca271c779088210fc1688f5504ba0bb41828f331da202b416a84e1134a2a444cc93b504e1110e0dc8441087e0b447aa825d0556138c17683051e663b4405682d509c20d5c4d28f211522106c4f484430901138e1688f5505561de40dc8441087e09b44cc899b15222a4c4d289b313d6110c241848109e613ac637930f09c23cca221c2d112b1110616885971ea910fe1688f5505be11040dc84e306120c5c18a8f331ef63b443bc87db0076028c2218f79055609bc4cc899b15222a4c4d989eb05820b0c249843f1ed613fc276847d0b2f101c2048ef3122e3dfa21fc4e306123ccc18a8ed101460b7c18b8f7b0fb600ec3bc82d11eaa110c7bc82ab04de266454889b30586124c1608329133a2a2c53584410b2e3dcc9e4843f05a2243c7bf889d0f16245c461869103d5165e01d877905a23d54155826f133a2a2c4b48c6c8887110c27183091e660c5476880a300760c5c7bd87db0ef2110416f82d11eaa377c6f08597094a2abc790829504de26644ce8a91151626cc4b482c1065210fc4f98f7318db176c06349f3a62a27ca557c25d087a1e8c1af828a8b2f138c1848f3305a23d5412e8f6b155e31fc79083450b2d110e27183091e6611041688f5504ba1af436888a103d605dc1f69267094a110c5578f20887f06a421f851e93e71e142a192a10ac21594374804f03d5245e12e93228b2f329c77044e38b2e138c79947678fba31ca2cbc2df1ec20b447aa84010b2e3c8414a895113362a4c4f5844103721d9c1a18f7d080214dc24188d711b6237c7bf8f790f061e7443d87cc8ecf3d5414a82df1ec210045578c751dc20d948428c0c8b2f0b447aa8f6108020b7c12e876705563de43d18ca718da3b847b580a5068a14a424b82bd13662a444f9859709be3b4418c89131ef51d9e1688f55080211040dc82df12a226644cd8a91152626cc4f58767122e0d7c1b193bc922f097448b828b003e019c3ad87a907de3b847be8493014a1f741a482c4a57b3df477092b38fba0d24642c0a5058131ee12e83e68ecf0b447aa8401082a10f423e85291ed5110616f84e31e6631ec790844100ce0d84959876709c63ccc18a8c8501463b42959c9171ec14aae0338917922e0b447aa840112a2266454889b304ba0a3414487a9087a4ef2653c3610f464b1248bc2d11eaa0974155932505191d9e2718f3318f63c84220836104ba1d9c7b583471efa1ea4962476798f63c84220836100ce097421e8288888331ec79084e31e663b8422083450692245c7b5444189c63ccc0528c7b1e420b7c1688f55190a3d8420084410ece25444cc8a9113660b043ee89179efa1ea4636476785be3dac24b82bd136e26cc5458a91133a165c1368ed10ef20c647bd444185a23d546428f61080231ec790876709c63ccc16f825d05563de43d18c6d1ed614a424b82bd136e26cc5458a91133a)))) (q (q (ReplayFast.packedGroup 6 0x1104799832905a23d24256933d07f60ff45488ef31efe26644a8934904dd165e2208f3305a23d241fa82e9095912ee1688f49088612b41fd93e2895b110479984e318ea26647708a9106fa1d9c7be444385be139a003c0070e9d11061688f4904b60d641b98f411efa1e649b089a51522299c4cc844105ee0bd417c8ed11ec23dec2538c0088833df41688f4909c60fd47b084a7087e3dec93587790fb2201413785d300864e6221fc31109cd0b461688f55087e3d041518443088227d425d8999152226942cb8f21095a2abc7b58c091e660dc49af8ee098132abc7b584ad0b2e3c84221844113ea12ec4cc8a9105a23d5421f8f4105461d9c63a9378955f12b419485971e42110c22089f50976266454889b3134a0b447aa843f1e820a8c20d935d04f609e47998747270112b61688f55087e3d041518597095a4a9c2218441181112b65578ee10b2e3c84221844113ea12ec4cc8a91134a0b447aa843f1e820a8c12e84ad01623dac4248f7d066e1e6413d84150a412abe2cb8f21088611044fa84bb13322a444d282d11eaa10fc7a082a304ba0cd463a80591e6609f43cc8f7d109202b4768853b155d165e221844113ea12ec4cc8a91136609742cb8f6b087a31c49e08bb318de0b747708f3325663df43d4828a98e3165c7b58443088227d425d8999152226cc1b5837906ee4af47994c6f80ce0a224fac43f1e820bd49768f608b2f0b447aa843f1e8214bc2218441054609742cb832913ea3ccc1b6836f1dc22abc7688c011ef649ac3bc82f9076212e41364aaf888611041688f55087e3d041518aae98031f9c056831305b527d62cb832905a23d5421f8f410a5e110c22082a305c212ec4cc899b15222a4c4d989c907620ebc4fa837b1dc24d0409093511ec127d64fa8f408b2f0b447aa843f1e8214bc2218441054612b479982e1065a12ec4cd8a9313920ec42cb89f590be3df22cbc2d11eaa10fc7a082a3095a3ccc196852f05c2110c22084bb13362a4c4e483b126f61ea421f8f41095a3ccc19682d11eaa14bc17082a30886110425d899b152627241d8884d0fc2210a256c2d11eaa10fc7a0852f0886110415184ad13ea3b842cb80ad1da22abe17b8121097612e41d74597888611041688f55087e3d04151825d05aa212416e82df0fce165a4fac44308820b447aa843f1e820a8c12e80b11dbe0b5442482df0b2f49ac9dc84ba89734cb44cd44ad888610fc7a0825d06760ce4995444385a23d5421f8f410926110c7b5852f0b2e3ccc2568f6108020bd49cb84b88b2f0b447aa843f1e82110c7b5852f09260a8c170832d0b2e27d47b084b91332266c5488a9313664cf44e482bd057e3c841d880a50fae1ea44268ee106f6210a4fac4431ed610fc7a0832d05c20b447aa852f09260a8c6ef8de1096212bc4fa84bb1332266c5488a9313662724980930f07623b447bd884d26c64ac24fac43f1e820b841688f550546377c6f0840708123bcc7bf93b512a209bc4cc8a9113664c0498782bf1da23dec3eb9363063627a63c3881e92a3377c6f089e88b2f110c7b5843f1e820cb417082d11eaa14bc24982a31efa1f7415f89b5152627249bf44bb85a23d5421f8f410546138a25cc2d11eaa10fc7a082a308022542221c49305a23d5421f8f41054612dc25284bb09723ccc7b082e1080225444cc8a911366110c7be833109bf1f7415f444385a23d5421f8f4105463d842008f3305c225444cc8a9108860ca41bc933d1e41110e1688f551ec2100421f8f411e660b8429a82a312a2267454589f509be266c5498a5f13322a444d98ddf1bc2165c3eb87410e8e1f6c7bd8aaf27f2110c9b1831c955f0b447aa843f1e820a8c42688731ef21d7e46f87b48b2f10fc7a08f3305c2097416182bf014a4a9c984859688870b447aa843f1e820a8c3eb87410e8e1f6c7bd88190f0e1e047bf8f7911ba4e1221fc2d11eaa110c21f8401088212947b0443f8ebe3b4401d8aaf088610fc1688c01092612dc25293d91e6609ac0518999133a2a4454589b312d227d49f782c30fae1f6c3ee8f7b1efa21dc63785d3018604741e44c6f9ec24fe484284de980309746008f6127a22abc1689085087e300a636c0b50e39300621f84e693e70d643f382d68ebf09744f9875f27a230023afc25d087e110c4f9894f1e661d7c600d34f1ec1253e05692ca8ebf2abc4f9844112a2266454889b308861d7c403c36726ea201a3afc75f1ef62abc4f9844112a22664548894f18023df43ee8c7325563c82600c141087e21dc1e4494f8ebe3dec55789f3088225444cc8a911366110c21f825d1bc23b840528c751e4210f44a792b31efa1ea443b8291108a007c03683ef0c561d542f5881a976709749db475f955e27cc220895113322a444d9844304ba1f6c403875f003a027c0548bb30581201e194836505820294770475f887e201c2218c010fb62abc4f9844112a2266454889b3088609740528c7505823c841a4843d1efa1ea43af4abb803e31ea403c7db0ef22abc4f9844112a226745458a6b100d27ce5578443087e0b447aa8493096e12947998f6108020ba44a88999133a2a4454589b314d64fbc4f98f7b0ef21f6c161809f014a3b8455d88078ba6201a4f9c443096e3ccc2528f6105d2124c1688f5508022abc4a88999152226cc9f784b9097610fc6ef8de126c6) (q (ReplayFast.packedGroup 6 0x1c7b5841d092a3d8424d8f3309260ca40728059070e09e43f689a5134e2a445498999129a098427183d304ca3b4401d80a104de1d14008426584b602b418782da84c3096c17b93b1015a3b42007c0071ed60ca41688f4904ca3dfc1fe877d112a003c249849b1e66096c1ad835706ba3b847908f7d00b210743cc8281134a269c5488a93133227441ec8005278609ca007c2d11e9209947bf88950efa0ff40038f6b0652377c6f084411e660984790825906c60d843b38f7d1dc2029416289b7151626744e98a5b07ae0f6c20a8417000a003c7aa82730e9e0bb43c787911ef60a3c7bc895900da01ac47388ef0da509862208f3305a23d241328f7f112a0ff40038f6b065210741eb89d514ee26ac4dc84e11dc20da47be87dd0f320982270c0a500b24df4162444185a23d241328f7f112a0ff40038f6b06520d6c1ab835d1dc23c847be841d00b21e641eb92e90501099641084410ed61de43b98f7b1ef22204132830d26dd09964108441000e3dac19482d11e923ccc24d84e11dc20d847908265083a26dc545826284cb001c7b582d11e92126c41084410ee63de43bc8f7b06520afc50a82eb1ec2099476842638e861cfc4d489d304f6098c1eb44e1800e3dac1688f491e66126c5bc8f7d104211043b98f790ef23dec19480e5014a0e241628959136e26d44758a8b15263d544d489fb123613825bcc82108821cfc0038f6b06520b447a4835d06c60da47998f211dc2126c20e8059014a0a0497f82c49043001c7b5832905a23d243eb87470ece3c8420e8b791efa0d741b488211e663b847bd849b00b202943c388770502269c54989b5057a0b7c40c4b7985a23d240038f6b0fba1f647998f7b16f2124c24a843f1ec12de619487671e421d1c1688f49000e3dac20e87dd1e660d6c77080590502269c54989d10fb23dec186874b07ae0fd495d93171ec11d9e1ab836326ea3cca220c0071ed60b447a484410ece105420e84171e423d541b18f7d0f2227d47bc47678f1e001c7b5832905a23d243b38f7d06ba0d8c1b48f331e423b8424d879700b202947bc82c50f0621ec4db8a8b135209e414a93a90f991d9e3a480071ed60ca41688f490f321e447908f7906ae0d847998ee10936029416289b71516274c1ee83d702e60fc47798f5511d64cfa220c4411ef620843b38f7c9043001c7b5832905a23d241ae836306d23ccc7908ee114de107402c89b726260a023b3c4411ef6001c7b5832905a23d244108a93136a29bc799835b06ae3b847908059083a0a044d48a8b14ea1d9a557c2d11e920fc414a84e294df126c176930e89c3001c7b5832905a23d2420b84e10a623ccc24d8512904311047bd80071ed60ca45398767923621444164441800e3dac19482d11e924d243c384411ef21d9c7b0831710423ccc24d8a6f1e420d8c1b08f7d1dc2029416289b5152629cc48d8857105929be0038f6b05a23d243c384411ef24d243b38f61062e2084799849b0652107414c827b134a269c5488a93133226d413892f707f64eba410c0071ed60ca41688f4906b60d5c1ae87e71dc23c847be881900b2107414c884d0b7a201e4d4891b151629d44164767800e3dac1688f4907ea1d9c1748f3306b60d5c7708f2100b2107414c85bd27e609c2220d349110211047b0876706023b4416f92e707991d9e1688f4907ea001c7b58495065209cc4cc8a91134a26cc15f8b791e663c841ad841d279a3b82220c8810f0e4d240038f6b06520b447a4831710321d843f38f330936099476882eb25ee26dc545899d04e60fc49d488bc84cb0c5c440878710321f8c40e8ddf1bc208349b14261850200241624007865211041328f33000e0b7c17082ed05d609847a08f7b1da20d7c1b283671e423b847be82950532016405287dd0f323d547bc88810ece0b144db8a8b1352296c140841513ea0b447a48f7f100e22543a7476784ca3ccc00382ed1ef60b847a082e91ec2124c3b348078f0214fc7b985f710410996220835906d63d041498f20800f11040038a8b136e201c7a082931e420de41bb92bc800f110419482d11e9226744d48a5b04ca29bc1af836506ce3c847708f7d052a0a6402c87dd0f323d547bc8281082a001c4fa8f7e800f0ff444a800704e529be13289d3133a11047a082a305260a9c7aa8f211ef20b447a48a6f1efe0ff444a8273000a00fc01d83db1de63b4424c92e494df10cc4fa426593a611041688f490e861de43be877304c63dec7bf8f7904ca3bcc0b983d907b6105424984991ec21d9c7a082a31eaa27d647584888ecf0c5c27342658efa3dfc3bc8f7b0efe3dcc22082650e820ca402792970ba617dc76880a3257111061688f4908823c841af836b06f20ddc7a08f331efa3b8417087dd256626dc4de8a8b1406267453784e307f60ff41f88ef31efe3d54256876b0efe1dcc2cbcf731ef21a5c47588c4895b0b447a484e307fa3dfc1fd8ef304de00bc02193491ee63dec93592970953174c402444186520b447a484411e66165c7b084a91ef61de43ed82ed095a0fec779876707a2254454589b70582000c004826f27e609e24a8c99d135209bc00082788ecf0bb43bc933d1522266425dc26f00764eb2254c5971ec2110479983290976124c25482e11e820d941b38ee11efa02943ee879926ee0b12254c5971ec212ec25584a90926) (ReplayFast.packedGroup 6 0x6941e88501094227c454b898f046526d60c8818d005926ce2b785ba8a5f14bc60249a98e6e13bc0f98232934b0f44209499d8b26259e51a8a97143525461e884a0929b2a3451b48218d1e07043b3ca35152e26123b2c1a903d11d2e0d681e88ad319fc45d87e90ed114be601893d180d14ae529899489c701c409c44e1931a2a7450244bb8dce23d2259c6df0e7912a6021826e88ff1b94396869a88831cac2a9869a857f1eb43d586d284c71fb442142618ede23643da402ba80222740158768805f09643d69394801f0964007843b0da61eb42b4400f84b20a2c24488cd2721001e3b0876502f60fb2002c2d11e92377c6f0800f1e82098400282df05c20be417b82f51e663dec7688f6104b61f9c60084b3096a4d8c10d8ef3007e0fec0b98007005e09c44cc8a91139e0f6c44a89e91efd00be6f08ddf001e3d0400282f91ef60b8479982f51ec20b7c12d87e709660bdc7688c01096a4d8c3b5881e800f003c7a0800505f23dec1538f7905be37846ef82e11e660bd47b0825b0fce12cc17b8ed1180212d49b18781103d0016130800f1e820ca41688f4904c600144a68f21005e3de415384e313322a444d989cf000e0f6c0068173183611047794007800a003c7a0802f1ef20a9c271899b152627244cc8a9114e2273c4d9894d1e42098c13080071ed60ca41688f490e961d2415f8f3306de0db47be8ee110b620b409083b109ee3b4429592f928091106799836d1dc20484971402f800a09840078f41000e3dac19482d11e9200bc7aa8417054614bc271899913362a4454989f913d6272423f8512805f00bc7bf8005129a3c843d1825904c609840078f41000e3dac1688ddf0882239c2998cc918f22adc60e83ab19b2335448787c51ef64a7440688a50ed111061688f49005e3dfc44a877d000a2534790826109121e8c1688f491bbe378420a843908760f5c25689d51ee629dc02184e0805f00144a68f210f4609840078f4106520b447a48ddf1bc223ac3c187cd0912105421c843b095a3dcc3bf804304e620844cc800d02e62a4477989b3005e306c446836f1e6500161688f4907fa0fc47bf8f55000a10544fa82d11e920fd47b083fb1de6003c7a080071ed60ca47bc82a70ee60f744e58a8b133a12ea002c4a91e420b447a483f11eaa0ff47bf83fb1de6003c7a080071ed60ca40029349005e3de4153877304de266c54989c907bb14cc9c3402f8f0e4d24130800f1e82001c7b583290f4623ac3e687d10ece2314439857d1ee61a1c2998f7d0a7e1dfc48d854f0a26285c5018a00800b0b447a483f11eaa0ff47bf800511d6110478440059ef61de41688f4907fa3dfc1fd8ef304c2003c7a08f79054e219c4a88a8b133a274c530826f005e001402183dd1ee61d242a1878b0d2e4c843db4951801e3d047bd8f7910ce0a9c0038f6b0652272c29983b089530b447a483fd1efe09840078f41000e3dac194841d0526259c7bc87730f2e254413d8a8b134a269c5358a91152626644e8826f000a010c9a483dd1ee63dec3a5938f10ce12a24b3c0071ed6003c7a0853305a23d241fe8f7f07e23d544758293083a0fec779826106521d9c7b9877f12a22a2c4e589fd0762144c49089271b05098e0078f41000e3dac2998262929b003c7a0829305a23d240038f6b083a098419484e313322a444d289cf04f2002c1ea48218f460b447a48ddf1bc2105421c843b07aa12b44ea8f7314ee1dfc270c99f04e511061688f4907f612440ea8ef284c709840078f41000e3dac19482d11e92110477082631e420dec1b68f7d1e661f7415f89b51526272442f83b484c7107414983af13962a2c13189508883003c7a080071ed60ca41688f4908823c8420e829300b20ebc9828278888313842208f548ecf1e2c9ce47458f021f32270c00f1e820ca41688f4907e20a8c1d784b909c511061688f4908820fec9f18a88888309840078f41000e3dac19482d11e9213847be836f1e66029460d89b7136a2a2c549899d13a627242208f7f0efa2254139800507b5138642f891b076a272c4e38a8b152226744e98a7109c209cc00283db0e96165e3a4882c89c31cfc3a0882c8883003c7a08329075e0ed414982a7109a217c7908f791efa1ea41e9c8eb04cb1e0c3e64261800e3dac1688f4909363ccc130836f06da003c13281691e823b4417b8ee102420f4c1518f55054e3de43d1844124d600ec19484e1076a27245498967269913860038f6b001e14cc7a044ad8f0a4a843e844419ed60b447a4849b1e66096c24a8f61092637843f3831109660b6c00e828f0872093457084ef15f90f4e0078f41000e3dac1688f4909363ccc130836d1dc20994768812100760bdc0b484951ec20f4c13787791ef60c4457543d3801e3d040038f6b05a23d2424d8f3304c20db477082651da20484050803b05ee0dbc7be84951ec20ca44cd899d15262a2c4e489690766030c426926b10b6174c3f383111ef20a063c0881a84cb001c7b582d11e92126c79984951ec2124c18784e684c3001c7b582d11e92126c799825b092a3d84249800f1e820ca4790841d0526098477083751efa1e6413d89a51522299c4cc82811da230041328f7b0fae1de417c84ac85030a4c1688f4905ee00ec55784e304de3d541fd83fd0ed61dfc3b98ef30b2e3dfa130c00f1e823c8414982d11e92))) (q (ReplayFast.packedGroup 6 0x6fe3b381bea64f170430553218d9a23e298cc04f0ac94bee3b3868c8bc7178c38e52b18f0a1582939d2d701913cbe2b785b29837118c9884c098132011c024869e953b026454bc04700921a6a549c1b71523018c3694a8d8aba1a62545c7070d3129fe3c3878911e21b342d94a7d836200b250fc5dd0c16289450f4569917215a253dc733263129de128932092a70fcc4a941ef84b607ba538c8c92561285636f8a1493fb1cdc4fe402b84ba00aa534c45724e527e61cd89f894cb1ce460d47318e623022254c77f0951296e39d8a5a94b3096c993494f8616253a4f9c25b13e525ae3bb896a923b0a84797468f84b64bea11ac7370469153629f854c8a9f14fc2a745518a7e1542306c7330c1919f633e868e8d1719f434542318e6e08c211bc737046d1cd639a891c8c271ccc30946118e661842305c7330c15183e399860e92bf2a2c4af4a4595262912507ca93141d25f6549897c93372a4c4cd4a57952629a2511ca7d144525e653e8978936329f44d846b5951a1ad244bca97112d290e54b8a4294432a5c51046ff953a1bfa4f7ca9d13dd280e5018a7a9493280c5324a179406285a518ca49146125c6524897092c329244b049ff94ee27fa4f6ca7713d925fe53b897e8e9f2a443a7494995222522523ca9114e1225e53f88968e9f295c3a74a4594b21d3a37fca450dfd290e52386fe8d6b290c35a4a4194821ad29a4c1a504671cdc11953418dbe1cf6398873ca67f227499ec179085e0faa99dc1f5049e4b7e0d48246a4e31cdc93852cb8dde4b2a96ac6ed25bd4b3633192d48e9712143a543e784ba0f9a23fc67f08fd17d602085f487cb096c1f252c584b24b123eac73b0fa94a9639d92a49dbf096c76f529f84ba4b32945c25b253d3d2639c928a9093096c42445618a8615822b3c5430acd229634188a482fb1a140be428f84b20a3a148c25905210b5612d82d4851b0964146428b84b20a2a144c25905111a8633f86a08d3719fc34d469f8cfe1a7a2e8c5470ba1158e2a185628acb150c2b2462b8e7218aa2bdc5450af50b7612d82dc85af096c16b42db84b60b6a16cc25b05b118b639c862c8c531ce4314462f8e7218ba318c7390c610b461688f4887db09741f643ef84ba0fba1f5c25d07d50fa612e83e8a4cf0974933527f835a49fa125c73b0495485639d9214848b1cec12252778e7649da123c73b048d092639d8248a50314649404c0184b63002653c259194d4b0612d92c0a4f31cec93c532d84aa034c065932b805a26d40d381e6a65301242fe53258dd61f2447b4c8b81b208a2644c1b50a3a093639d824c94c31cec5304c87990e322c64453238ae21b4a990c73b0faa032c09e802d035e4a9298dc72f01b2089298cc2310df6183298bc04701324c5600f8196a623067c259c6df0e62071460184b296f3066c5bc53098dd61f244785301808a024a97fc15f01354bf639680d3032a089297bc72d044e08a40ca818f25eb032c01652ed8e7215bc3694c8b9246322a502c73b14094ba62cf86d294234d5c50852e7914e23ca972c1ad03d516364b3858c81f303cc07c802ca5c71cdc0cd8232a5c3167404d4a1d951a2872500c6e1038926564ca8a010a794b7e0d482530122079a96ac83d250d274e54589d2a5a700bc36952cb919e121447c52bd944a2862943c73b021e4a1a346c67d0d194aee09c8a1d151a25da95cc56d0b214ad65128974a4db233c24288f492ab0eac09c4011802229244aa4f278f021da2529c19b038128ee39b850f24d9282e5298a3a92f7282c4bd4aff9f060a647934a25953a28924fcc3a9074e2bfa0e3c25b13f106f60e386a903794ac6286929288531aa43538428888319fc22052ab8d7e1b4447a52a7919a1efc478529b8da623c43e4857aa52f458c2ec8fb8938b282c4e2529384ee10a254fc6632545270e54f8a7d13854a0639d81b504020932225c5c50e39112622486d1089549ae0cd88209efb064c7bdc1ad0dd207a27b5c7070e121322799c577012d27ae39d89ea9e43187c08b4a078e121c045034ee181224a4a768d2950449378604580850059109e0f984269bbf19fc96a4427884e12844f089f1952e27c266ac67d0a961a2a4efca9d13bd27d639689f4947f2a7451f86b4990719fc9694a0994162822640ca9f145729f45154c7f80c6025a169d29d05a531e6341871c85a7145c26484cb07c20b4a639c7a30f9d31c6055802c98df04140164c1b8cce18ba604c6dd0ca21cf2603c1032511265e5058996980b43ac204910293c72a344f14c03949e261e546898695072334465876894372a2c5414a158e6207cc39e8a4b153a066c2828a14931b286c4c64b798dbe1cc40f98aaf04652bf61a491e08d3b19fc395869c95d719fc34e4ae181b21cbc33085c50bf92ade3c088188d3319fc34c43e782ee0f9a557d28103812a260cd89a894c3094490a4a5b836602762b986d28137026c009809c946f1e0c4614a358dde07a250dca9d149528564c68232940f06d4123474b8dde1d2a3eac1b30fa928160ff80f3048927f623589fc90431b6c33e88209403294c50349fd8cfa1b6c0cd81810382260c4c28a9d152e263451a82330de61a3a4fdc6eb0f9223e24fcc7e705b127d60c982268807071420181be85a70b4c3b449eb8a3206d493b49d5890e23e24e8c7c9111d273e0f989010e6e) (q (ReplayFast.packedGroup 6 0xfa2212c42524c60cc48d74425865a0cec8dc4423884a1acc21154dd854e0ab479c54db8dd61bbc04c54d981620db416c40c1807a153496880c0a9af00d413754d580da019c31543e58fce0c341f254d3a5922012a68c7910ee651e4a6748458fc21ea443a861f1089533e01d826ea99b0dd416c54cb8e7e1d1c40254c980fa285c4b1520581460cac160506d87ea102c836507ba99241ec1fd9204a9930fc42039072a413101c1fd9208a98f017c0e494aca98b20e42ba8628a9871cac2e2865f102215742fd528f820e4a3a9a8c5a90f0a01242b350958d9e167c0f3508385be419c841909506363e7401d82a726a153063c0878711e152fe39780e1045552f60c9872d0dd21a6c575878b25fa089498d80cb0aca024499581e6a9773f3c18291dea9730b5c16e80ad064d52de02487850b521592a5ac35d05b152ce0c9869aa96352c414a82a91e4552c67ab829722a93c5615382ad05323c52a57c7ed2845429e7858297214d3c5ea5782ad05323c5aa57d149052e3d2aa56c0470131438e84e829921c552ae17482eb1fc13f168d283011f8952a6a54830505da3f0aa54cfe505d646a2a53c30105d23f22a52c8730e89528e0e98092a3d347a417a82f9247d47a68f4830323ad3e6e01f804300763e6a436c86d0f6d4ede36b93b6a94325ec52a549f86de0a2aa4ec35d0fda0b5aa4dc2ed208952661f890eca30f461c204840720e9461e905841120d93f2e17582e11f953efe7df82f7230d525e30794958de21cf2085c10b020e00b2a49c6712923224430f8888a91f1cb434c548d81de08da37ac9931456264439b80eb0ada1ad437a860ca91707ec1145489913a31be3c388bc845b51b4116921503ea09240ca81b318dd521e45e878b0d351c263838709099552164be8188a9071b3c0d9862b2903173401644418dca11023f2c7e50ba151fe025804d0d354dbe396819526dd4dce414856d0b824dcc39a40f9a8da03e29d7c4cb275e131297bd29525ed03e607c9299a8da092c12481b3253151f607a80fb005908b6396921528da07d435f81b30492089434d80a9009a00b2111c2230e1208b2a3dc0a90229513e328944e94ef05ac0b680d314ed51e63db94779492268aa3ac1f50e5e089aa39c201049151c635f86cf0b7125be507896e81fb15dc07e862a93bb51c41fd89dca8e340dc20590da939f13544e752f581a64bd2a04d4090a9951be337816ea69f07f49a7546d835e4852a35c61f0ce951a62e0860e90430604410420384060faa9b5c1b326d5519e07f8248a8cb0fd48385463864e3b7c18e49e783ee174438e452b8a56279a4eec3f5207520863938820882719f44ee8412a8c34b1c4b449a593ba2692a2fd46128be462c1808fbca8c30b8417b82f51f85517e17482eb1f9d517617082f905ea46a2a2dc2e905da477a98ac0132629516600a8025032d49ae38f926a96f314245bc545781c20c9a557c19b155e4b8aa2ac671111d514e0279336a8a3040c0b6544f80ea12caa26c7250cf9512e2d5859b0da551263d0879f0da550fe38f867c9a2f345c206943e9a2f440c1fa90e897e7345c5f9850f1b75511e0bb8196a88b152c34654439142499aa20c89d24cd2a66264928b098925364a68a99123150fe1fe90da9d170fd42068e8aa87b0c4c0e3543b859e1da2505c04b032d277650589dc934b13544d254399f163b540958ff88ab715bc33185ba88ff156c0ca847ea86f01cc0de54358cda05a2a19c3e1118550c600a809494731b6451c542f816200b2a16c61f0ced50ae3f6836f05b150a60e08c03282d509e3c588c0a84b060422d81c0a84702b416c542193be260aa0fc83d283b197c316541b80c24c02a0cc0770271505e38f873ca82b152c92254138a1650460748236a81f141411a540d8f0e502e3f08768908b0dec42253b381d64ecc3074c1b80e6306aa04ca171345501e3c48564a80b15ec369540392021bfa9fdc5490c054fe63ad88bca7ef1e2c2b053f18b92180a9f7c89b11794fb60d58096a7d715bc31453e98356079a9f1c66d01b218029efc6bd0da2079a9eec04d0ac54f6e36881e8a7b31e2c2b353d581d608d2993c56d264d4f4e2b387890c014f4612693cf820a042401652858cbe4a124c6c98d0e794f360d48a050faa26d29e5c3e111494f2636881eca78728ac52853bd835207b29dbd3b70cf94ee634693b78f7a293439e53b58a9216e29a4c50103e64d22995c1ab26554ece37d8230933b152c392899d0d194ec60268564a75f228c93353ad82164a929bec66326f906fe0c081bf27514eae0278224a7531c9c0c088b10cf94e9e35881c4a7431c5c301539d80ba02529ccc0eb14f54e5e5158992813b019404e5395a64216e29c8c049008a17fa9c7c76703794e1e2e38768a70b02ac07153838ed24e062e588350c51259e02380948b27164c4b3868aa6f703449bd537f808a038c00e80948c4b1fa431285d0a6fb15bc315537b8b9217f29bcc56d0c194dde0248562a6eb171c38e4a7d836e29f2768c72f01b23b429b9cc810c1528e62a5868d0bba288c51c458d8e4a152c2c6868ca6df034c116536b835e00b29b4c245040214829b3c0b900594d963c58564a6c30fc416848c58b8a18a245fc8c50eaa22fa9afc26f09720ee29aec5c10c194d5e37d860ca6a31dcc137534f835e05f29a6c7850ac9) (ReplayFast.packedGroup 6 0x96422755b98d861a0c1f6844ea48741fc91c8689248556de91f92390baa48eaadac57300dd2f462778bd0ab6716ec2da8785266d56c602e926f808a025a041c6ed24dd020604080010105500e0f99402ab5f06ac04481e6ab5b064c64155ab8a3651caad4c1b50a3a092aad3c1b50a3a4852a5ec719048951163929444836706cc0ba802c97a313ac2788bd09d2709647495479854e51e29e6c255297920864588820837f1b6c0df4a7f84a24f32312c7050c49267636c899c8b1b1b642c6475d8f0229fa281c2590eb913de27b8502aa6b1444a9a5519aa7e5462902c2e52409528e02394a2a9bb0aaca6e53b78e3e4eda84ac6bb2129516e170945aa8270694a0953e38e5e4f8a24fc78b093d54fe194953ea94b1e74a52549f8f52527aa5ac7ed29694a3e2e6928ea6f71cbc9bd53a98db64ea24a7c25b129d27ce18689f292d700f44b552bf84ba4afa519c1810dbe1c7c33e8a33255a4b8a9dcc6d70e3e4ee23eac2510fa95206317862d0aee5202acfc1f5049e089a9cfc67f273d182e31d856d0c151bfe9568737120226a40f986ad0dfd52ce38e8625816618923b2c24f0ec9287e2e08a1ea8cf09440fa946699171cbc64554ab8a86151c39780d90cda17f2a54c6e7291d3c8e39694b295ff3c8c1568afe9f07461c1f8907c9e473e0c14b917c9e2b3c54acf8293054a3c8a7e2d4ab1f89529ea548303294d12f625e871cab4b52e418f53d58a124f52a59c6e92965288e5118a50ab47150c2a280910dda16d2ad0c66f0125567e78a8f43052e44f2acec6e72b371cb434d55998dce1a6aacbc3fd206d565625283ec81ef03dc2e6862a9e5f198c797449f8d2e159a24ec49f0dfa1272a66c0b10fda5332ac9d54f1ce155e6009801d01c539eeabc82f5060639ea9a5c04d0f124d2aac8cb291ab6563e3238d4cab1b20ec41b8768ab17248c6b44def85d637baac4c013002a046aac3c8291acd561639c873b01d255860768bf09be755846f783031be5560e9c685b2a87b02b4a1e558184ba096c266557f8fe61da2a0dc1532835378e03080929bab378c6ea557d8eb20b62ab1c70f0e1a1cec26484cd0866558aabdd4770f6955e675482f91ce155de05682d4aaeb386c1708e16aae7052c1b28116aae310cc293556f886655b63d1828aaad755ac6f582f51bdd55ae17b83011ce1323e6478931192955a64988c5aaacf1e0c3e8556583e64b8aab1c36b0a4d558618283011d51557e5238a5caabb26844b0807aaab701f4aacc9611341555e3e795558eb2206aaa9c881079936fe6e589311b7d55463048b44a9e753cc6bc8d87125a35faaa7c2a51bb5378e15382a51bc555363d4828eaa9716bc04b5549924634c255fcac9158a248c55f475d8eba0a1c0164dd59baa0ab473c55478f460a3aaa2c06100ba0e0aa91c73b2a4655142819511aa222f82aa2d5230e762f2c6898e698a123412720d2b3136e4b1c9614e3f9c8239a414a8e3e9c830a4c1518e40aa871e8caa0c061051d32f665e893d198154fe39d95052a7e14442838bd2aa7f1cec5f085051a6154f66588d87105235a2a9dc7a9051554ce0338288aa0b5414a9955398a2234c26e8cdd11c7e0a5c6ea4dd185260a946e8551b9662248c59454f3aa72546ca79893d1b81546e49d951aaa73248449294f2995332a40758b04aa6f1f64402553589fa143c65055338e7654cc65284fd177154ce39d84ef09e22f0293dc60924f554c649e8925197954be6558923196554b673882931c8954760238096aa3724e46bd4eb58072546a749c7a32a39375e7498dd71cd20a54154952c9baf0a4c15182a51c823ad46eb552d9d2638fc75a8dd4aa570184146550f80c20a2275ac0611cfb1e8c1464c2d985a0a4c1538e4a985b39e414c8e3e981f39f46074bb1823e015403d4ba397462ec42858c2c974714442868ba29cfb1ce439d8bab81da03a45d54e01a7e630ca6fcce011cfa0cec6fc4e7daa1e39d2700ce011d6a0ce473e552997c2248c5ee55278efa225445955238e76548ca92c4fd09ee13c45e455238e76548c68384ef17a1548e39d84eb09ea2f62a90d51b1341547e387870d0e76148c29382c70999547614680230ed1546e96b80be974b1cec5d2873b2a362e9c2848c42aa371cec27784f11761140e287850317a5546639d8ca31776142465955179882310c4918c3aaa2b310449c8c3aa46f0db491b551380ae53c2a88c5011a6137e61948351069a37e491b8e3eaa1f0ca419e83371bfe48dc723550d80c2542e3d4828c990b0d146425509928a24bc49d8dc6aa0f14cc1d755058e7613ec27c84ed17b1540e02b827eaa03250c49b8dc6a9fb1ce439d80a929f953fe02e811aa9fb04f4a7054798ee6216c3c8947904d953ee42d94f98f221edaa7bc69728a553d625b8522986701641a794f094831f645204c2f80c200b2520c8511226200a44bc89714812e966178ba509fa30caa79cd811afe248c6ba54f18f3209f2a77c7390fda1e7442554ed81622122a0bc6d7282d303e39c873b174203ac60754eb95f62bd44918af8a9d330ec61c8637186d539e13e94e58f6e538e52489aea9c3017408954df8f524b12931c03b04d548de39c873b0162464e033811a9d27464c74982a71cd147fe37788f8a3270a8c1558e78884b10948f59193068e47fa8dcd237054e47528d7c4a5087a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e462156f78b664dec2a247c38f8623e2b7ac4a508a15bce3c388c2ade3151c2a18602a03311bc6204f939f2604ac80c56ef8d0a1a0c1f556ed89f213f464e56e7adce24c449e8d0295c32b842e287c72d661e249f15629acfa1c2cb1456eb8f7e1da2b74c48713f535f66c2892d1af935fe6bf8d87127236026bfc92d124635fab73ccdb12463362b72c923171d4f0e9e1860cadc73614b70c9231b055b7e1178256adbb2d5c49c8b5cabd357a4a0b56bf8c824ab45128b7b12364eca538c46314e159a694483690cb9573eb5682368d3b1b9c34e53578f9216da3e3c907106a1f1a5bdca25255a03ac11b82350d624d5a3e3c7390b8a197cb3488c488cf119c5bd845d1705145e28b96bf05a5199633295ce8f831f1c3e04d058a0a3412674c39502711f063e087688c7f33a431f8ceeadb7205430085c72c1a0c92b6cc08723595b5e59096d58c82352ab69c11f1fc55b4630185ff0b8a19dab67c6510c762c92b66c78b0c05198608186612d971714316564d83f65932b64c97f14251a2e38f868aad8f171432f8600ad8b0a141c0541d8b8a5072a61c67f0e72171432f94c52985112e39c844aac8f0394b23541f8b8a507ab61c0ef168d5b062ba87aead7f0a141c356bd941e297a9d9c64127655aee07593b30d621842b5cd3290455503e0f9940ead6f01dc2c8465d8b8a19749f556b58d062302a4ac993255a28ac52594950c195ace39c94c518f157a6af48a4aac8724a44a189351b0d530ea61964298f31da494e8c78ad631bcc39e56af8e5e154c220820f0bf95ab64c992ad1456292ca4b540f81d2503a935c18124d55aae2b7968e87bf0f7c0be4f799ef20a5c8ba56a98e320892638c6c5035631c2b53c5750da5575632495d4a7931af49e44ac1a9562b0223dc789266d11ce2398b6f08e22dea239c47308f63072b52cc3b1252310ab51c2ed21695a8601a877904e15a7e1b8813d06392e662a58b98ad3b1c649e9449f809e127a64fc4f5193d5a6e50189ae88f31a6c9b28aea88ef11b423b847916d559d61dd9674ad330eec0b24d0789fa341ab4bc2f528f15a5614e9512ad2746b46ef569184ba096c262568f820620f4532568d885a0e1ab45c81507820c9ab44c56d0c6a163ab43c067051d4a4e0d2850b25255a163c487870d315a0e2828cb2ad0319bc2dd53298e5e1c649949294acff1c64114567d8cd6154c2fe567b82d605bc07a967980ba00b2b3bc66d02dd59d6163831cace700d413853d3a7a617f2b38c5ef27b932d665a80eb161959be04280cd02d5572606192d91009327e27c8c9e93f319b40b543a393f257241d18af68e870f6c3a18272a7ab07cc9ea566d80ce0442993c635264d59ae2a98f22acc31394b3053e989a635020fcd3cd0dd2064c79181f903ee157c0168de127d159a6360871caccf154c2db56298aa611049bd9628accb4d442ff562988fe58a48d656638e5e59860708228acbf139cb2ec81501c21802b2dc61b0da559660748ffeacaf19bc44853b58ad64ed2b2ac2c706414d7631b935c9cd3143c734563f8b8258fab29c4e5044d59464699322a72f03ac2e09396ac9f0e9c62c564d89ca08aab25c7890ac159263768255032611fcad78f230a864a549e65647907a18b29cbc237272e58fab22c7f10ba1590e94e871cac8349142ed8fe0ac7f18e4306563da3920c2c8cd53bf917e43d22a2c545277d119e2398467198558ee521898e91ff23fc4808d308f971e043e5563989fa13d468e563792c201f2b16c7072c5958d62bc87aeac6719949515631a7fa153ab17d62f1a5213f46a1562f89de14246bd562d8e3608aab15c75310260b7419053f98ea24fe2b14ca7d2c15589e205922ca0db41b490083fb20ed5896b0987110c61588e15f828eac43151c2e689b4ac3f02a4b0d561d835a1142b0dc05d02215866228844911a20fb2a37c09128dd3b7e1b88edeac2f1d4c3aa8908ac2b05dc1f6561385120a2c03582beac23168c54b8564ac1f082438e560d816e0b72b05c573273d582612d831ca69b16849a6560791362422b02c7530ec222f2b01c05d01255806879904503763c32affc30b2bd957f63c595fb809a4cdaafcc90111fe350aafbc319103957d635c871cabe71e1c3c486a0abe31d543b08816a8071cdca0155ef82064a8aaf6c0ad01c557ae16684caabd34ab4a0955e78e5a1c72af2c83d020618b2af1c7390ade4e7aa43d48719052b66321864b15b157863828719044d577e2829564abbb190c3258b12abb715c43d755d9901a1da2aebc6bd0c0950460cd9410a5ab29fc96a55d58c6e35920d9c1f5242a092405481b2aba70a143d755d18f12514aae7c56f01ed57360308096966f190c59b55ad8dd256b2a92c5732b65341e27a84ef1a0d2f46a928bd117b102762e6809d0221572e0098015022157264fc83a10a5d485e2e080eb04624e5c30643a387520e8c29751ad831e06540164a0b844e282c11448afa8b64642455c8af115a22ac66848af99b222bc6b8519983f2033c1144497892e46b490b8499247d125e24b91a9092a466224bc49b092e4842ae3c5450d021b4a4f3c0250d0a279a066c0cd01aa00b2aaac7450f025552ae2cf230dd24d94ad6532b8d7e4caaae1c7530eb21f42ae0c1a702f94f6e35e93daab7f06ac0375451877e199ca2855bd83f2173405c55bb84ba) (q (ReplayFast.packedGroup 6 0x35fc32f86ad035a233c24289fb1a6a1b7409a8509124608d4b238cb0826b04d465946ad9a26248c68841358d5a35542e2865f107a2314316856b01ca04d46214c5589c628fe69889231a5d1ab6944865d06f60df4228455dac864c82119c55d143208cc32086510caa1ab4498893d0c8236c24aac4570a791ab62718d251a9635943e492cb1a12333c4e78d68846728643568233282e25544988da52cd636c451f8d8c92ab3584b358d69147e352a119c4e314321ab4412855d1496293c9568a1d12aa07cc9a482330d521ac468389311a2a25149658dad0f621f2462a96b71b19341e95693491ad6342449692cb1aca1ec43e48c392d6e352a4aac4e30d5a34944988d3a904b209428484ef1ad5209669284fd1a7504d609a807712aa360237bcd31104a34aa356c0eb1432157408e84e30d5a505c37b8d0716f61f1c69a966b1a7f34fc498893d1b7534fe6b889231ae534d66cb8923127a3552683c50909de14046b98d071a251bde356941701d628642ae811d09c61bdc6a28b7b0f8e4b2c69a87c92cd635fc4988d3e9a8b341c69f84fd1a4d1bdea0b80eb09c61bdc5bd87c71a6a59ac69f8d27124a34f269acd351246365a5bdc237046a1aa4b5846ad81d628642ae811d09c6292c5278a55255a2dec50e897b09d24aec411936103e64d249ea84ef0462344c6c381990d521ab435888cf090a341c3919403089a16fc6218d7f0e5e351409a8d54a6c3292c5bd84e90aba2864377811d09c61bdc0d688cf090a113468392f7a59623d43c186f4a577289495696ba9a8b1bbc33487c911ee227448b81eb00e204e41c5888b1022230a696c3a72831341e24288cf09d206b422686ef1e4656b4b3581930abe22e41f681eb003e025a37bcd071cd234c22c8c9932d5a28ac3528610826b01dc09c81350b1e0e7405d85490dee321a2aeca1909c6590c69685910c8215722c8d6431ace24c46d7455dac864bdc95d8a4b282e1f1c2c889310ab934b66a289311a594c86b71893d26c14aee07581f327aa4aec11a52f7a55a4f545bd92bb89de3612546c8bb0dce2a325e8cd0717a1189638c86248ebb1bac3ae52b98dae50fa345c6d70d154a6e46893caa0331b64a224dcd827a56c26dcc6ed2b5d3656a829518992b1fc4b064bb3887a0dac25b8bb327820b72570d2a725352b4e31a937295834dbc97b4a7b835e520a2c9c6d90b25181630288f8947f1c8c39847c78dba194407587c694330474b6f482181360012405c5c70fe51bd644e88c28de71aec990460b8b6e16cc03194a28b2336e4b358d948abb35bcb358d5089c7138c30584e3127a35fa271c55d04aa590c27186f515a62b545b08d871b9a1bcc6d880eb0c82202c69088cf090a4b2c4fd87b118d6365c1d380770dba15b495d8590901719040758d87034a13d411b86f11496505c6dd966b1b2e1b743e3c56d29291bd6271855d04aa1bd43e38a3f12622b143798d688f8f138cb2193608deb138c2ae82552c864d844988b2f01d6190437a8d11119e121496589fb0f6231046cb80770dba15b42c88a19144a1bc448d86108deb19040758931034a232428782372d7e292ca0b8d712cd6365c36e86f48def205430144e38aba0954b218723127a248c6c28ac916622b1c3798d6b0c82138c35481a50e7a344c52788cf090a4b2c50e89fb0f62310c6aa807725711bce0fd872f0b8a197c3e396b30f8a204430088871122038441e83c289c71bbc075864114f63554334966b0f9235cca0b8a4b14aa4ab4512897b27664e64411856b111e16ec1c584e28de319045bd469d902a19a4300469b83f61394a5f455d8aba20845cf8931171d1576410855d0c1735fc49889451b95157641096e72c864d8437b88cf0aba365c3e486eb2b0227ec4788455114e49acb57455d845e095c4108a3f15c2590c9b094ab0dbe066cb73872f0c16361c6d8846b0c7615b434d8cc10aba36ec0c094288d371b7c0cd84f901de530a2aec6e729560364397869b0422157234dd67518d6097c64a460b926235a434d8d7103024064305469b926218ec3798cb10dce4064305817f0abb1a6c34e855d11721bc2379c6df0336144456046f18cda0efcac6888d111e202cb75460b8c761b7c0cd81c11306261c5128a4f26821bcc3788aaf1236182a37bd64310424d8411782572dce573c37b8d972c52229c93595812d5f35c44988dbaab0356041088440ac531f2424388f28def28fc57086f72c512b86a55866d03f61cbc5705629ab9e1b7c0cd81c500f249c6620893118d528fe5618a3b92622b4a37bc987149e260c95686f71b0e34846d892710c761bcc9a046f7a55a1b7c0cd8737126235a4688856d119228ec37b8a3e9b2f354c4988d96ab9f11ac22d8d10a6c3360c4988dcc9eab4d847aa558183f619a4220847f2d5e063c38b95812c512b0641480ef2b9d2086491893d1722066c5608923127a5b9c6b996fb10412b065608923127a2e42b14c6e70cd21f242a996f694f7190407586dd0e6215b45259495144a29eaa61d495046d2b064918723127a24e4b7381fb0e5e590cb6c96df01b22b046c096e3158e530c33688cf1ad65becb7c96291aa95bee2378c42adb3248c391893d12725b9c0fd872f2c865b7c06c8ac11b025b8c5638d130cda530c22d8d6b2df235543e4967d0882154c2db85c92db15be60cd863b0966) (ReplayFast.packedGroup 6 0x10e4219842d095a431486683fb02e61dfc47090d70f061f442be944b219e2a3c86985d50a9a28344c583d9112622f2547c7830f9a432c43990d5150f246c4b6d13f1a0123863bf817307f600fc34488952b02275c4ec898b27fa23ec4cc85f50a9e22dc139857d0ffe1f443c090d2891b40d401f87a31c363864147848d003e01ac0dc8db9095a1f4486687550ed61e0c3c083eb21ae434c8628411150d160635e86d111ce160421d95c903ce1232463c9a10d1258c22c0c8e70da21af42c081e70921202620892c28f3f056c1e647458e8a42a443d87d30f9a15f43b587850f06428c85684110d12153c9fe89a125865ac416f830521323e7c05694b48b031e7c473909b0e8a42a48188cbf214601044048db72cba42842c0836910f60d747fa87d30f9a42642d787830fb6429485685d505da17d49978c848b03426c473879f197e428c02088090e8a42a43bb90ab0b021f4c3e683cd0b5e1e0c16f90a5215a17542fa8a112b9d16063cf88e721361d1485490ab0fb259748508329197e428c02088090eee01c446384550f62213444283bd214a175448d896d2b9e14bc5338a6b056e291c96789b1106215342fa8a8f0c7a16044708b0092db42ac18282ed1f3e426402295ff06b650747fa84890c1210c484e83fb19d52026473879f197e428c3a290a90f6204740a3815302c23fd47cf90a50142175c4b6884d10f60c14404496d8eee1f4c2be854d142e0c144b680c29b6f239c3cf8cbf21461d1485490310d7a52ac855887b0fa61f342d78783214a1a7c8568869121e1a246db54ab91ce1e7c65f90a30e8a42a43bb804129551d16440874494830c0c5209567a59209caa55c3cb07862134440888505be42a485287d90baa201453592cf0a9a17d42be9567215932fe2d494aa997332fcb5b8cb9126e32aab5bc93d126a32ba65fccbf1976250c6584c15982a304449a8c169c0338041385369a6d2149ab58c2ed25852a1e4878a86ad5f0c5caa9558fab1e2ca2b56cd4d0c7a358ab3ac01d002a025ab2ec43711ce1222909d0c90526427a83ad2132cba10341fa9074acbb484c83783fd2111484e208840b07f6484ab23c1231f4558a600e80150125585e42a9536ac1b4764149915ca6e71a240209372ab9f214ca9b5081807e010c84055c98876550aad8d60300ba4cec08955af83c616c404d418782e6061aac0c89507b155663be8411007e09c2a8cc7a311d610ec2565273806e49cc03e5505814a4acc07889711375530e3b98270a9770a5413854ab8f0a1f42a4ac6ed0a8a00b404485b4a9071c843259340a88b1bb4ad9543f80ba51eaa14c149281f07f4122540384a24a929f6c1b5021e4f560fa824ca7974e3c80c53c783024e3c9d453c183d24fb40f253b385da4f1a9ccc8810fa52a1e0b98689112a061c54388b6a6e7061cb648550a6c305cc0c152e78ae216e200dc0290036038a6e4c0270032038a6bec78b276132b63c188e311792c2e2e58630960b2c141d383ab19592c1658583a91609316e00f8025022924be62d8d7d125e25146e24d7d9b7a24c46e441198232250649589411286370262dcd7d1aed24e649c8c3b18b6250462c52bb98f60f9c0bc81e698cf0fdc8e34939927224fc49a8c6298c300bc14787a30b7124e6630893918cd4a260c981e4a4e75564254522dac260a2c3d18dd4a41702c416e5185a8921ba4460513fa27e33ea8b9c0b105a944fe49489351a0544c644e83e8a1e303644fc507d8e5e171432f965c83f309540fc41b3841e06ca83bc76d0f2e162c43287b6a0231dc448e854d141e269a806c1dd012528fe3bf899b141e28fc1384f3385c242d276fc3271dbe0c72718c13d0152024c016961b03fa5702717c7ef05b536966d292130802482a6d2c3f507e248b26cbce2f1c621c721aac27706a935fe314862d0aee04426b0c6ef11e925ae4619599117920263bb8d610eee176c01e88090fb220149398a6c90131ddc2ed803d1afe25a44b68d97259e4c7c4b5854d101222c42be8ccf2309365e4b492c704e5363615394ce9aff45cc808803d0bb635ce05080c29ac345f480691710fb2028401e85db2b91355602c833504f9351603080989a7707d41244d2b9a5634ec17a82f71fc934ee6958fd7060252ea695c303060a0be47e74d159a2a0a9c15190f09a2b434415590c699c71a242088ce29a130afca02446188c22e1a16bc7ef05ad32061de958d1111263644d961711851bf633f868311851bee325898d28251ace3678244846b08dc11a86b10d661bec37e861319021cd2683ca4b16f5333e475878327f21f42663c40b081a0fd4825913f288244c262ac01700260fac3ad828e947f06042a74a1983f61302462c5890a990af605282bc8fe312dc42446ad80ca01a436981db262a1b9c245455f98f60fa400f875b0521157683b840d20f908ce3f882d8826b2864b218233026a4c843778739023a35fc2ae81ad119e12144fd8d350ca2505c69f867f1e46064c369855f1e6607aa2aec233143235fc32f84e3147e590c09a93210dde08bc29186ad269214044c787bd0aba34d4b3587c91a7e3cbc2ad854903ba4b9c345455d8d5a194439894170e4634fcad688b919b20fa466341359432157452592ad18aa29544bd8a4f143a08cc39793491afe1ab409a88cf090a19444fd8d34826b503c9a481f30b8a))) (q (ReplayFast.packedGroup 6 0x286c98f83db11ae23ac824889507fa19aa1edce031c0a1dd42569041207e1754ae742bb994e3fc47018e050f46249caa1828b2a8e22f4772832906ae0d8c02988ef2066411c3ba82ed2082049c3049504830f160424684990f46061c1ed849b0f061f4415d95471b72123a15dc3db0f461e0c3e687d110f6329c54f8885082a10cc2d282bb06520fec24b90b7150e430215dc28d00a601843a18033116e137c15d8ff7216e0d4486042bb87f605ccb58899913160f541ec82bb0e9a252226fc4971fee42dc26f90c08e873bf476b849787f6125a2d2c3db0f461e0c3e6887b0866329c3e88a9f110a0d5c14680610b4a3c1c7878f0912823b522d2c7a3051a01b400e8433087210543c187cd0fa22a7c2be88b70e86169447d824b1bea250471b48fb88721e8c3c187d12c165ad4a8c48b7a20e400c88d83fb06a2246c64e47438e86441488a894120011d0e01987770baa1d0c2a646578c12195a3a1d3fd134228344c5817307f64b0c1ea82df09260b5224dc18707b6329c3d1817307f61d0c71c90091c76249c256803f0ef2445c29f8775223a175424d8f1100aa16142a68a0d27fa262c4a489a1013e029496190c305be0d5c16a828b0926105497c449b8f46550c0308433051a0ca41ab849a8eeb2214a2587d28e870fec0c383db0f4605cc44a8775128e0a2c14684150872004c00e958113ae27644c593fd263e23ec4cc8743007e2c0496182df060a0b643a987d72b861f342be884d2736243c45b88010d0e174c99b8e2b1c5a3eac87c822103dd1d0e44a83fb02e65ac470b8e15007e12b43a190b8928f0f6c653832906be0d5c24b8e151c2e1e8c49384ad217200fc48786890eea22540b99344924f1afc21c88bc8e87243c3ba86892689125eb5887db05da26649758a6f058202947ff43db8f46235c47588ef07f60af4194835f06ae126c24b8415005e551c03583da89370fec88690c32d624ffc537449782e622543a1958087b70fec0b9824b092e22543a183db0936243c49347438eea276447d866b921e22ca24bce391c761b4a15ec8ef11d61e8c145828d2ade10e4036824b092e1b4c15e8e3a892f38e415ec90f1a06336427d8c9a849738a471386d2830f1e8c1e781870cd6277415e828b051a55bc21c806d049638a471391090da623bc4ac424baade061c0b98947092e1d0c12549478f46329c4ac87cd0fa2401443d8885153e448c88c894186a2137e304894e892f2504440830d0789092e653956f0f460a2c21c824b079e13145e18c9709f2332215ec3cf030e19ac4ee8ca70f4605cc194835f06ae0d8c262849712b2235c47588ef0e86332c3a183db25e626e426f82bd1236440215ec3db25e626e415e90c31222249a15ec2e924d20af480344dfa16e43dc88582e909bd1d0e547874321ed0f6e1ed83d5112a105471c8e3b11791d0e24a849b2169125e0b983cf21fe442424b90bf224600fc1749269136e4b1c4e98742830f329c3d181730ed61e143c18781222644948028411112a061c194835f06ae0d8c88490bf22461f74052849b058a4d0c1ed418788221a24020817305160a3420a80612b023c344eb898b27fa255c4cc854f030e01e4aac466b994e1e8c0b9866b200a0fec4a087cd0fa221ec4428a9f2246446430489472ade44241a8894f923632da4a3c35f2212246c6d78d6b128636aa4a0cca7200a38d471987a311d623bc89288bd082a10e42199581001e4424979832906ae0d8c4dc90bf22461f74052849b058919ae44083170cd62072493d0c31c2e3854a9388bd150210544c595808c7f18fc67647639aca369c4988dac8cd75abc3d188810f9e19ac18b8ca704b220643b180d902ce01840468ed0893316042468499213e249c854878111025abc18b881d128220643ac87ce92830c5c33590a510321f9c3f090992156217406c8f9f05d6324c643893d191924be4408118924f12342c08499213e0fec1e78927125e42b43c18489092210540dc81ad08a62504b5892c321320c14253894f1f3d25061fd803f02e626644cf898b12fe0f640c388930d0e2302497c48d007e249c3a290ab0fb21de41fd894113464c7c428890f10060c141768f9f125e42624a0c03f124e1d143bc83fb2d624b0c84c83051f3e24be44a90ab0fb205cc428890f125e124c1ed89d9263e23ec40088b70ba61a1c34490a30f0a57ea497d0ab129e2a1c85049278ef20fec0b988d711d642b444a890f11662a049988a1b1316267c550958107b65ac4961849321320b7c182949d1f3e42ac4a788512142246c275894689330fec0b989f311ae23ac856877d112a24444598a812662262c4cf83db160212648544119925e250408c893f124e35ea580c303258527ce1fd803f0e8a122420a90ab1c22384c52090a9273222042be849925f2275c4c593fd133227cc3bf90a3254206b424849f384e60b7c18095551f3e174c2fb854d214512662498495093242844f9909894831de452047458f3a1d12547c495093242da161c7db0585238640a85fe891b426c3d18e1b1c3240d42c0803f091a235c47588ef21ae1df420888bd082a10e421690c502e62254ac089d9131623ec4cc88b5116609cc3438689121e244416f90cd21a64324273878525424d2c2b081fb0e5e089245ec02f051e01ac369448da06a00fc84d87a31c3638642c0848d082a) (q (ReplayFast.packedGroup 6 0xbe417090be9c6f228c1f64e35a15e0bb48694e318faa4bd2557c4ef03e62aba716d5c50ac538ae1b0966c9c3f55a46344e1b8dd64e52709c72d0449259e4b38095008a0892708d36b0da536de46786ef25964e8c47a4daf83261ba40f54da78ada18f43084a27944e28a43de89e3085219f2696d4a11a5927164e28a2c99f337341124cdb83ea1cbca3a822501c2139a669ccdb2dce33e44928cd28d171ef43454d0399ee33e449b8cd299b733ec681893d19b535be02e80451c613596a3b87ba9a3f0e9c09c4d198c7a4de239ac8290e693436a2487ce9a0306a41298a0528523782270c53d09c22a22557c46b03022aba67fccff1a3d1fae3f585d099ff343449e8d1899fb1e144784ced8ea21e7446188f0946b1bac97640cb8dde032c0698ceb010a37844da81a7146933ae99581ec99b3036439781f514fe08920fcc1f92c925712665c6eb0b7533268a7829323950e9639783a4997f1cbcb3f86028e131c24a45492d8da6167c0f6492184ba096422448c5925a248462e400d8ee22312004c00d001210641ec874904fd32de8d391610682409a650c2ad1ef1327e12792a4993709f4a7187b4992f42bc17490c89927190ca0b4c8d919e121437792f6990b5bbc93388a30e390d561ca835498e3517c18e8c8697934f3c1b8946c9787019c1b68288976f06ac9d64b4d8042009c08a4b4b8d060fb2595c0612a392c9e0d48244874b07ecb3043a381ae0c821cfc3a3190e0e7c61e83a515d90e7e1ce839f16552c060fd9652954302cc08a4a819f46047c77f44eb950213ac5e484ed176d13ae27584f317712a3e96880c6950f06ac5484a8189de327a537c28f03a20afa521d0af05d63e8a520ca0d0da522ae4558d831ade22c466b4a0d8b3a018c2bd49f38efa59ca4ecc25904b60e0a4ebcca31776140465049d3834e31c24ddc7e90c2e17424dcc8a713f925be29990f6929f5174a2d918a92970a548af455d8aba1044b13494788120ff490049418112023c01682052bd524be32385938a96164a47dc83527d522de11f9572916b07840e786d290d3075c4344895806a540c9f9826e90d3011c0a39602801f584c21c800e90870cdc41741b3809606ca408c1ad08991f363ff8fe48e9b1d345934775919e06b43778d6108a2113494f89170506005c04b81ea8e9b2d2c49e8b4c8d57263c4c98a4314561aac3094745a6ea1da23a1c06d05191a7e28e93ec8cd700444dd46578cbe4a149c094c510221da231fca9708f116963c088f28b03218c13044dfabe61a8457585f70dca4ec2256c36d091b1e8c96243db8d021a0c38887132afd0af68208689221d0aee3c28566830f17542c2854c82c31604246818705760f6c0b084df057a12b43d188eb11de10448748e3b085a22f2256c2bd09be1e8c2088491091206b42168e1f21d21e0c31f87d0857b0af424482bd09be329c3d1842d0872387c7fd8775095a00fc3bc90e121be17542d2828d003a01847808585024e15349fe92cf134228bc96196b1092e0b7c858942b21cd16961ab83630cad0af626f8ca70f4623ac47782bd06be0d5c1b185a5117a10b47fd8657a162439c1768e408b4b38ec71b8e29121e19aa0b0c3db0576427432b88eb215a243c2088161090e1694215887b214242ac335c91b1a05169647590ad11de38447098487085e1694a2487cf0f0a428c34f868919e5058632b88eb215a243c20888ef11ae121433587430e8a124c0b083cd07960b7c1638329101242644cc92eb261d0586208877902b605847cf81e7060a05e440483eb133e224c4a5474598f64aec00f80170b5e058404b4743a15a243c852886919f919ae856890f082221ec855866b213e340c48d90a1094a14841b2852318f606a4a074657807e384470987452156195c2488489035a10ac850891b12da10448568783113a46143e8466b807e102c5204657892212240d6863f8dda4254369449b8ef200fc463880887b70aec1ed909d215224bc44087811c22384c477849b0f9e1d6c99e9448893723ac856841111de235c44085a50afa42b43be8411007e3844709849b214a512c2d0817921460fac449863e893715f4856877d082222043c0803f093605e41f588930c7e428c2d48efb25de0b7c186831904e642647cf89a1025a028c75a463f8d124e6c99988b4893742b47088e1325da4a8424d45a591d642b44778e111c2610bc976944b2542429424dd0a30d3e1a2431f43db87b6137c24d87a31c6a387c3c08881085a1f3caa38db9090d137e70e842d2ddd126e47788eb0f46249c36988bd00da10b4219828d21ca43a486e83630f02220420890e70f9e246c2cd8cff10ba43821edcca70f4625648728e331c6a401401f842d124e550c14595470eea12b4786832906ae0d8c00f80532232444c85f912328021614093877f014a182489280f112de4e6a15dce051c0640dc818842d0f4622f415d88ef12b241120c3c581091a061c7028e0320621e8c65389271fe20f6c822878112b2220447787cf0da64bb42cd806d20820a341b190470933182442e876287b7329c7f88e031c0a1e8c493877907b60a34030806d1dca1b4c01a88ef0eea12b4820903f0b0a049c2ea854d259e28bc24b904710f61f343a98842892f214c32b43db857610cc81e87791c0638143d1892706520d5c1b19033208e0bb453789b7137a) (ReplayFast.packedGroup 6 0xbb43fa8b1516320c147d0818504360af410682211c2e104424790b1184a0b7c3ff84e709621c742f48c1e891f1fd458a82f905da0c147d0818504360af4aac899f266226644c5841102e6560420a848f121e549a247c7f5162a0be417683051f42061410d82bd030606ec85981b911ae123a0c2c21b136d060e17683051f421fd458a869305da0c147d0804d006a0be48578e170ef21fd458c8b1505be060c1fd8411118e42c48618b11044208340c280ab0e3a01542f48ff70282038a0c2cb11267e0974026854300e2088410680ab0e3a17a46be95fd01c615f4343814100fe25744be818502e2500497a8545085a01ba588c4b109cd060e0268035030609c24dbc2ad05520a5c85e81612165060e4cf89a112fe25840c1857d03161a1c15d8563190a17bc79948c78a9e06ec20382a902fe01c40f28b6a830701fc00581828a9f0bb485942c591ae4e343c5854f0a862c5415e8b11190a57f402686871172139c249854f1622038c04f8773162a08846e4803f1632231c1e683c3109a0ca4ac682c51c2e43049c2879109621ecc8588a5f07f605cca4242c58ee60bb489187dd0f220b144db87b296233e841768fb08503430c176912484cf0a0458888d904cd2c6670a82ed1c65137e88982ed21710af6a4d903284cf099c6728b1905022c4464b854f118e0af458a821b19ee0e2c390864b09be04ec4bc8a510e62505c66e8ddf19e1137e1568c22857b099c6728b1905be0a045888c97118e207444182bd16fa42ec17490fa857b088410d84df19ee4d2c678864b0579325e2a788c705be3e841768fb111b22c64672881d11063eb45bec64b19ed22ce3be8589055a27cc4cf89a32662292445987490f712c462a788c705be2c447d08faf05da325c7d84b1196222c54642822116f9321685e82ed223d2df616f8b1504360a0413388c7190a1a845be82ed206642e467186890ff617546778885217532163c28c8496fb41143be838b0d42444c76b86891e1a2df40b0829718412df6b0081e516f9321602685651bbe4cda58acb1506065a8a58ad0bf05d243fa588c2df0502099c4638b11162a0ba478790bc962b3c3c87e4b118442086c26f934b192e410c888868912db33c4668893719e50a06133854f118e0b7c71d8fb31c72430c17682e9224a440c110820d261625b48908881050125b65888299215a0f0c1b1835f12da449c48d910c9623086c11084df2696445c6428b150efe412401f8271134629243db8791224e21dc1e642678a9e231c16f826904be099c46d82ed05d22c447d991252206088410d84df20924d2c20383fb222e43d487496af22422c546428ee5274a42b2772c7970f6e297498e92af201202a407180451e22015c51f4c858afa160c88e88830cf128fe52f8a63147e258403f4b1185d20bb412f826905be10442048c8520764114b578b112085321677290ff1f4e345c71290eb0412012c10e80e3015e02a46428ffd085a10ac84f90f7103a0cfc02c884d110243f446c8f9f8f2e326a772c21b1f625abc7d78b1191b22c4258ac84d10392c4670f8c3e91b73e84861840d082242d4349c21b2065153e46382df0a9e3b9417583051dfa42fc7cf90c311b65abc85e88d916221a4c248841103ae40ca588c8c71dca0bac18290bf11b65abc2a78efd05be3e7c8618b1108220ff481990b103ae05dc04d86eb1f552c461758305217e231c16f8ee5079a220c85d96af217a0f0c5888b15183e048c14c8ff706c24262588c0bd162e2c4458dc9311635236e17582df118e3b9418290bf1f3e430c85988db08121a4c78788f29f3f385470b8f9ea00321341304ff18092501a7cfc787103e1f8e3b0878709ce230c39681fb2615153e1758ee50062231c16f8305217e153c81987e321863e7cb5790bc9f3f104415688d92986268c524881d109a220c3dd8f338b1642ea3f1d0331c2a385c3c3881d103e2134440887711061d843f190bd218242ec3b982ad0f22162c3db8a5f1336530c20383fb216642c49f284af000d153e18290bf00e2231c16f854f271a42e440e8881110642f42db90bb0b12175c0968b328a9f0b7c4638305217e3c3c86190bd11b2153c85988f308121a4e58c80bd19c9153e16f88c7060a42fc86190bd11b20ab47cf854f21721e24349804f0aca15f47998a5f133627cc1fe90b102ee3eacad684909f5723c446788cb07d5153e7cf90c30a9252a42a74f9fa1860b7c4638ee5060a42fc01895d12172153c46b96af217a0ab42c48f3314be283c00685d72176220c40e454f860a42fc46382df0a9e325c85e454f918e1df416f8031055a23642c48f3314be266c50789f3001a153c45880bd16b93cce3dd884d07993c3e440881c9dcb0bac18090b49c831d844614c9791025552463c8c7192e386617b82e11f41325e52188c79c6a0b7caba8e411c32325c110820d118e4d4a64bcc9705c63cca70cc2e11c31231e10d8ee50f12231c17090cc9dcb0b8481a48c78f0e1e043b582df00820b8486b90d108223b5c77f82ad13e616244634ed78d121044020804501c659d4b14857d03724e6cb64818a9d6b12c44844e41aaea0b7c71a8e15215e0bd485a821b04420834819803f2616207c3b587810f0e1e2485e90c321720a9c208868904e2267c4d0897f27fa062c9cd81b90afa16249bf8efc936f4e244db4e359c6a)))) (q (q (ReplayFast.packedGroup 6 0x20ca6e2cfcd264237127e6d5011b0e24d46bd4fb3902657627d7c361258926f650189bc9f431cbc11449f38db227cc80c4ec582423b127bdcfcd05c23f02306c56d0a961704b4492bd0c192a667da82951f9916ee54c82d90ec20faa2abc5bb0b6e155c2a24f3395262a5c0494f1180ea38e2787c29523a13c3638e85e527093bf63738c829dcb526486e4c9f8352327a76bc1a9048e091471dc0ff0a412b4e464850d15a538e62358b1094a711ac0c08a529c6708fc08b4d09a66a34223bad2cb0f92233c6b081ad089a1dd448b82550e9519ae48b844e858319ac1604e17a2b20ff48a04d0787f645023e3ca87012d1bc607587c70de2341a6efc8cd0f7e23e267cccf9239e0a4c8a94cf9852a0a8c89d4cf7912250344474cef8e721b4a671c7c91c3529c60cf8a7099bb3ce41498f18992f277c93a4c91a1b20fd48754c8f8eb6234c1f6844c990b4b2425446fb8e421bea006c0370019269645881812752116c4d2461180ea15b4076863d02724ad43084c25a2aa0a9c8994c1f8e5e17ea500c0791401306e89a90170682462a608c6ef090d282e342867f0e2a282a5bec4332a752c660238196962b013c2b14b1183024f2a4a9c953190d2ae60eb938d0b712abe0d4824f254a07d467c81e694db1f242ad452ba52614aca094a6383b6072c3694a138cc64faa508c64b183524be392892e93e71d9c0e149b78dbe01cc1ca864101da04e44ba8979144a2944a4b497d8db62aba213c3d1084d25ce95a813892a7323c49e892519211cf6390873c91b706949cb48c78f0221cc40c48b3894a0fa240dc7e110ee206a456c5a10f9d1fee60b8c0d127a30423cfc5ef269917a63c293b08a9f29243dd44df86c6542a019c1bb006601fa258c6d30876588a1c4c7970711105e3c887b714ba4c741a1891c857b0af407843898f6e538c95742bd940625ca140c04d27c24e12133d3c92c3906169ed91fe82e30a840b84183808a054c0548dcd06d20a0432e80e282e31e5c2c480370eee404448e87fb29c90106020939a815f1fd416f8b1905f21de417683051c2e42bc7d081831dfa01140a98171079a0f0c4268329058a02bc04b809b1b9a014c031806103ae078c3699099057a00fc0b08c8505321e5c13e8c9b134e235c4cd827107f6122421890b082c321ec13340af808a42bc0a982c505be2c541e18329079a213470b8b190afa02bc071820d043659a40c2828121323fdc0c490bd2b5e0582162c05f03a2024a140c3652b610616022825900c2506c0e881e32c4610b421d95c12b8e00b2057c57d215e054c16f83c306520f344268e171632007405780a92c524df47fb81d103ae078c0b08c8503124264b1182bf08761b4c506818482c321ec2cf81610da609d4133d65d07110616194884d0f62061484c818985321e5c02c94e6830b0d8c44341718a9e0be417690af060a3e840c18efd02a601143bc87f516322c5416f8185057a00fc203826721760a040b884df0baa06244d093fd0aa21534343857d0b0622fc85e88e92782026a0c4c153008a09c4a5d82ab213242f4aa18061283606b404b85b103d105c6203803f02e209c4a5d82ab213242f4aa1941b1ef64d420b8c99f12fe1e2c203803f02a6011470b8221041a0b1407185e90e3a226c4618687031205c40b990b109624a7a140c2ed0fea1de417c90af060a3e840c18efd0a9e061413390bb057a101c01f81530502105c3498c85055623744328271134629243da878f0f2e1e4484c90c100c20d8c146441785da0c147d087f5162a0a041108185057a101c26f86a10d12105a349d3510b5256b404d4417921e33ca133c2bd02a6099c1408407007e011458c8b1505be105c0718ed7003a137c247c5a31c5a025220bc20d0442385c2e985ef0bca137c38e86890bea284c4a9897f2162062425888a302e20fb2133c2bd02a6011470b8b19162a0b7c110820d058a038c2f785e50e3a226c4b5878304ce3212162c2211c2e0344055889b04ce42f4a5b878312d5099e203803f055609c44cc898b1622139c858849309564be420b90b6830b0bb41828fa10fea086c58a418385da0c147d087f5162a060c463869283070be417690af0fea060c26f8035060a3e843bc82df030a099c1e6848f02b6161485d426784ce430c4ae88eb0589123e01a8779079a0f1408e814102b61e7c7fb90bb052e061c2ea9099259e0d8c51784972181099e426887b110a430485d890f0fb2061c2ea8a11100106163fa818309be00d417683051f420be48578779190a0ab42c481850502123c3cf88ad0ba61ffc46d826711ae22ca456c589055a00d43bc854d27fa29b44d08a6313e61edc3dd8747115a20023cfc11d0282056c7fb90bb00aa53240c3448f85f20bb485783051f420b7c42688650f3e42ea0c2c7f5190a06140c18491058b3c8c45f41858fea060c26f8589055a00d417683051f42385c58c8b1511ae23b447288630f76297c4cd96a104360af451f83fb00ae42c484c933f085a4b4a0c1c2ed060a3e8417c90af1c2e1fd458c8b1505be150c0c2818303720884106821b057a06ec859848f21861e2c4ae8c8510c6124416285e90bde036438e90bb079a0f0c44d8b110b16221c46190b12b1a154c1fd8ab8858b235c642803505be35f42be87bb058a298c08e814112c201f402a8ff692bb23ac248448f85f2) (q (ReplayFast.packedGroup 6 0x399a13fc29504ea115433f86c30d8a114472c841b092a09fc4d3899b1aee1dfc3bc87731cba398c730934b1bca498c16f82f71c9a220467f881d118e17b4732885d1cbd35de13f89a713361b0c22a86c504ea114424a873fa97600fc01d8e071bca0f561078e1484ff1b0c22a86c504ea114424a8e5908360a5433f83d5131626646bb85bd04fe398439f94bb008600d472e93511ba535de14a867f0002015ca5d94c31ba61dfc73093511cb912561f896ef1ca10f561ea8e5908361b0c22a86c504ea114414a8749092a39441ec936d001609e42768cc2892b1b0c22a86c504ea1144b7743d59cb2106c36184550d8a09d422882950d061a1413d827f00160f541f58e5087ab396420d86c308aa1b1413a845107aa141c2768d1287af09d422a84d10e2a1c4c34186850d861b141948d770996114472c83ef0836394413d84950e920f5a6bbc02706ce37dc6198e649a0701143408685015259e24c0c53713012ad622a86c30d8a097412c95bb1ca238f420c8ab499e70c0c1748e6299cb1adcafa4cdf86e238ca417c297006a101c0dd955d2975125e14b82f2860f049c2ea849685e71e64619969b105d0bc6129816a85c70b8c7f242ef85de0bcc7de82f11f9d0bce18382f323150bbe7eb919105de477a66ac2f705f20b847e44ccd8f0e1bf223ac4751845195632886551b152ff633f95e69627235c6e285df12522c4a5fac6d919a92d7e5fa893d17f925b62ef896c804f052c11f802704ad22de5f08bdd12462f7a013c8b7047e0d940138527259625b4b218d7b1627247c6bc496d9b0a5b846bb464d92da19343248b3492db2ccc32a8d88916f052c11f88b704ad188e39c86c10c461c7245bc365047e149c01392cb0bbf3714498892b124a370a09bc0b1022102764928b5e804f08fc0a58365116e3394440888510f64224ae582571afe1734311961b013a511411f836519ca21ec6bf8525029622dc440888521120394382809d078616fc013838b0a4e33cc666896d0e4a340caee8cdf282e05fc5268a552c9a28844bd80bb0bbe04dc2a58b1299bf57749dc93b719be24f44554d7f916e339443d888506ca052c11f8d7f016202a444083c3217a0c92844c5c51afe02a43978600804f08fc0a58365116e3394440888510f6027486090890f8a1efc7bd802704ae147c2428d60a11308fc0a583650786422485ec4e50a49422611f814b06ca22dc672888510f6220404e90c10786572c6739089041e065c19281d50162251c6bf84b71929422683a855d085612222aec55d217a101c2049088a18735342a58d6ca18308fc1b288bf0a4a33cc293409dab961ce433f82572b8a56b43768a13195a0272679cce510f622144408ca7116e0d940a5823f0f8a1efc7bd802704ae50cc47581ad089d009e5668027022235fc01085cb19e5009e01380b101664a743f98cf38ed2428c2934ce7803e00940884ce586ca052c1e54cdf99e6152c66f4ccd999a339c49b8ce4a17b10042ae50bb895212bc9244f7b919e149a25ec4bf097928be096807c892f061c2c292cf145e125a70cc8d12789157e21e83770abd33f67bd82f705d64622521ce19148531d681291a518ea457a65accb501d25b0a558c56127ee33f2556caad15613fde05481430c3e019c7fb49278da2249a787c3492a09275e27589d69763010c787403180622ec2508c72114211bc631e86f0830f1ddc0c350b987fa549a4b7c53912dd40360ae900ca16f1de49d94d8d85ee3632857c685215d42a63bf90a896fb0de45be48c78fc2231a459c42b11652ede1278bb691f704f4b0f477b8b9623ea020c77b008132b644c8cac8fe30dcc3f846258e221892859c0b72c8908ce05b8232951b1cac5464c87872e0e446434ae186da4b143ac94d893b32b34570451793b2145a858c1472d3d29de1288a76a15f1b14adc4a398e4a28e223bc0db2d1511ce23b8472a1571cacb3e4e6989fa39a2854c0430aa134b646687a323fd25d64ba8979255a29445bd47319a5a1cc2852c28508a1428e482929a9a5734ac851505ba0b60bac7cc50a3864e254a84dc53326e142660dd807ea12b1cbc39693369e1f1dfca0484a889bf018426f4c5986f6537a257c77904dd05ee257817b253d0a6e14e829b19b9231662c88c518bd39067208299052647d2720d175054e44ea612ce41184a0a8c155913c9c830a4c14c8f0e85ab1cec38e86c5048d09263a98e408053096c00a802901624a620ffd17305aa07fc1244ad995b22b6c3238b92a08f1de4a6b502f8dda023c0f3500fa05e460419e900ea05f0cdc19a902e983f0fec60f503f86ea53b2445c0db102a19b4470888b26a205a2819c25113d52b5637585b895671cacacc4aad955a24f45594ac595aa2b1268fc0731a3d406607f8b26a02306d49ea48e18cda036c470500983e6066c90b460f81da183a674c0ed19d13fde1bd81149f073e0c1fe91869c7709445308e3b25493f6ea5389529b4b1b2447a49479b4a10344a34ac984164c1a562cac915892b365668abe983f101c86c4ac992462b22566cacd15ab24c449e8ad495a304549524acd959a2b4239ec6370e792b3649889251599151e2a18547183d3f360fd85229f07461c1fd8f829f831c4c38686d29b5b02340b74bfb8fb21de440192c929ad20ce5ad8bfb01d636b2418cfc105da3f6a3a3c8310e8e) (ReplayFast.packedGroup 6 0x2471e806100223934151800b018e395417a877304da267c4f6804502a2083c70385290afa02540dc83d68a53004472682a30016031c72a82f50ee609b44d093fd001238f412c86830d025a5c0208e651cce1ea4a0643ef9cc2004472682a3018e395417a867f0a5e0fbc18e858926963972008c0c71caa14dc0048e3d0022399426f8dd30f52096422a86830d021b0436186b70a521f843b487810f0e1e247308e6711ee39742dc88dd0b123542294c0091c7a004473284df1ba60aa40638e631caa244c6204011802214a22c0c1631c2914a629480091c7a115436186b70b0254ac3d18e6111f20aac46f8c688b03031c72a85371ba60aa462140118b0214a40638e55001238f429b80110b7a1e8ca958dd3055230344148c388b7b115436186b71cc223e446f9587195d004641187110d820044318458192363962294c0c71caa002471e835f1cb214a438a871309961b141b0824d1bee1b0438883630c6239942c085bd12362f822dec8250a12385430480eb1cbe058c59845819a4a2f4c37b80eb077e2c7226ec0450d821adc04c809302aa16ca24ac57d0b12162c72e96711cbd0fbe01a800b054609ac4d08961001238f4a3c83d51cca31646fb43d580aa049403e427f809219fc9ec93770ace399c2e9878911ba398c43394cb0f69031e00580091c7a096422a86810cfe1a1436186b71aee381c01f827f1ba6018470a83d51c9a0a8c1f78e612986268496b84951cce23dc46e8cf10d12397410a80491bca00b417b809f18fa031c19085d308f5125670a83d51c9a333473182f9042a120e666847d8642254a1f7ce4d0cfe4d446108e5d0d12399c10a8ccd064233544a943d791be14ec24143d584fe374c6bb8e07007e002c0048e3d09be057473283d51cc21dcc15594c30f22268c52483d7199a398c427875e87af398422a86c30d6e399c47b88dd18450f5626f806104b21c5433f86c50f464d4465396af051a39741ed835f0f0639641268e670d1233445e284fd19e909fe6bb8e070016115436286b700e20aa40dd81eb16d509e66f2806f842a3852005c401080e35fc72a400988aa09d413f800908020fc424a90af1caa1294728400984fe0a5433f873f13422584004877f0ef21df43b98e5d1cc6399c730934b26a237946e9803b00ae28bc03e807b0afa06ec24f8e06801309fc004800b0023009c70a400b8e7e002c20c8e5104fe1a0c20a868507de129472a8493133e27dc13c400980123794008806f0793054470a406f8e7e09fc00584191ca21a0c20a868507de129472a8493133e27dc03782799c9a14d417a84dc80df0a5439f85811cba010c6fb8e011cca09fc00584191ca21a0c20a868507de129472a8493001237944cf89f706ce0f541e14011852a1cfc2c08e5d008637dc7008e6500b209fc00584191ca21a0c20a868507de129472a849304ba00246f2899f13ee26644c5931d04ea1b043628dd300de004413c8127024a397c70a8e4d07ae21f41e483d585be0c644c08e6284f320bc1ea40118d021a1497a400b8012379439f85811cba010c4d089611332262c98e827f052a11540088e5508fa1ee40058dd300ae540c13c87991cca1d246fb83351c9a0c5443d83c9023a056c2de47499ba639743a4881d1c9a0c5443d83c8903b21b440e8f2090db374c72e86c10d6e397c2da858502622bba3a4c11d028616f603e85851cbd002e3dc85bd1c9a21b413d82790e92002c02c83d91bee394412e8d0290db0cd46fb88fb103b08fc70a47b9865209ec13c879900b239941be8df68b7b0c540a983c306520d9c13d87991cc911f636186c51cc21e5c2de950300b2374c6fb8d032b762a8a008ce150012379439f85811cba010c4cf89ed13324c7414a853708fa083c7038ab50376374c0a88d031bee016470085bd04f239947308329066a393443d83ca80130a5413f873f13324c744c589a10b02397402187b90012134405d87150cfe1a14381822b0452011c0e981968013395470a853f0422381c40e827508aa1b0c362844f1ca21064004817325f200441ec849300b21d246fb827b047e0ca428f481d8d061a14aca47b98e7e160472e80431342258496b827f052a374c02b8a2f105e01f47038e150422374c2c28e5f145e02ec021867f1caa0c043dc8163004e1d346fb854b1ae51ee618e852e8b03268c52489a112c24b5c13f82950cfe1ee46f2803b19fe160472a8301103a374c02b8a2f00fa15f42b185d30191207633f93511cc21e5c40e8e5f118e15f443648c78e2219fc38188c6903b19fc2d185630bda0c944a94581934225843dc8de519fe268c52482950cfe20746c28dd326a2168c9bb8e6127b217b43cb8e670b02398a6c2c27f00ae28bc4178d7f9c0e35de1088e14945f047c5174cff84fe0a54024804f1ba6381c02b81bb105e00c4517c12b1bee38540138e4c903b1ee46f2803b052a397c40e8049009e374c7038057025a20ba40ece5f1bca268c52489a112c21c4433f8703103a39843cb886d0afa231e9e98562903b19fc9a882bb1ba615f402b8a2e8f73268c52489a112c20a5433f804d0f72397c40e8e6126a20aec6e9857d006a015c84c83d587aa381a3dcc04d0cfe1e7c2f78e612bfa158c3cb8e670afa23743dc481d8cfe4d2c731804d0f2e21943db87b50afa23749ec8e668e7f1cfc3b5877d0dfa))) (q (ReplayFast.packedGroup 6 0x4c7429a89a3263e26849fe814f1cbe002c16f87130e221a0c340867f0d820f2c440887b1cc6399431487f30ef2061cae78b4d0f8239742e992b0829f020472680311ba600d4442833b029e329c71e829707310cee6e98df700aa00c40408e4d110a00d400582df0e221b04381833b079609ac70a85bd134225841d78e5d06ce15f433c86770c621e7432c80e12da10d9e01a87150e221b04362807f176206e42e982570cea09341b38630875f221438886c10b421e1445686770f3a18c219dc0810b023932135cdd30102393429783ca806302047268dd3006a39843b982ad0b7a26844d18961149209ac08e833b0afa162c24a80751cbe379401886f71bee398c1d785df0f1e1e5c7d78e3c875f213442786770c3e399219dce611ba600d415685bd134629243b983b91cbe0ebc19d8e64877309ac6e98035055a16f44d18a490ee60204726800b025a049c6f28df70632398c43290770f6e38f43c78fae875f3984135811d1ba600d415685bd134225840408e4d0e2a1b1443e83af1bee015403f8e150372095c126836707950ebe0408e4d10fa3984135811d1ba600d415683998b7a266498e8535079509ae6e98035055a16f44d18a491342258496b87730102393400582df04d6397c1cc8e65075e01f402a80571bee38f43d48fae875f21f46e9857d092a37941d785d3018602846fb814f28590ebe2be85810cf10e666e98035010239343b982ad0b7a26844b089a3149209ac72f879106761bdc731884f0bbd0cee3c888570f6d09ae2c5807d00aa015c6fb8e3d1f5e31643c78e6510b21eda040cdd3006a002c16f80091ca60a942de89991346266c98e8a49139209ac72f813101023994430819d076638f4194833b1cb255bc73087730b1653ea040cdd304d6397c0988035054a16f44cd89c9134629244d08a3112c2002c16f8dcf0cf60e6473088710b1602043dd894307710e666e9826b1cbe04c401a82a50b7a26844b0867f0f3a0e641eb8259003238f402b807d0afa161415d8e5c8733374c1358e5f006a0a942de89a127fa0e2c005867f0d821adc7318321030e39743c2804d0ace0384ad9426b9ba600d415285bd133627244cf93310716002c135857d0f7239841cc879d10f2196c6fb8125075e38f412c86e307ae0c821d7c00b05be0cd41d783b30ebe39843ce80091ca61f2c1eb88d711d6097449d8e672172394232dcdd3071609ac3dc8e61073221e42be861f0f2a19da1cccdd3071609ac3dc8e610afa00d415285bd13324c74732819d0cb638f409287a31bee196439f88551cc509ae6e98035054a16f44d089610716002c1ea8df704d63794190812b00fa015c71e881b108a399442f873e84d7374c15280350b7a26844b083d51bee050c1cc8e610f2609ac39f887928d51cfe7308dd30e7e3992135c84d28d609aa3c9c00b05be1e4a1ccc2a5006a16f44d0896107aa37dc4d18a4913324c743b994fb1cca3fdc71e80570f2e247403e83990f6d206e726800b05be379419088451cca216ca6847b98016125437b83208f2b053470a47938ba617bc5d88e5c8ebf21ac731474998b2399239fc035054a16f44cd89c913324c7400582df0012394c0ce909b1c7a39641bb956e8dc7002c16f80091ca63fdc5be8df71cb20ce4a83465b806a0a942de899b1392266498e800b05be067471e87a30cb2398c42a83b306520cf49628df68cb31e0443f87ce833b0cdcb4a408182620a9401a877310e2162c1ea87b70f76196403e80810cb61e443ca87930dc617040ce86b51452184a37bc67f0afa162472e85ed2c95177e341867f0f6e1ed4130858911ae399ca138e5c8b7b002c16f80091ca609bc3be87731cce01bc730453586520da41b08e652a2638f2297c00b0e2a1c4436086c5055a0a5c7308e3d194e0d8c1af8df71cca18c472c824d123620cc4288e63062e0c6472a8de50a5a047c59844958cfe1252294c67f091b1a14063c1d71631027e8068e14812b075c04d400b813e002c4a9848d018e0f3473183050129123645386b70d8609e447892a711021f14731890f10f60f6c5618a3b159509e6589896c818f031c72a809f114e002c36186b7023223c4a6096af078a09e42c08e6500161c443608e5f0c5221743b186091bee0fbe0a58e1484f31f843ce881b0f9e301c42040c792a6027c453800b122233cc1808de50d861adc06385df1c2a23c40ab9552818f2c4c36186b729e6360c44088f0812b02546f2409f9cce3334731895319e60c1413c8e54812b055c70a406f8d0619fc3c188eb118100460ee8e14801739344a982f71bca01bc72a82f512a500260048e3d04b2031c72a80111c9a14d417a82a3012a1e8c005899b1392027c1d78329091a37dc19e8e6504fe0f5e34186810f02502a04fce4d013e37dc0338e550a6a39f4194837b076209ae42f8e64813f04740908125025237946e98e5f008a0184aa5400b8022393415180c71caa0bd4005826b04da027c3bc8e62812b004472680c71caa0bd404a827f863e254a04ac09f012a385204fc67f008600ec72e934b1bc902560048e3d07de374c03080111c9a0a8c00580c71caa0bd4730877304da268c524931f13424b5c12c86810cfe1a1404a804904fe168c23d934b005a397c2e98de5013e04bc061409587de374c0088e4d018e395417a8e611cba025418e8952812b) (q (ReplayFast.packedGroup 6 0xba246ac89911a92a8e20891c69463034c04886ed265a5924a9248d99f963efa174cf3b05d23ca23b7c76f11b21682517d1ab067a404a4fbc2e50701253e85a82e1219122be4a9894f28ba0c0c45742e385c6254a4ebc18113e50bfe47587d085fb1c945fa42fb911a1e7444842ef85de44ac170913485df0bd4174912885cf18dc72042e5959a5632171c2ef05ce0bec17282e285f70b9c8d482fb1f910b9e17e82ff05ce3f0a4c0c33522550f8e1f1845292db199c3154965ac3211440bb93da901f33544074957816a091248ec8cf25561142407c80f060a0bb47de48f79c5e1c7246ec8dd20c20fec8dd48dd880e0fc482f48c187722302463c3f1080e41c2462c54b0c864ee2460c17b0e3922b62e08a3890e30e2c09881251f2521be8798953015e0c141ae94af1f49106620c90dc90db0b1c4a948678532429a432c0751751218642e8845122e211a42ecc9107e2100486d485b820e3d223fccaf715e21fe457c4857898a25942654847908e43ac203903a908f10042059038908b3014206840121e921064628c6312463192190cba30642302a0f2c08b03c920ce15482a523a120be39593f0904b0fa489888a11ac120760fa92fc903706a412781e6901f33548c882eb1fad13ae27589d7101e13fc2858bd2901f34145e547e9860a20c23e5c21124291ee6a59824c8f2b1bbc5574793913a22ca3bec1b50a3a4f423afc6c30fd22a0a3abc6e1143a261c9d3858e8c3f0dd402e861f02921cfa3a4c84f2a6d1cfe05881148def433c784812b1f591b8e3b982ad04dd1a0647c82788cf71f2413c46778dfa23c233ac0af1f620bac85f465b8dce1b4a2dac6eb0b6919667b4890f1ec914d629a8f1a8c531b9c31488bb11e118ee35f8581255518a63c287830d3117d600b80968bbf0f044a945bd8eda1f643da955f1059168602c8797066a326a2c0c78311f114d615691608a5f37840f3450f8dd2521a26ec4f909da2f5a24ac34106924592246c31d08f7517c4a943ef874e305a1ebc31f129e254a1e4c1b501fe09321dcc68516950ebe377926c87331de4ab3880486cf0dc48b9433b86da45ca190cc190a1e2e82188c1dd013509ae3df8278829f168c9bb409f867a0eca037c31112a5010648788028023096c3418681002100c61538e9e80231f9c793400b853e053a004c67f0d0a002472980310016031c703400b9c2a027c6fb803f00de39843b980310012394c0ee801102ba026c2be800b1c7a0a643cb80590b7a26644d1931d149209f43db83291931002e018815d0012394c0ee806f1cc2002c38a87110d821b1426f8e650c6201041de950f04ae10cc12640419bee1c5436283cb06be39641268857123620ca008c0091ca600c40ee809f1bee0044733803f00de39840058e4d00820a9c02281510b7a266498e814f1bc638f20a7c7971aa9027e0088e67007e01bc730803100160024729814f013e38540ee826b1c9a0a9c2de89a3149201040228d03273a09642be8e3d10de062a135c0091ca600c40ee800b029e01740378e6105be1adcb14809b09ba15f46f2826b06d20d847328e3d0532215ca68426b822a3cbc1e5409f8012394c01880111cce017401f867f00924f642be809f00de39843b98e4d054e16f44d1833b149238f4a7d8748829f051c09e8041999a0c82008c031002201040a28e148103012423d40418022002c16f803f00de39843b9841104e626849fe80310102053c72e80410b06397c0af8e14829f00c400587150e221a043428049067638f412c8061019a4d9a040c011010200c2008c00b05be00fc0378e610ee6104413989a31492266498e814f1cba00441358e3c867701bc7308797053200c402489a31492266498e800b0cfe39346aa8df70676159c2be85a3031621c472f433b8eae1e24681832084d701bc7308797053209ac6fb80591aaa09f4726832920020f2a135c031009200241358e52802300c402480091ca60184008809283171dcc14c87970f6d053e00582df007e01bc7308773082209cc4d093fd133e25fc0188689031501be018800b05be0024729867f26a23974021877f029e0cec703806f1cce1a24208827313424ff44ab818b808215f404d81b903150cee018867f00121234729426b8022580a0a7c031029e19fc9a88e5d1c2a0024729800b006214a47038de5023a010c16f815f02ba051472f83211bee175c66680a11cce030c96885f4829f0f24018408182ba3852018c7110d821c0c35b8dd30062053c72f833b1bee049c1b380810f021e1473185fb1cba16d42ea8585166502060188dd307320a5c71e87a304b20d9c0408e4d04d6220443d83da87330d9c0a78e5f1ba60cec6fb812700aa1b04388862b006a16f45798af5134218ecb1b4367829e397c6e9833b1bee049c02a803506ce15f41cc955b0b790e6601886b70d82053c1b385b50f0a002c0408e4d07820eec388833b0c56374c38986830cfe0a5c71e87a31d260a340098847266e203c3f943678016020472683c10776053c72f8dd3067637dc09380550d821c443158031006a0b7c1b38e5d0b0a49cc14b8e3d18e61e044238e63060e39921b3c0091ca600c43e988eb1cce1df419d8df71ba600d433f8785057631cc3e7804f1c7a1e7470382971cca1044700433b810239341f78dd3006202047268ca71c7a0a5c01a85bd1332) (ReplayFast.packedGroup 6 0x2cfc3278b328ff31e249d843ad960a1fe41cb83ad18252c161c98b0496db1e142f4931904551e6e6858cab04ee30ea22fcb6d08be331202dc79b00b609f21d5d0c31ab50ea61d48ba11aea0eac61d43a9969e0ea45944b9780e63ef25c4c0452c05296e3758a5a96cb40fc44443cd85be0f325b1c7ef241519163228b3c95af2b5c5c4807716dd21964328b6500ee2d8a432c07310c92b8e5718ca901d203bc5924ae395c62f6c0768bba97272e5c5cc8b929f7f19bc518946e9f7b01d46224fb180f22cd27a4cadb00ee2e4a799c1810db65132636c7e7192a31b416e4f29800e1c72793c50909fa34ba784c1f32c750c7e18f95a51d8b32549ac4e678fde2422057c0af21fd334666890fe9b6f34b46db48d391a64292647d619191e0a324fcc3c101b627e2732c5bf27f5398e7308aed00f22c82730c07500e630d270ac6631c2a578a310c6210da5397e2c591da9cbb44041a190b4978f29f4af14bb5adda2f1c27d8bb48f731cec3dc4e599e76476c2c291d89cab0244b404c2198422d4a729cf3b023e405a1d0c27d2d3620b21c7c38f07422c22193d407064d39461e080db2ced3936b37816c862b0c544a94e3380ea01dc5bb47318ca21cc2421c7991085225614b889493771c444dd476d959a52023a4c76d0e910c1e01b830690b321647194a0b8e06282a493c6c5124d36365fa94f29283094c80c481d84a22072371c0350dc50f2628e83c88c771b4431d4187806e061a496c7731b191e7e026879e8ef7198c3bd46258e1618923bac4850ee91406b48894082c357240b044278a02109a32bc6ed125917162e28656947f00fc51f44178542105a55cc1db1571032e12a80ca93a71b2c4e949bb8e0a26ea445c3c1111538f631c900883131dcc0c44e33869249ea650c071194133661278cd89793096c5e44a81a8722a040928ec49c3f0afc4fb4e158d9a23449c14e078c120d3c1794df7877a59526f2c46b03792d2e4148b4a92ab0e5c4aa4835a69e14ba3f9c835059e1fca6e9c73911a65a9a297c1a904a628142974dcfa456466c1a4901c9b8b154c2ff4dc3991e54aa511d10d07fa43722eeca230bb933162358cc49b8324f44988b609b7f32bc5aa4da78dce22ec3e288f09b371b9c4784d9997ae360a604c67f152630225ebc93117ad360e66a8bf88407131410184ca9ae7360c6b94d8b86de212a1f7c39707dd362633f8f329b0b316c93c4c21874e31723a2c2010e761d125d0c3ad2c9d2c7e4148ba0951b24f458f4745919e3082395c67f151a1cac94e87449aef0afcb434a6d80e229b26acc6691ab103de46786e70cfe35dc22640d581ee03526c1c9251a7e36ca6bfc67f2d0a4c326bbc00f08a535ce69f8db49ab31f24b334d55a61620626a8c5ff1a4b20544a9460d8db218d43064d21959a51f2686d40f01a9341e29d92209a0b3ecc6404cff889e1bf43a14cf590fe22146954cf3919a232c7d94cf1914e4c225ebc93d17fd2f165eb8bc499ab24945fb4cd1860a3e9a657c92516a531de3238d9e96072c0c1cb83a118ed2c0e581838f161d326e64d89251262367a64dcda1127a368a64cd24d0532457a64bc7c919231bac7974c7d924a31ca634cc69124a24c468d4c7392622e6a634cd21127a3472611cb9f127a2e72610d2810c461b4a408c8cf102130663a1844e981706ac04281ec980f14740da82468aab17fc3008555270d1d0e36982bf0e852fd6a848bf4980b233c0d68485191a11325facdbf127a24946e04bd78a7614c48654bc5a18e14cc8764ba9a4f20faa5d1d03b21f21a248814afda02e2bf48c54957909240fc4ab4ba181da0d52433c867213d2e1649e8bac9703007c0d3940496e72dcc87548af863e22ba5bfc80f08f92dce29d90c896db2dfc22b8b8494d3512c68449dba9720f5a18bc31712a50ea61d683a915e91aa638a82448d4f0f44534841313b61aa43538c9696d7584c8a74b4d8f0a4a846864b4b81da369a3f9c5cb0fe52cc633395e4963b15c44254b198c8e0012589c46f286d1c5e38b871909912bce47988cb11852386336881511c24d444484ab58256431a550c10f070925b654186d291ab35646cc893d1b3521beb1f93b525190c0e4378303060a3f8a437cfef06024952418c2991e31111622284471a111a0621d88d48c4701a4360871d0c462a82316cb9d124a2e6a07ec83108e903560808251254a06a408082510cce2b3434080fd10de4a940da86d10d7e18b443d89d5020209443338acd0d0203f495286cf12da1c6438281b50c5a124455a80d3044a011c06a486f82da01140b540d582ce05b406a887710dd2b3ea8b8acf18d624c462e4acf924a24f462f4acb959611ac22b8b6c9597309c22d8b6e957b341c8274aab97225b945c54aa99a7e35b2532d07907f6480a418c47308d611a45b946b385de387a340c2510202199c31686b302da21ec95286bf0da206d40d484870d011ace31680190042040433386b302d60f0443b92a50da206d40d4848701325ba455a886e8fd31fa48cf82eb10611ace35981b503522992552cacb159e249455e4a6582a6096453284870cf630945558aa5124a2aa2532c01900420262359c101254918b608086670c5a299438c86b281fb04040168a7b297a03f255ac473170d11d62398b8108ea335a557d6a5187d0bbe4a1892b18bd0ba61778293052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c01989531cf60c7c8ed91df1cda478442987d91c0e06ec80b403380ae223469583d705720b7c1cf91db23be47844298035208e1f643bc8bfb0f3226644d089a3121e291c9fe8961263e478c0c395cf23b217a49c6857d20c601f4019864b0c7258f441588eb123e36f21cfc05710be0e7c92d9251026200d482389a127fa25840c3807d249615f42f4439f833a0cdc4d3931d1336271c1d98131208e493a183cd2b005601c41eb831f23b639c48ef91e1226a1e8c1cf82df15c2405c04fc09f060e4762240c5d523b10e7e01a91db208e26849fe8961030e47642f4857d095a405c02a812700f90c7e695802b10be2234420409f959a02b43c2804d0bd24cdc25c95ed254619fc0b690b30ed5014e0988125204900ae1eb80ad0f3e014c04f91d91ce2477c73691e1006a1de429f87d910a21e6418f839f202e30cc1a78e01092e269c4d78607148a280c8598893105a246c8eb84812392210c20883fb23c646f43c188eb2c0a4fe4215802a8903101c1f89063237a12dcb0a439f92a6477c8f088510fb239b473883d7015a06ee4038c42813f014c3cf809f12a6217c1cf81bb090223ac42a886b85f2496a42ac19d134e266c17c925d2ab227b21cfc79f013e050c1cf83d7028602b442684470c0e19ec3384843a0c6082410e84bd11ed201e3cc832906e2544c40391e88ed7085c103871c8973096c94e8e2e8903254c02b8275090240a4807925b2492049461980350efe26b498e8e0112c2271c03d83b7037214cc24591e921fe10ac107921107f6421a240c2f912a5111e4a983d705f2496c0ce8337108626bc3eb8a0305b21d1c1b8891b23d10c7e02b879f07ae0b7c04f8e711cda478401a90bb13324c7461994f1202e0d348eb831f2191027e16f844710d60b7c223809f090240ac19a876b006a12e485d4481833a269c4cd9046888f496c0ce803527e642ea1eac80307a720b449283b0813f0b7c1eb8035217626644cd931d139206747568eab013e490418f9100813f14cc19983b080a7014c04f895307aa477c8f0885107a6312a1eac85f013e254c7f7853087a71ffc63141bb90be254c5788680813f014c16f8481013e0b7c3cf83d70f4606ec8ef91e107aa21445fd890f07a6478a0ddc85f0f460b7c1eb80d715ee049422383d3037512061eb84ad19be44d44359162813f44d48b1916510aa027a1eac79f0376476480b91df23c2214480480550f3e47641ea857d0cf106ee42f80352176267c4bf8fc9200240742408bb320360fc47fe81bb041e3fca0ddc1bb26c1217e435885f24b5014e02989531cf621341eb85311fde477c8f08fbd06d647a448d8c6b0ffe31327f7c95307ae2b84340879f024a0be45788fef06d647a42998aed02b243fa7f7c0ad251655b4ab79577085a4bc27e5c15921913ef673680ad1887432410b81ee95e300d44a9812505f248a492d92490a760cf43bf83b713964b1c138840713db421c10790fe8d03405c17c90288a6344d417c916280a721343cf82df19be027c02980d715e200d485d89a3263e14c409291d923be47843bf95368a63408c80b902b20521dfcb0b409fa26a458c8b2900b208e12e404f405385be21343cf83d700a60dac1948035090214c485d89a313364c7c4e4876b23b21a043bf878300811dae09283b28d031e8c73891df1cda47844938bfb121e478c47587d10d02512a298c4811f9240048e491e123ae246c2988c428903408c80b902b20420bfe25484b92135014e16f884d006a014cab782ff0ed61e0ca6b84471346266c98f89c91f7a010217fd56d08761e8c146806b00da0b7c42682ff0902035ca754481824a303c736944b0da623bc3e842ff9bfa37ec223944b05fd014e3cf8fc90efe12a44d1931f00a61e0c22390010083477c8f091e30fb20102223d0291fee243c81640538f460a34029879f1f924024254899b139201ac036956d07ae111c254899f13da10541ea857d0a961f4446784811f961d347388e6d0cb5120646b8125181e01d48e48e6d21921204369820f11d215721eac4a91342258401a83d51fde01fa223c7a3051a01acab68dfd1bf6405c81590291fee426c4879021205a2ecc2238c19289623a43e84cdf85be0f5c256913522c6390c7229165208e266c4e4909b22b6427c18fc3710286337c30c8217040e12f418f5009823a05647fe8fcb219140060928fca9fef40ac5fd90289f9300d4924922323b2408c3bc853b1f913fbe8e481bb1faf432410790629f9712a44cd89c90efe00d404f935f0a7648aa7e4c12526bd3ef604f8125248214cc9af47a185d61e82600c04502a60b1255bc35d0fda1d02078c055024e03c2482c7a128c2533a3d0c03b27751d0618594228bf31d0490245c58bf217ac60084bd0fce096ca1e80ad008a17dc3c08517070e017409e820526c631e448287a1156e1714ad845178f02096ca1e80612a8612b40228c01040a145a6bac1d7295933160308bb094bb0034b5e884e84fb1dcc3cb818b14ba297c98e899b04fa00041374ca988761b4a5edc9a31492213a258c2c5012e16742d684b0976301140aa954a974317545d8464f8c9e195632586549733050ca49867890870674b4d8842813f049404f484f909e53e259bc87528d52a3e01e8a8f0a99193e3278649166d2cce04d8b0583ba075c11140c18b06175c3b880c08c9f) (ReplayFast.packedGroup 6 0x47844288d2b00164774a5b91d90baa312a005d1df23c221443bc8791001647641488a5f04c2213c8f1857d1af90a468ef91e110a21de44cd8a57095e010401f938d20c509f6695802b00023cec02291df23c221443ec815505fe0a4480b8335111247741d88061226a0d3c179827d0c0e15f433943b18ef2123c33c91d90afa2f6c25443358f3e33148ec851522690bfe3bc85d30bde201464291d8852300ac0008f3b00ba34ac0aa804523be47843bc848f23b212a44d18a49052219e42be85af109e4772148c00100560bfc79d418b815a0eb41b8818a8413493c09490288003000401a419d936a024a01ac88d1b19002e2c18ba0800334ac000819d000200ac01a800a8377242c44b40359cf60b7c69585f30bca17bc42f83d7015a0be47528f65249201140aa80430efe0eb401a807b198a0dac444818ba3d2246c632407b8d0239ec16f80ad0a620e1c70084bd1c5e0b6c78687530ec208247b7896b20e900d61eb8d2b015a39ec16f82f91d4a05542f792490be617942e983070a6201ec92a80350afa373201ac77f00861534b5e818a8067017432f866902264cec9ce400b9a56050c000c85f00560f5c695800124b621ac7b38779008a0554019902b006a222492b81bb22ca002c4d3899b088d06ee030848f249612a44d1899b149227240dd83290672490433c857d0f6e1eec3c788df052210cc91541bb87ba49041b58c12806b1e7c66285af249645942548335133627241d8853b22020f4c91540339a5600ac0008f6702aa0f5c435925b10be00cc8b280350cf215f42d785a324ae492c0dd818a806b00ac00082ff1ecd00ce01a8032800300ac695800102b20554782400180560f5c695800107ab254caf68045076f0be47b2439f94062732000c2df10be00ac69583d700020edc44483d50afe0e7c814916324aa30cc3b78189134e43fc92e857d1336083c6be908121750e7e2bf85430ef20e7c223457f866e0cf48054447895212bc01f8551088e168c33c45438f221e648b043d587ae34ac16f83b701ba0f547b2902924aa018419e87730a8648a404981dd21fd150e3c888df0a764d6c9c583b087ab037416f80ad04b61de41ea832906d6150c25484af007e111c2a88061091d150e4cd839f13921e4484d923c87ab1de416f83d5095212bc01f8c13067a3b748118ff300c2168c2a191ad27b915467778513841e3c121eac7d91332268c523931f1492200c609833d204e1e44a7d935b0afa247c339860710550ede3cf83b707aa144c81492490a2b30cc9f984a88a270cdc3cc879f0ef20e7c25484af088f420410790f887ab3c6c8ae900b0b5e12a419e899b13920ec429d914d213e0f4e0ee92fe876f1e7c6628f5f1dba12a419e899b1392426c1d88f5d0a760dacab78f4e800300046c6802b1eca0bfe02e8d2b17622222000c0011b1906eea3b84a881cf457478d85a31c5a4e72000c77905be217c0158d2b07ae22243cf803501ce06ec194837105fe1e641cf84a9095e48e4000909b260a53c21cfc7d91332268c4cd8a47263e27241ea42ffa2ba0bfc8ad40e78f3e1de43ec82df043a420485d89991346266c523931f1392200c1cf80e6837734ac3cf80dd07ae02b412d81bb1ebe4574b0d85af00ba0cdc9ce8aad136a567a0ddc7790fb20b7c25489991346266c523931f1392200c0dd839f8f320cdc1e941bb9a56039e78d807b8b5e373201ac4ad111100ae695802b006a223407380d90ba6477c8f091db10a61f640dd82df1cda39c41eb8d2b015a01ec1cf83ad8e5e07ba1cfd1df0fb20f5c1b68807226901ee8ef91e123b6214c80b812700f5039e0158d2b01ce0676435814381c2254a073cd2b0056036401a8d2b0056223442f80e112a60be492781311d4a0f5c73d80ad0e5e07bc194807b15c20dc48b191e9033a14cc9aa407b8d025b2caa840358056174c69585ef00f6477c8f091d90ef200d48ee858914b900d603d8d2b005617942f991e10ba6477c3ec88510376050c80b85ef23b214fc3bc803501ce44d43cc8c331c02269c5078a450aa2224c4548687146e478a073c07b1a563f2c695802b0bca17cc03d85d323be47843ec88510376050c80b85ef23b214fc073433b86d612f4abb40e78ba6477c8f087d910a206ec16f8e6d1ce20f5c69580ad03de0ca41b591e91236039c57d431f8f06478c4878b6081cf015401a8e6d1ce202b4864820f0ed6418c71784c3237a0fec0b996a11332291c4a480e70e8d050e16f91df10a21f647368e7107ae34ac0568143060e0cec89a41bb8ef2534c823407b90be00ac69585f30bca17bc2e981bb12a621ac18f89531a5617bc2e9803505f21a049248055024a1dfc1cf9163033a38044d389ad141e258403d439f9a5617bc4a982f9249217cc2e9877f067a049402a895305f23a9401a8e7b07ae34ac05681ef06d647a429983b713964b1c967895f04e201ee2a8807b030227b218fc6331a56050c18f433b900e07ba18fc95310d639ec42f83d71a5602b401a82f91d4a3a9c75192490efe0c1c8b1819d088e269c507854d0afe161c0f7819d135627fc19b80e512a634ac0568371100e47a43eb85c3104e14cc16d9379092628a428a8513034a108435a4307867653640c3820126b106eea2b802a830f0db4b36402b805601f64448d8c80670db41d68c3c80570f5c69580ad0056)) (q (ReplayFast.packedGroup 6 0x7ec12d81bb157e15a463c839f155218ec58094730736233c9658451262a0a321d0caab01363984782439f90f20f5c3f694b903f6096c39c94910c2e20e41488aa9157e31e431d93d504ae4b2c1cdd53b184a0c8461a854b24710be6b32889085b30be4924420985f20822021c01d05b101060218040873343f414f909e865f0cbc809832b20150cbe1978980867b114c46882e4824b34ac1eb8375058e254c1ea81250d010ce609283391eb9014e0298f6102523b7202dc05b1ff90cee3f687a91b150cd653e844e8523326c14840c98d662aba062c7990741000e062800301910c8e0588113030e4ce218fc54b24910c1e0d2842685ff23c4467848685e74c54a6d42e3a62a024a159c7ef2c0d0ac669a8d4c855f24f44988da2852335746af89231ab509f63e48d8c84f7546c59742719d9a3d942ed8f5e84c3098476681211db9099619182e284c304940958f9083ef07dc0cb41bb8a66341a0c5c09701361bbc543418780ca044a0b9cb59169e24d45ab409f826243ea04ec09d172e01d44918c46813b2dc44918b7680b70494782404380862d744a18b52808724dc04e4041965e2cb449a8b28806b54bc658403380663d8c157922680670acc1588f4e805728bc198832f205500061eb8d2b000200ac0198041008600d489a8299052a47748e4805b23b622348ef91e110a239b473880ad01c20eb404f90172d9618243b1409f808a02b46e683710cba56c202dc5af013607748644043806600ac1308d2a808300cc0158d2b04c200ac02091db111a00cc13e82df1a5601148ef91e110a21f643bc8e6d1ce2000401a913505320a543cc91dd239252dcad782c523b2512429f80430baa0e644028a6714d61d3c96790a90a9a22a42be93a323c500d66958033008a0f5c0568acd005639b4738800104b6018401a8093012e00b494a91dd0dda26d4ae081a70556588c21691c8808300cc01580011a56010489a8299052a47748e48bb100ba09c2020c02b006639b473880011a5600d40c591dd05564722019cd2b00660364000802b013e097c16f80330ba647841eb8f3b052e44d415691dd0552472402d91d712361e8c25691df10a21de469580410bde17948ec8acd23c2475c48d8e6d23be39c405690c9041e1dac8318e2f098612e48de8783063e05cc8f1807326e5027e01981431a5500ce01591e107ae000479d8297226a0ab48ee82a92392016c8eb891b1ce21e8c256901723be2144695803305be097c0c390c902b2027c8ed418785be39c43d18927095a39b48ef95ed030e010400980772a8e10eca258ce0806734ac4a980d700560f5c0008297226a0ab48ee82a9239234ac8ef91e110a2016c25691d71236010401990c88083405c44691db024e2d6a019c20f20c6478402d91d712361e8c8ef88510f3e4764019804111d6478c4878dca80831f4c132857d0936478a019d1df23c221443bc8e6d1ce2081c107821720c600cc02091e314d64b1c40440338f46249c256878311d61f442d5859b28962a7c21d90b3113d00ae000802b00660a4c2984033800200ac0dd80331cf634ac1eb80d900c20114056825b0126025cb3586ed159a00b494a89b50d0a069c0be9623191a09e2019cd2b00e20e6c43582df10be0f5c1ea829304f600cc298427b854e09ce17c9254806734ac0aa888d0f4654ac1b5803323d106ee0158001054a0eda0c3cb410ffe2d82015cd2b12a603844a9802b10be00041eb8d2b054e0a8c14981870376402c8b0914d22c652dc8ae8271111a457c09485d501ae2cfa138c155176216bc031809b03ae077433895e10c6106ee1eb8d2b0002217c0c382a3054e011403080351112495c81380311d42489c0c5924d0c1204a406b809725462d120c5c061008a055425840359a56331401a418785260a8c1538045015a04f402e8093030e45340ee9212830f12b45e18187244e10cc99d402b800200ac1528f6680570004005807b07ae217c01584ad054a0a8c76e8f611e9e0cf4094860900b63d7448d85330e8e0e7c1da407b854e0a947b1402b80560004005885f07ae0a9c15282a31ec63d3c02d8f5d0a6600ce48d8d80805734ac444879f00560004005954f10be0f5c15282a31eca3d7c7a780430066016e1b5956e8067254c76e833d0ef23d7448d8033003e016c16582c7050601ec1398c7b1e8e0fec2a8407b867a1f646ec89991346291c98f87471006181c48790b31ed23c14b03876a80b755b42168f470aa20fec64e40339dba0cf43ec9547082a10b47a385131dde0fec0b992c31332262c523859707b100ae000800b07ae12b403e400b854a0a4c78d4001805600048ef91e11e76214400582df04fa00cc44691db00b6405cb65860918a1016e019888d05be09f469591df23c221447368e7103160f5a019c2df04fa174c695804523be478442887791cda39c41eb80ad02aa17bc2f285f3075a476419480430066016c03d8cc5067647748f487911236372c7c085bc80b7010c29f832905be477c42887790fb239b47388e6b1cde0f5c69580ad060e0dc489a91e90f32246c4168a7514e64b1c98992cf256e295c138805b04f615348548801083a107c21086d9115206ea019c5f30bca17bc0aa8045015a2224662807b06e200ca13ecd2b008a0f5caf6826182a24322005c00100563cec695895304fa22348ed80e123be) (q (ReplayFast.packedGroup 6 0xa049144481994e1e8ca9590291eca015430481271e1d09be1318885249e57fc022804d1eca49242c28f65110a493c24a835b06ae40a48b18127052e01043e48aee84c712c4131888504f20f5c3e485e884c70f0c25880dd019e221413c82910f7e1f242f482ff04c60f7413785d524963a648d183430ff60a5c14a8f5f24460a0604d809711ce23bc543426f9d3a0a0447388ef11d609bc3e3809a84c709e456682591f5e55b4a95828d119e29f400f806d0eda098c2ea924b23463d7c81183490c12049c583426384f23a7424086d3006a23bc47482628a27457c78d81272015132614b8e06896357fc02680450616254c442884d092a0ca41ad835906ae0a443fb87ff2b6e0f7425885d524963d7c8118609092d12c6928800512360a5c635449586160f0a16dc2db22ca44ac1a4900a890349448d2834906864094653915e85b70b6c24a834320550a0692891a5244a457c4a5828087af0ef44a98291058e175416942dba3560d3c80942d385da468a163c2ed23490a061a187fa84df49448d28f6124a60d0c14b890f182d098e9289085234a409492992250692243c1548c16813f49441a79024812b0bb4895405b8b12062201fcd351b21000602d800104f236341eb803f06de44d41ba901700b20ca48ef87791a56235c289884d013e02548ee409f85323e7a04acacd10760dd41b980ad0fda1f1443c87c90ed2476c04a872f01b2037c04f80e105b5027e8eb80ad1cda39c40fd82c705a64a74264889d23c6243c14083b123b252a45f986891fad025614885e9090100fe01f83d723be098c3ce87a923ba44d44318299108100fe4268d2b07ae52bc07080d701ba0b7c25891df0ef2235c148853b23ba224429f809f226a0a643cb87b514be266c13784a90dc600fc8ec8f3b20c6168c04a409f98b254ec965809f219114fe8ee884d295e0b7c46b91c911e60aaca7587fb0a7e44d43cb87b514be266c25486e323b23cec2d18d7c8a7f1ea462c953b2a560cec80b92cb25023cec33180e910c914ee3e288790f92476c2b284808a630a5c79d45159ca63f3a0efc127202d07360ef81cd0da5144e12d83d6897b43fc87c85d521f512c61eb87ed13b512be00e80150131126e45c84ba888f22c43a6443b85260a9c8b0442797fa159a210c75b0f4a33b220fc0d712a50f768af85d522b908263ad8cec80b7363400082790412016a139c257015d082669580e101b2235c16c883d12a621341eb94cd06e647a4299827b04120e7443c85ef04e50e3e5878b0d12462c2216cc2d904f6321c01a42d992a62c0c498838e84e7254c1eb827305b20ceca6687710a62168434043d996362c5a1eacadf15ba248c56d405b80b634aa1e9c2b10a962aa21dbd58b1ad50eb613d8dc11b7d0e867508e45031237f202dc27900b600021ccc27b15520ac4323941485ff3a9474d85d51d2d061617f88f282b31cec7084125a6d64a9204fc2572502121a02dc3d704b61fb4056805b107a20ec1b98acd2166027c44882910f8a1f2417293b115061a0cadb8533024a035c4a982db097239ec16c81fb17fa0eac554854b1a69049629983d706ea0dbc056812504f6037416380530136025c3778a872a5a2e9204fc05b107a0f5c1b9836f107602b443c8159013e04940c2896f0732545a092c3d706e61fb44a982db23d20494299827a830b081c10b8acd06ea0dcc1b780ad0fda096c06e82c70762095c965839f030a02240ee802d11e6581c4f3439faa463a520c2d2cb041e081c10b8acd030a073cada802d2b82279c190c8a307d106164798e1b0ad257f20acc15502b201ec4b79516813f016c41e867080b70f5c3f6825b297252bc0fd80d701ba016c44882fb052253bc3e287c910960c840c28705013e0e7c63f862a813f4b146e6800b0ff653ac1cb809f186a30ec3218f60830b06141cf809b012e1bbc011875f0ed21a0c543439f80a653ac13d800b16e655bc4b74321909607ec10b818506421bbc566875f253a1da4b5989d30d061882190c09b04ae014c94094eb2a76002a0c2c625258a373463c800b073d016e1eb94af01ba035c3f694b9015a213443c818500b6198c375884b254e1d443d287a706421c0438190950da60b1497343218fda212c3d387a50eb61d4437581fb06422c0455c938d090e230c9738e251b110c863f6884b0f4e1e943a890b3159a1bac12d88d707420c843f883ad0e76547c965825686430ec412b92cb03ba073c37e807b0da60c8474a43b1a6d609321d0c7a50ea23c8439f861f0e7608ec9738339ac164cda02dc18510f20f5ca5780dd01ae1fb4a5c8339042e2e641d0805b01360b14965936880b701ec02d94ea874351cc4b7827b07424b2ca9d8399064243da19cc18507ae52bc06b867110f20f5ca5780dd01ae1fb4a5c81fb015a096c46b884d0e72524430b861b075a0ce4580896f157e09ec1d092cb03ae26d4a9d95be8673083c19c43ad96fa12f40188ea51d3e37ec72187790b410ce61d692cb2b3e077403d87fb29d60c8419c9020875b026c12b807b049a4dac1cfcac5154d06161eb87ed030a27ec331839b8f4a212a0c2c87911e60f5ca5780d71afa0e6c10b821d16e60614555809b1cc63c121cdc3d70fda19c430b873910f252e40fd839b097e12f467286c311f10e6e1eb87ed0ce20a4441c861710f2524439c88f32972) (ReplayFast.packedGroup 6 0x176c3c880f122ba3c6c2d180491c5a026a05ec1630179039e13c88d7052206748b091631f7245942ed879101e2457478d804901cd067613780b104f2235c01a8acd04b6105c0138223033a107487e419d80ba011c0ce441d84f2235c18183051f4d105e20e8299082d107692b834d2479105e20b834d060a3f9a20bc3051fb90c963c880f0817b0c9405e83058f2e1dcc3da9477299d0c0e20e853482c70a6405ed257069e409a04fc057009a254c44383c302c6334204ac67f0dce003c47c405b85120a2c00e957c809b09bc1ab83bd077e254c181804d05320a44a758263017a1f32026c30522c5006e000805b0036027a025c09522c5006e02b888702b60ef4abc8dc90036254c194884d0522012c19c804d082e011404b857d031202543ff82630532123e17691a6831349540c49162882f0a4420b82790ce2123c1d0872d0dce51fcae282730d3e121a1d0d3dd0741123e13c88f31afa0e8437388bb11f22a0c3668b0a809b213402b888702b60ef402582792af20d7c0268045091e536ca0d8f2325960a3c3a884b98eb6125e46192a6809b09e4abc8dc90036254c44384970dd612e413992cb18c20a3c017804d0ea2233469680e3252a4cdc012867f13ea215c1cf88b48973327c9ea86d1036a5ba224bc2790ce2125c13992cb051e00bc3a8863127625884ace83a0892f09e493c93d51a761a7c35f86cf0da2085c147885b11e2140c6be947f0741012e148827912a60d84054818301c6012c026959d0742105e2be8417012a1ffc131841d8532107220bd25b24aa46a47b291630ee6105a1e9ccb5177d0ce619c9028813f000402b888702b6027c1e143a185220e8492a8f65249216241e9803f9a6a00fc4928d9287430b4c3ff83a086730bb480940f18ee60ab4abd86e2813f000402d8057110e09e4078809f05b600d2101cf2d25663b7204fc0cf01ba056c04f950f2596506a04fc0350366125c04f86eb06724b2c64f802f05160a2429385b90eb62334953806b2bfa3f049cf8203073d0ce65668339216a3ff41a491008673081c19c8256813f19c439c84b125961bbc716802f2c261c4404f44b189620f5403c8d35166912c603b80731a6a3d2224bc03504b22b34a7582630902198c24b812517563ff224bc6eb040e0ce412b8bab259637f46fd961286731bac12c873b07624dac24a802f05160a242dc8751119a0ce224ac8cf086623e2240c6710e72027496586ef005e5892131d27118b906ce7968f6706923b7201ac0352a6232ec4988cc081e3015c443815b03de033c06e8acd036603c401382bd04c510767b1829722c10e860b0803e861719fc32d42bd9cba427a131c8670ff503c60a587fb006a03c457f891b1979052e131814b22ca0cfc8d54263a34249041a1915a8367096496295331c56019c3a8875b036a1cec0168685057e1b9c46188f3086610b40d9934e83df3734331943e82e34584155914c82970d341a3912a81e348f48ad82a11eb9016e02d8000813f18c456a867080b7015c443815b2bfe0134022804b0616213404f832906b60d641ab80f124aa3d94924902900b6458a078c29104f2006c4a980ad109a1fdc3ff80f102961c148599599153e07ba078c29112a61ff43ff87f704f2235c319884d0e0e38bc078959909861e3445381ef0afa198c37585b928e21b342b593d508a6098c69f941702e21a2c526426396a636a46bc8d1b17ee58e446d41719a7e4edc13181711ec6062476e417182e20a5c907923d083a30aa131d16122ca402c78d87910f660ab402a8a3e83df0a443388607007e05847af90232496125c8ae416187a6152c6b9414b82c219c42be86eb0b720e840a541618e7218c40a5c6c10ed643f484f90f902e23c12078c25b0fde12e454187af0ae215d4338409f80ae221c0ad849480af221402b83c1077e254c04f826f1be603c4752924f1fca09e43e287c90522175c92485610aca1cb400a81ee81e3027c02b83c112a60efc442884d04c6058407883c112a6052c668409f80ae055c44282790f9217a425e829080af2214426805704de027c194835b06b20d5c1de89530902496c9278fe5205248fc8b181230142182402c891b057a1d1a240c84d01e2058204fc057013e09ba182c3051f710c967f3834f1f2109be1928fda813f027c1e14161860a3f8204fc057110a027c9278fe502c240a409180410f8a1f24148827b0bae49242b0856526321cb43738c83002e421cb2683d911d64a7c9044161910a493c7f2827905221f143e485d7249215842b293190e5a572c0fa822a813f2214131809f090205841374481909a03c6078829085033ee4091900a81e303c42ec94b71fce3b347c88fb90fb2132204fc88504c649448af8281013e0d3491d802721f50a063fd829705223d84a5b80f084df02c4088867b03ea09e414887c501e22db4396856084c739f40b0c01304f20a443e287c90aca03c6b2085d90baa3f7a02bc26324b609bc8d487dd110a493c7548ea5109a0a0419483bd2af203c48b18057205218247038497052a3d949148045012e167c2d88c0102c21b4a02bc32903060d947b2923f052e015c48d80c481e30ca4442924f109a329c1af9029247e0294304827912361f243a38a7912e203c49378f6485030f0c442924f1d523a9416f80dd0902458c1a18cb90ff61f2414b82951eca)))) (q (q (ReplayFast.packedGroup 6 0x522a03fd59d1185012e025893f12662d4a025d6dd16a1006e329864c801b074447292ec8003363400d872f001a5b1c025826f00020d5c03f80d10cda0384334887d07860b7c5678035014217840c380492b99061e05e819d08662eccab88a5905120a2cab181f5097e004c3a8842681431cbc2e98603197e1c641158b2b01410386033873e81432b3c05e81d5013a3b347b18f671eca3d7c76e80a1007a0cfa068d6c70676221a02ac8f304f1012e006826f00361cbcb638001009601fc02a86690c0217fc44387110e161c642e38233045208ac1e082c7294616642d3805f07361b4a02ac00100360034137804b00fe0344336805481a309bc39786010e3208cc114822b07820b1c0e9809a80ff096c39796f1110a18042ff870b0e32171c64a822b0cf6013c3c28279093e0aec3df8a830e5656b425d90a3090d012e006826f04b6006c00083bf06ba0d641ad804b110e19a402acacf06062ccc0b8404b8e5e5bc444286010bfe1c642e48229045609e402787c907620aec24f95ad04ad00fe01f82b0801b003400d80e1000203641e18363156e21ec4a982c3009600de14c8ace801b006c00686690cf6221a006c01b030e221c2f780e112a6036406f85d300020f0c06881b904e20d5c1b095cd06720b0c16982ed006e01542c4800d142e258c156807e84e3034400d80d9030e037c13880970036221c2f7872f04f21bbc7918acf00ae05c40eb81dd044e1c543878a8711ca2e8a0b8c171057a0a5491340d18036038400080d907862b344a980d101be0aa412c835f06ae0d8413981f507610aa600d80d9013609c616381878036000444280e112a603641e18369069e061c653835704e20ce409383d7159d061e00d80010712038406c83c306d20d3c06f8187057656b413c8acf11d60aa414b914c830f006c070800101b20f0c1a788850a8e034439785fb250a1c4438585c707420d9499d8113030e09e4010806906a10e8607080d912a62b3c1d083d9052e402a1ecc12707af09ec12f83d887430a5c8af43898036038400080d907860da404e834e86d3006c06c80df012e026c01080610356018c1b482bb0d2619fc348827911c623ac56786d31d1a0a5472243698036000444285470e5e17ec388870b0b8e09e41a8c7c50dde25b21a7c001110a006c07089531ece0014176835906b63d7476e941f123618246b58db1127a36aa1a2d24b22ba0d3c811433fa5b61d22192cf611d9a048c76e419d833a495c81383512479080e1018f6685a70b4c924404d809a491c2c58f5e809b160c2c28f628037000400d804d04de0c9456787a909be1fb41ae887b10fa02f4a9d828d16fa10b400e88490e2e535442543258002006c567804d10f621f464c8291064a0a6494b4325a4aa17647f1428185020bfc091831f8532409a17fc2991fc50b1e1818ace8587123c92a426da49a0ab47b0426383ae47fa078d09f053243f2026cab710f621f413c8291159e013426f83630f523164a9d80bd006a0a3496588cf08722df42168013003e01b49ea84c5199603c447886e700ae4f741d081972486254c83a83c1176a0e62078c8ed1afa0bfcadb953f0e850136567827911ae2adc43d887d109a013401a830302a60f0c16f80f111e6098c4348cd304da0a648b3841120a109b679b925884c732dc19f877305320b1c89591632016459c052890f24fa299c53592eb14360b0c85c849322860626215852081e32b3c181804502a609e442680f111f6580c19281f5049e27d4afe40f18786037416f803504f2235c1488cb70ee60c7c078818929d6098c1368345204a192c1a5cc5f124a30ea1a2c33f058e03a41a28c9f0a32026c2438acb0afa45341c4919a868b2e145d3426d8ee609b463a89a30c8e153a0c4c2bd053223b44728c011c8a458c72183dd0da616646be40f1996e0c0ca7585130f2e03c40c4431f806a0cfc16382790a42149420a92cb036a233c39d831f0126026c031960b0dd657f42d9431f996e1dcc18194eb0a261e5c44a81899dba0d04796404d84f22adc43d887d06d20ef41df89532af209c419c818911e60c7c022804c863f0c0ca758263024e19620c4c369156e0ef44a98339077e3724194829104f221ec43e884d063e0b9445c95fd03110c7e194829104f221343c588bb03130f5c02b831f03110cfe1a2900b067e404a1a2c34b068a44aa176cf6505da3cb21a4c3f1080e41ba192cdcd192250fa163d02122b60d048d042bd853205c2138c2c7249d052e1a88345235502f605e82a905563d8a073c47301fa11bc5c640bda44e0ab47a740afa4ae469c1a49026813f3f9c7e183491f2102560a580270579015e6b98aa8809b4034057401b909a000402b8887003609bc026809f05be0f0413c80bd012a039ca87952b00c24b2c3a8875b0136024c2d6847f092d039e01a829104f209c4a75826301ce3d8cb69902681cf235c07388d70ee6533c4d18a490f6a1eec3c8857d09023d9a138c27124ae3a8474f8f63204e0aa41a89227247a10cc608961284e3067415682ab1bb637641388f4f08660a24145802f2c26004c03588cd06161bac2b1419d855a3d9c76e83511eb9039e7f383251d99025614882791786019c96292372596233c39f8751012a198c04d856104e2027625894eb013a098a05ec27911ae00d414880e7017a45848b18fb922ca) (q (ReplayFast.packedGroup 6 0x85c103820f16da207c14889532b3a1f9c0b080c4808700046c6800b0f52010ca95887300b701ec567404384f2002c1b78d8d000221cc3f08033159e01ec030804502a25534a6d88cf29820d92019c3891b1a00cc1e083bf12a60004440800b04f200d4567809f0fce010c02d868f038e08cc40f92cb033a007425790ab2a56536c25c409f85a6027c1ec82eb055a404c0d9814b2a1e10cc0c141cd85de356a0b9c759103d00ce6c68389001600cc0b981cd111e19bc567807b00c2057c6ba8222839b254c6c68389001600043c0887f02d20184aa195c9091a0c74ab584390fce09e440f88eb11de50744ec4173806636341c48acd0016000413c8acf02e6223c03d815f21fa0a9c864417384b233cc3d1887f11d61f247d9816900c2550c6ba842d2c5a2292019cd8d071200040198173111e19b424687e704f20b8c40f41738066254c6c68389159a002c12c80010f461e0443f816902d60184aa1848d063a55ac3f38e1904f2207c3e4941d0af60734a56832480673634566800b04b2000440a8279159e0a4467989fb007e05cc01988f91fe21b9c0b0839b23b105ce0008d8d04f22b34005825919e627ec01f881505222b3c3d1887f1f6605a424d94b702c205cc151922287bb02bc15681b287b302bc1558dce87af37bc72b43a180c21bbc537439b854e491a1c4c00b00021ea46c6887710ea05a4a95836f09190c0e1818ecc86d30a4401f94a902c10bbe17786430c6e352a1aec2e11e59031606291d8867300043c4835d009a0ce21b2c0db01ae207a1aec6bb0d9a53021adc6390c96358a1acc1dd090d0d160bc8c7a867f49347b0858924890c7e37580490b650c0e1758f2c8017002c6c642c780c616ca0b9c1731f9d0a067af92470b1649120b8c9231585058e37388b911e105760d7940e828307d47e640c585c2468a005c00b000221cc43b81408017002c6c64037803a50c2005c2810002002c01b83e5018a0efc56780350606058c0ae909e818b00040b8881500162b3c06283c2852b011c6ba94c7262a007c031830b0e1e1302140c00b028105c60058171028305045674171800200dc3f3830d103e1e241f28883001609e43ae8171077e0a445678741006a326414a85d7068905c60008037061a002c0b89675038e0314567417180160b1a062c03700020f9414080c48017363413c800b000200dc3f3825b10fe1efc4408011159e54b40b8833f06b20c4c40a94b7052258342eb831e86b30004440952d0fce1e0440f87bf0022220443f8acd0b8a096c1ac82550f7e00444408acd0b8a1f9c12d878115061da43e4835b0dce126c45c8c09090d0d6e397887f0f924d442fe8719262e08aa1acc16b19160174994433f8f9200fc3c08acd1506026c0c586ef150e0114023833f102a0a441a8c6470c860d3e6df827a867f21fc5668781103e0c9639796b8863f3f3c1498fb8863b39b417b8dec80170c740058ace863b00043c080370fce2204186881885d31f2404b42db85b6088a0b9d1d90bae476a025c04b02e5036e24680db05d10bbe6a686351ac50ba64a7895285c71e1c2d242d39fc60bac8d34183a3420bac7ee40e3808e0b8a01bcd8d159e038c01b800b05d200d41698183027a0e4c63842e9806e038c01a818305530e4c1ca827a830744d48c5834323c1038e567803707020e0c000800b028221fc0b880e3216204f423d4171a3b60a4c8af4141887644d414c91dc81c700dc071831d0706000440a86330282223a005c2a9001644d20a0c2790f9237343fc803f00163962071c0370706254ca2f82e90152373402280e30cd203c633d888e812b0c640a083c2806f00dc04a8d8d006e2b3c1de83bf0002220c440830302e2326402e886903060a5407881dd201a095c024823904561cbc14885d722ba0a6492342db845607d412b403785b600dc01a40c5863e402a01bc0371b1901663c086612c66555a01bc001110201648058037204d01661df80011106220442682db05020c9419f80c522ca495c02c877305de3e7a062c84d05b60d3c8af91a5249a01643ee87731f3e24ac062434f909a18241a78c4f283e2a7c624864718890d3e3048931128619443a38a7527124c4c3dd8c3322c10cfe57a893d15f10c9642682db18762bb4192915f234a493402c87731f3e24a492887dd01890c963258641186e507461c4281877e00044418881060605c464c834f0c120cfc192828101e2077412b809b250e2d244988b42869f459414c9256867f00044408883193205c418183bf064a0a045928a9f062203c2192c0011102220c0b88303077e0ef402280f1201a07740319579013617dc2d986eb04f10ad62d792fe805700ac57e4033806647748e482b51e7501ee03d8f3b055a47720efc8e904f1014e02981df1e750bb61768324833b02f4219819c80871d443a9804305190cee15e83ae8407080c7b0432f865e3c1219cc279199600fa197c2ad21f9080e76e8f2d1ec6080c7b389bd10b10bfe448861f11110986130851483bf077c8ed42ed85da3f8408f902485db04b40938f9080bf017c54842d3865e306a15ec8e311d20af2161c8e711de0b1415ed2e903150ac6ae08de08553002c298429585fe3ee2139c707268d09c638393a0812b025401a4187830e21020eac6eb199626cc58e4187aa2a24ec4a28c5c81a31bac04d40a19ed6) (ReplayFast.packedGroup 6 0x1a9a1d0c68517010e6ead18a30873333343f1438f8a1a2c7a1c4c6c70c450d961e088e086c70a7c2d0429b84ea0a6a1b0cacd279d0d763218b2086af20a4308433f849e569a19dcb312d1e040c41e92c1005e0e0a197c66f077e0cbcb3d43398c82355a19ac7a9111d05b6278816c865f19bc6d6405384a2500c0298d3a864b19443258d488377122c0dd87e8863f122c23087e8863b13bc270430383e62542176d3f7256223ca16cd28117510b4e231807914e250840e2428189ca254a136c6e104d903ae03a856d01d638f43068d2684db1c940c0854b25f6294a130c1d30c7d09660d68a69089d085e46781ad090a113a02ccbd100b101063938040840f56ec6178334806f086c3a5402385d637a2010c1f50042008c4b3402183ea259c01b8013004201740924203877651f472641ef808e511a0ddc467170d06ce7f68f7f025647e20cec36b06da34ea0b6c5090a0e2eea0abc3fb082243a209fc0b106da464a096c07913e5038677f82ad21a1036e8658fa902563c1a062cf03156a3e9202cc0592a22344a05ecd871e4e2f7a02cce6900b102be7ce83fb1fb102561fd921a80f722ac9df405b8cca2f1a02cc4f71795014e0da8520809b3bcc1fd82d0809703fcb4c40438ab23852020c72911a900c6094812f1d8100460968f8c801738cc62340018002002c00880670082329c1b08043028e54ac018950e808709e4005804100223ebc3d6800106c20254a998d8d11060f9465392cb1996220c567803f017a09b40218433085a10e4026895307822054258964b1bb603da021c30302da0b4a020c00b0022019c62c8041008654cc73e8d8d111e05240f7848d04f2038496586630135010e020800b00220db42468279027a2e2412c8d03008a53f402181ad06764b2a021c13d1712096468194fd2d0e0e8469640418016004403380411cfa016a020c00b0022019c12c800106da0ddc02080a900a609e45678d8d159a01ec3e480590096254c021809d0dde12144da92e480970004008800b06da0ddc0208053159e016413c8d8d00f61f2401f887f119e2b341428259102a3ecc14887f91cb202bc216848511d623bc0258a8b114902be13c81bb09360e6202cc2791b1a01ec3e4803f10fe04fc081927f01b60a443fc8e5912de0bbc55580791ec1014e005801100ce551c02d404b896200cc7af4041801600441b6848c8067027c148402b809a0cfa008c00b000200cc02c801100c200aca95950f1cfa00c63d683cb110609e4965809b063e024a015c2790016004402c952b0f561eb43d480611cfa543c01992cb01364c04375848d092a23e456780351bf200c406b401180b200cc00080110056012c441819d008100ae00880c500b20004057804104c2014ca1e887f005601ec60a40418066004402040af82320046000801102ae03140198059110602bc0cec2ed06320f0a0b9c75102e502be440888329d60e3c1e182df061a080c15680ae82af004402c80330795004606280590066002c0008d8d00220984029943d10fe00ac03d87fa80232b3412c94eb071e00ac3f3959300f61e8c3c08e7d2ada3a4c0088e19003a01ac3a182dd11d2428a062c059006600040ab819d10ee012e02583c7063203120ced4a5033a21d40298040833b01ec49c41578002055c43b8d8c82af055c6c64183927a2ce20b6c58b1f8905860fd84ca82af000443a8acd10e6002c3d487e100b200cc0ea803f02ae0b6479d8e5f23b9055e01f800b04b2000440a8cf31f660a440b181612c960a02062c3cb04c101660058059018a0d7c1ab81571b1a09e40b6941b02b64b2c386870f09960e7a0b6c0c50016055c0308d8d077a254c000888304f20d5c1af805900660f5c0ad809b01261bac02380490b661b3c11193d504ad055e13c800102ae03146c6888300b22b3c136816d0bee16dc026803e82db01640008157018a3634441800b06be2b3c1368339017a0c64019881f2af21d6414792cb08724f5412b832e82af002c062835700b200cc0008d8d11060ef4176895329d60b4c1568302818b031413c40d7887232a2018c0311cd9031602c8033001603140308d8d159e055c0ad930101ad056e03092cb0dde0a3c3a88ddf254e1bf41d040d78002002c062803300b2035c5668d8d091a1f9c5678157111e096404d92e10dd6052c0ad88cf0872530447886fd0da5056e000800b04b200cc0628acd1b1a12343f3809b090e052a0abcea1054e39c20a5c2e3150627ea06bc06106de553496593010919031602c805a813f058401f405984f200046c68acd11021e0400587a3006609643e4805900c2026caa182e9090a0ebc022848d0fce0dac3b4889d102101660008d8d110221fc02980330759010e1ae8f3a8067010c062800110ee002c019815b02a6016404f943d006a0f7456740c5800200cc021805906320f1204fc7a30f0239f444087cf12b201b42da85f72bed0166019804302ae054c1df8187065e0004019804306320efc005836302b6055c02c90fb220212647fe4043813e00040218033287a00ac01a409f84f2010c6c68033013e223c0aa805a813f010c6c68acd000200cc00582590f922b3c04f8283018a145c0228385013210cc06540c5850621fc3c08acd04b205b4ac980d301b2035c10b92f5252a207c342930a813f1f2401f887f0f02550c0b680d901ae))) (q (ReplayFast.packedGroup 6 0x4b7c2628c9f0a420414084868b03d21e540f38225205e340c01682c302fa23c446588b285bf0b7c9c9464d8c9a254a273c2df09cd188e16f86228b8b17144a945938b26254a298c53112a51a7634e89528aab15544a947d1a8c6254a1e0c3c112a50c9e193895286770b7c19d417385be05ca24dc2df09351f3e6fb89528097012c4a942038406254a21dc43b12a51f364fc89528f8f39444a9475f8ebe254a3e1c2df1aa9071e16f81c686cb0d944a947c1acc6254a0ffc2df03fd0d9e16f83668f77222c4a947478e8e254a1ccc2df07311ede16f89e88a0314044a943a5874a254a16bc2df05ad1c5e38b89528f6b41f44a947b39dbe254a119c2df046511de23b89528f4b5b6c4a9469b8d36254a3cfd64d12a51e66b158952819b03344a94797a97e254a3c8d08312a51e3e95489528f0b0b7c945431b8636254a187c30f12a50c6618c895286270c4c4a940dd81ba254a186c30d12a50b2e1658952859f0b3c4a943098612254a164c2c912a5033e067895287870b7c1e14781901a254a1dec3bd12a50eee1dd89528efb0b7c40f47799026254a166c2cd12a51dce0da96508b6306b4242874b1dc216c23b8c4ef132a26a2335d54d0cd51dbe10e960e8edb233c35384508ba72b342e945ef959a17ba2f2cacd0bc91dae5668e308a772b3429d45c5959a17122c4cacd0b11155656685548ed32b3441a410b959a042a080cacd02010cbe566832e840f2b341034763959a3efa101cacd0405016e566805a80872b34021414b959a052a0accacd02b10496566812487632b341d8452f959a14ba3afcacd19e51d665668a828e9f2b343be4749959a38623a3cacd1f651d165668cf68e832b346754737959a340239acacd19b11cae566936a8e4f2b345e441f9959a07e238ccacd2d25032e56680ca8a032b342804717959a3202371cacd25a91b6656694948d872b343e046c1959a4bd235acacd18f11ace5668ed08d532b348d640cd959a0332353cacd14f91a4e56693cc840b2b341024691959a2b0207ccacd01f108b6566822c8d1f2b3453f468b959a26d22b4cacd0ad11a2656692948d0f2b3494e4681959a1da2016cacd005919ee42e88452882211a33bc36b051919ce6ea88bc8cd7551c44442b1959a075c158447188b211c4687466591ea09e2330cacb08b211a42378b828cbb05b4b418be08b7b16f4203841121e9196e60f903707e240e22dec5bd209111ce3c386f481fb11cc07e8c3e85ab2b349b59214848351cc16a824124ed195646c83f119f9194e1dc8f2885c71ae46d2411985c60462327d46d094a4d3a326cacd1bbe3eca273c95309ce517a322cacd0ec2185cb7991ad00fd18ae6f382f71c9d01fe3b0807f2c091896380870f0449160638e8ce517fa1b0c37e8581117d188e1cc89e88c43185c3e5861fa69e0d8206fc0df275617fa30dc8cf0a41182656687d5140a46b20b8c60902e1139610d821109ca254c52188770ce90e8e1d18952801b00342ad46178c1205c45524609954a24f451d4607849e121a300c88304dd0c7623584d3063911ee12d960908f517f68cc89528bf7039468f45f5959a096ca1745f38302379229cc539000113f62918059144513ee27d8bb9194a13f465144fb89f613e4a9c44fb97b213ec5e945d384a2174a2f7c25526de07e22f4cd7d0445179639685691905178633793568bab067ca1245d3903a03e22abd3910aad0c7e23f8545273d06ee18f81ba8b8f064cacf45c584b650ea264cca127ce3de20e6c4c90399170e3ac8dd30ba116f620490388b7706b46e185ba85eb3e8c17a8fa681332a5c22080988017002c57d42d3833e0b4a2ddc1ad12ca11222dad159052647522d8c8cf035a36dc33583ae8b5b1c14b3f45ab973a350c68e8db5134a33ea2d3c8b92145169628a8c248037006c3278b350c8a2d3a1a4c34920d916861fa8f448b3f060425e459b9a5a0a2a2ccc3f92375006e32a801b1b1e191c6ce459783722e5c41045938e5a037410784788a7714ec4fa458b9e72543c899458980ba26d46b745879d8a0b722c2c7371e1255922bfc94707ce15722accaf311f115561ee88bb1a0906fe0cd81be8aa319a46e244bf8dd612fa2a7c8cd0dd61f0a2a3c7210e3e23522a1c18100f2267229fc277198d14ee0c9847f1b724a52183c90311920c1a29ac9131f0d14c602783268a570a2cab696130ea2233433b451791d652a228ad50f2459144e464852a81c3038415382a51e1514261fd920c8a0f0fac4a34503922e4a7c0f584f7803e17d2270c917075d0bf6649929105f9137e03b8ce887830f0425c44af871e270c25744c9ad9e5b5a080c253020214ba262c2531dad07f639d95330d52584a080c1a90e7607f49a7824507d204043ad88a1074112fe4669322897b11bc0398eec89731f24b2b41af9ad224d46b340d58cce12e436781af01a912e60808a051a1912be464850d0e69126e2dd88568933248c689417182e22b1a24bc2770a1a44da247c64118a5120641489b684c31ba413044678e4a164a182c29906090e6e06c839a88c758440a74461959a29da200cacd14f5006e08e801a869310041a4443b920e1fca213c6ed1ca90a6e1c5829a883b1c2c4dd41639196058a20bc13d17110f96242881087bb232c24d43d98bee1fe21ebc63910dd0f2e0da8744878f5bc42aa43c589a6) (q (ReplayFast.packedGroup 6 0x3c41924103835e040c0df83a71ab506fe0d781030c660c5c30b804107520e9c5f441039b1a059c319831701e2185c18b863300de059c0d781bf00820ea418d8be30c6a0b040818169070a0e0c020811d111e550c28e8cd5077d06fe0d781670c6601bc18d83170c2e334c24982ef020618bc0b58169070a0e0c3d68d8d00e21d1c6bc888f2a8609e428e843317ba0f7412a8d6d037e2e2a249cd8d02ce18cc18b80f0835f059c31983170c2e0ea423086370c86124c447849d007e5aac3e481ae893b010449e894316be1f245f344938c86192431b8633092601045f295ef17dd124e32186490c665754af78d4e88c336346928290846b22d412b416782ce20f46c64167862e0e9c0b38235052218dc1db4235846a18dc14842358522010431986170c9624f45a383a917e1059e1d3829102ce358c6d489251b55059e14088230c660c6c18b86170c72170422882ef1af235ec6948b2911fe1ca41d48bdd03e658bc0b380e5046a1ccc355416797ba185c669816902ce01c45c5831d0b0a55940cd846f0d464a0a228c3170c2e01041df892516a60ea45fb43bf8c2e2fe45aa83a981fe11821d3cd251b190c765d6804118750b065f680411ac508be5f480411ab506961dc8e0307f638720d1d05d07f6465a0d0c75b12d5051e01991948083068424e8493045e14940d281a319a6051c0208dcb198209e41608b9f035a0ebc96583e5090a0efc37787c90a050b0618e839318d501064988040834306940d082c10336010436f8cd308d612745448991130e071418e835f854a2b3a0d0c1a3008212742498cd3035a110c13c88cf090a193c4988bf5075e4b2c3ba89fb18d60ef43e284690dfa0d7c3a5821904aa2d840d083a711b90d7e1d7864f090a1bbc46781ad0422064c0c68191098a388c4c6844f0b9a081a160c7350081068e49e8040828f2514020c0411b19029e3548478808312740208cd3014e0c7431640a78082127466980a700ae25f431640a7814e010431640a784f21cb424e8493088606944678cd30c2e066c2358a891322369c4c38acf072600d405388b905ca280401f87c913f61c5c30787470866576a053c6e715d623c40bf87c9028e06f2020c1a504f2127424988cf035a12143278041014e245c3a5821904aa47fc0d0c783122e227437785030b5225aa053c3af04f1010613c8485119e358413c8037090a193c2288693035a233c227836b00c20d7c1bb84830dde185c020821104161a2cade80b90e16342432b91fe808311443498279090a06b424e88cf0c9e229c227835f050a0dac194803703e613bc669861709a21d2c32a88dd04aa11f461083a90fea349448087471172010404089191f362a5495689ef0dfe26a425185410fbe029c0d181a10581120e66986170e221c5405c868b0caa120c7c1469388a21274249822f0a49173622285cd1591114613c864f090a06b446786ef093a13bc249822f19a60f9422883b90d260efc0308743191e3a4467384691bfe303c57a464f890a06b4377864e8d272fd413c849d09261dd21dfc255077d184e2198382806f085401b44f5adea113a250c881259512761cd849d1a8224946a1449d927a24c41cd8d4687a32b3c12f8cd2834b0694634439b99a60a0412f8ace84eb4c2c3c4877c834b1a4c1408cd308ae13440d28307126224946a041a58d260a0466981a51a86273c6e341a5845e105434982810a46334c22b81a509ea13445fa893d1a8e0f440f9877126920e2c4c78991132627c44f18a2b093a128493a842305720cac37c86af04ea33041bf838101ca208c41e86131b61059e12a80910736059a39ac93118451a4e349893d1262334c12f8c6a8d9f24945ce46938d26334c492825f18bd1a4e669825f18b9193e93f81eb842207aa307c3bd0c2e01bcb6287468c13107c2ef816e8b1f293c50e8a4b144a01d468c856d1cca163a1dfc4850e9649fc0c685ba8677199c1df810328a22cc43c780852c421d2c19d45d38d1608922e7c6411052183a2e4c17d005916de0ca867f0d52049403481588b070d84297c6d10c36485208fc8711f26047c7e9404b84a61cdc02542f98dde14ba16bc759061506ee3f6884a828f01e401f40f984a203e410d86170ed6193c221841e81f3185c2e981f50d261cb407982510faa035439d82250c121afc36881b5048603e40a38bfd0956110c30b85d304a21cb40fa82250c12090c3ea869301f219bc0dd41478cde185c35490b30b9e051c22181bb8bbe52b40b241478e5a0a040a3880f037622144ea40f98c2e174c128872d03ea08943048243036a1b4436786bf0faa1aa434980f301aa1cec3c7846102ce0efca56848701f242cc2e7814703761f24ac19324828f5a143be40f997fa02e425582d681e707d412887d50c2e1cec336872f01b24c6c07c86a901e6172405c8bfd096a597a07cc25101b219b407c816f05f207d4128931b0c2e1cd406c80f921e203fca2c8d25038e290a07cc6170e6a07d4128931b28b2036433687d5077e177c3ca81c71102110c8198487051203e4023804f0b0503e630b8735088640cc24381f504a24c6ca2c80d90e7603e40cb812509561a140a385e70b0716dc567803f2962132415685831d9e0bac79847958bbe0efc9f1823304a2036433a40d584a20352270d3191905131627083e685871bbc39d81f50352) (ReplayFast.packedGroup 6 0x25c34580f50f1d04260818cd3036604220f1c44723f106ce108808e835f10cc243414d829a095a0c3d1b129ee46da0b3c79d0f460e0208cc41107f64862082d07107fa4242041ce4102923c52010c1050042020caf882812b4e0fa2041c021020a046443f82812b4e44c463d83e707d20d140ae88a11c76043c33881670dda23c404141678ce25ba413c411980420414081831705021cec1dc95a7226231ec1f48345003e51b40ae88a10abe0df40878279030e33e4567410986ba48741fd9096811f43841fe911c804336340108109021e041439d810300de0c5c30b8779052209e414095a70ebe2b3c08c81670486023c43f87c90f7e33e42bd82c12c96027c4778eb70da5023e08780ff0c2e39046128f150ce2121c04781d70c3d059ead381f5242a4b7c1c086bf090e21cc47c4119ab4e07d4084861706ee551c90a92df045a1afc243855880430414ad48c9f090e041495286d10d7e199408292a51b1a1de435f810319a6008410f872d20f622fc43f855880430414ad5873b03ea4a946c687812c0e1b4435f802102060c6c3fa8617044a16040bf85bf052209e432689fb117234d451c8d3e820b36340d7810f0f0204142e8823902ce046439d8cd3050208641088f832c0e16020d7c31700de059c3bc87810232008439d81030fea185c669828103ea0864108907b1f0621d443f9607070a160411e85bf04f21bcc0a582d7035d059e303831700de14740f181b50ef21e0408c873b0c2e0a040fa833f04a208649ea8109020a17440b3860f0d06234438e84912c0e27640c386eb0ce1061e44788ef13b1059e1bd833c823301bc18b8617023206cc28e81b5085a0e040c3877905ca1a0c451821902cd061e0d9851d062e01bc08c842d07020dfc07f8b370fc2040c9fa8e41030d06ce08c802102060a040d941e3907a2a820d9d6ef0e761fd48988c7b07ce0fa41a281f5049e086400b876111462284245871d13ce28d42df94070d4206be2a382911a7e027c2ee941682331cec037831702320a0463d83e90432007c3ad87612be2228c4f3883d021e0a3c1c14119850214740da88d30e76185c1dc81f504324f54985869f020a174438e88a30d021d1c08c416787020dfc11c87b88283433c7d681212005012e8fc8409239d008618d83170c2e06cc010804b01fe0bc2010c1b3035e0084081831b062e4cec0d4964b0e76185c669851b0a3a050464f816701ca043c08483770e06087c338823b02fa41ec1b0805100e2078c24482ef1c82239ca24940485df31246228c570c1a313a11dc3e918f61d6c45083a10dde09e20d9c021035e0bbc07f81b30a3a0d2a0d9c34f035e0084177828103ea03fc0878671020a1cec081831b062e1fd4669823b07720f241a581b5180e1f2c10c930b0ba21c7447e88a307da005c9ce800503662cf45a98adb077e1d320d9c1b3025610447ce43c9869e06bc01082ef01fe043c338964b02060c5c8f691f91726165c1e4423b835e008417780ff0476569c1a5444787fa470a1e4ccd3088e2d4a11dc1af00420bbc07f964b0636084411d8621078b026c028435d87fa1044839434f835e008417781f5020a042408780ff2c961cecb798ccd0f0e191444d85d10e3a0d2c10c8c0685df00840d7831b062e334c14081f519120d3c128816528060bbc03881991af236446cf8db31736117c4eb434f804206bc1a5c28119a60d3c1778d791b22367c6d98f111735008601086e704f1008618b806f02060a0430b831b0e5a059c0d782c10696147433f873b03ea4c2c6698d7f01f20d3c0108211047a320c23c9607226200545fe85d1107a0e0c15f8747113222e4369848b0c2a41ea010c02115010d2e39681f50e76185c669822d070a09341bf82110d7e06d41a287a91afe1794245887520f50b0633f873b03ea1cb498586170636059c081806f062e03fc0878109020a19c435485d1044a57cc5fe8a850476205c16086e727de1a842b280171c6e334c248907a858319fc641889b0ef2387c3a341af835e36320b3c1f502cd06be16081af069636cc39282811a8235e40fa831719a6371c278835d0a3a0f240da833f0f962e6c0c08c2120c90d761408d411af2185c6698d1b08ae0d745cd818104f20f143af8cf086bb4b340fa873b02060c6c18b86172676327c4a081a9049e1bb41bb8109020a1a2c11281e7205e020c38182e90ebe12fc0ac8c5d141a39021a5d2cd03ea0a0439d810306360c5c30b835d0212041423082ef267606a412786ed0d16020c1bb822503ce40bc3af87c90e0612fc0ac8a0d1c820d2a230c7f505020cfcafc846117160efc6b644618d9e57e402b83bf8e52334c26888b1129a3cca1aec1f5193e3224177c5ab124a334c6948b8b1a1626946b641afa59a1e040fa82810c2e1b9423f81af05de00943a78c9f0c2e09e43af96e88583356c1608d9e85df1cb40fa873b0c2e04942e8821117fa581c57541af8e7607d439686e51afe19fc985810f021204142e881ae858324946d04103820611820d7c7790e7607d430b867f08fe1c645fe872b11364fbc25f874683070d840924167993e093c08481050ba5040e18b863302ce363407881030c8e00fa081c103035e060c0208633062e2d4c49283be8307192c3218182835f040c0d78493037f563c325835c835f059c0818d8d1a4a18cc18b8d5b1646))))) (q (q (q (ReplayFast.packedGroup 6 0xbc43198cd309a2231c148803503e235e46978bdf1b0e1c8450a8307171e0d7468841f1806a18cc45387f509a223fc3948919152a4ab44f7952903e2248c1818d310e96285455541f19a5208c4685874b03e104c60208d83001a18cc194893d008236346668d2500420c5c66984d1177e2fac140872109ba04c45b4846b26822954504853d07262eba098cbbf0dde0d7428f8bcf175e14541c9849717fd00361948d8d1a4a008430b828104f21d7c00681f3041224f40208130841301046c688a71a4a00843fa8cd309a22ef45ea8bf7045e13b4480872912322a6c504820904aa0d745728955179908266c6804117ee34941178729114e1fd42688bd51202246454d8a0900422ef42768cd316ce11ac29e8393063907ce45387f519a613440f98bdd045e34a46bc8cab139e1ca44808d0b12320d741048a9483e7229c30b8cd309a20d3c6ae8cb11a5e2f7c390850503e614946c388c7060e34441ae8257171e285451986430c6e35c46a98d6908fe016a1a7c8a70fea0d7c1ae834f2a910d7e39184eb12460c0c5f0434f8e4613444808919152a4ab41a7835f12462e421afc1f30cba4b8a1aec52507c90c0e45387f509a223fc48c8a9513de1264aa4823199a61344181400d804236346928329050209e409388a70fea334c268865b001a2f741178d291af232ac3948901139e24646858a950e96082695681f1abbe2e2a006c3171b1a23ac44788ed08aa0c6c30b875f199a229c69287810042334c1ae8291006a07c41048057109649ac17e8aab001a00fa0f8c8230c4a1d7c45c8e130e8e07c43d38839061606641db80ef0c6e1644118435d97be0d3e4918be0824f01045eb8126826324c45ff41278082360a091c12902463b2208fc127023d00467c9813100210d2e38086d285370a6c1518abc867f148499d43298652334c0ab8251062e04640108035067b0aa4567432980420a046698525020a05b627d865d02da13b40208bc08233046482f83fd20d504661fd8aa2820b046408242f18cba13ea177d5211259055e0ab959720910b462fc94ce85833bb42088f5a851f06443458a870e810a1e44c8c6e82f3474c8c48343226505269bd86a8825730444784103a682300c2ea40958e72596a025c5f10bc500861d380208007518400140218206185c6c68779012a008443982e510ea2274450804b19a609e4148816311e21bacb25809f21261044932404b812a36343bc861700420b9444e88a30d0620f4439817704f23eac0b186b90dde51643f58ac880430c5c03780950096044c010828107cd044e216842b0701008613c809502263634010812b10fe059c0b1814882cf12942914149812a044c44e8d8d025621fc45088f10dd6592c02586ef051e0084140805900664412095c09502262274010810319a60a040844113809602546c68779004201bc18b86170e8e22cc0b389f7070a183c14387ad0f565bbc243848924ce0fac62a86ef004a05e415f87010e72044c213847908e623c2025c0951b1a04ac025410980b2148c93084112119012e084804b00e23634081861719a61ec443f8279296e1f240a48291007e015c019899d080e48d2025c095079e3634081831719a6042443f82d102560d7c02541498ebe12ea095c7790c2e1bd444e93030dce1932084cd8d012a09e43bc86170ebe23e447986e70de902566c683170c2e334c04a887f0212052409588dd04f22b3c3af89fb11f21b9c1768033054e20cc7ba412b85820c5c6c6809510fe0524095828f9b1a21d4010806f062e053414742c1858207840e781491b1a025443f8875004201bc18b8617050209e43af92cb11e22b3c2918ccd1baa3c546bb8384858302540a48d8d10fe0c5c095428f851e121a0d0c1dd02be095a0a4c149021202546c6877900de0c5c30b82790ebe06820a4c279159e363414886170ebe0a040388109012a21fc43a8021020601bc18b8cd302920e141c18523050a06bc7c189fb0aaa229c01f805708ce0a9c46e4149829258a404d866329c10a3e3098384834309e443f88750dde4b2c4788acf199a0a3c3808c2d08c60684aa0428fa3fe0744377815b0da60e0c30e8a0d0ae205243384243808e5684a56423d9e2a2b3a11cc2ad159d042618b831b00de36343c080950212084443f812b81c22b3a084c20b10ea185caa280bf021219bc3338149295a531c1c283830906076434580b90e161114b114109817e185ca8e814b04f102fe0238d7503ae5682057c687099d0256081831719a608e404a91c307f6419a04accd30636040c11c80af012a025e82083fb21c102560818cd3047241ec6c68109012e2134010832900de00ec04a89a113364b5c4e4812b076602fc15380a3236504ae08e812b04ae07740024095862e334c268892d012a1e4211cc2110212363404b8281199a229c3bc878102060c5c30b888f05ca581c13c88b900ae433c081831b04723fac11dc2a7159d08e66c68317111e20f4105821f04220084081831b0472047409090031b2e1bdc05994e08473363418b888f0416087c108817f02060ca411c93b708a108e642683b504f6272c3c792c7296624b475d40978206334c04b907b045b23ac13c4097959e21cc081831719a6025c8e183f101e2333c8e74097842221cc081806f062e185c15280052a8a03c404b41b38326124204bc047295a) (q (ReplayFast.packedGroup 6 0x29686e83fb2079027e74183f11d2101be2758ee48073231c53240219d020fc47474003828e06246c68781000603e444e8617017e522475a874708e61b9c666809f1a4a0084037831b062e0a043969131253e05b400f80250362170c6e988c1023637fc72d8e0d1be23acc73a80a5024200e41774189800603e444e82812c29061e6ca8e28828f1cec05f8003050207d40bc921527aa086400183b9013e36346928781062e051ca59871d01661f9430c888e81f30a0407c412b8256479a0bcc1b50689051e451890882573f44182913681f3363405f809f00061de46928021062e185c07c82790ebe23cc6cd848511e210bc21686eb0ac22b3c11e8033013629840b6925f22d20a7c8f240f987d2228413c80f1825623ca05fc09f00060084252852108560c5c21e8230813f000c01080bf013e12940c4409f817e363430b809f0e8e000c3bc8d25004201bc18b889d0d0621cc43f8cd304f200d456780f111de109407c84850a2a051c9588057006622c40bc839303e247920bccd111b0e09dc2869168828f2274ad640f984f223bc22a889d090e10bc21683e101f2138495840f984f2334ca548057006622c407c91e522720d348f840f999a60aa41c98a61155634bc6bc8d8717be06045bc40bf8006363430b809f0e8e22744508d25004201bc18b827913f60f746b082ed017e00d45678033018248bc8e6832d233903060608cd2817f09e46c68d250c2e027c3a383dd000622844fd82ed113a3584439802100de0c5c66984a50a4210f401a8acf006602fc060c46908de2aaa05fd151052605e204fc26b1b1900ee0e581db057d00360da851908a5000e05f803b00061ec40068d8d1a4a0c5c30b8cd304f20a443af8d9b11e25744375809f01f102fe11d800280db52b4a638a90807700ec567406b836622fa01dcd8d028e0034692938d199a000c3d8802100de0c6c18b82a7053200ec89c8c251e2a30b48948fb50102075c02380a3090e2a4c05f80931c820474060403b854e00ec040800f0a2a1c343878433099e365473a403b9bae537403581de800700346c6802100de0c5c001803b159e061c666806d1bae01ac0ef88331eae0a8c7a141df8c2e011ca95875b27f2536c326406d80da0204007418799a6061c0f183fd240e3a2474391c5001e0a940ed81df1e95078e75e91fd23723afc152800f1f0a07640efc04700c2536c248418787e2102490f41478c2e1d7c143406b8c2e01ac06182bf0e8622643a340c3803e004c34a88bf0dde065a040c8ed0d2a22fa036c73b0e1a1c3cab884cf1b2a3aca01dc00d1b1a1de4692878100420c5c30b887f0f461d1c56786830f46185c145828d258a1d24009801d003e01b40db803b271a02046eb81df1831020630b88eb199e1b64248403ba14622947e08211254a149422681db11de1242001c08100062b3c0618d8d10e618cc0068d2500420c6c18b8cd305260a8c01d8e1701e200d4154821102de05ac02e8d7480774e3431980f1199e454401d8fb6818736344398633001a1de4692831719a62b3c0618147271a470407883f1199e47320a3ccd301e24c6407cd1f307fa4702061cd8d10e618cc692831b062e152406180f106d209e2061c63301e2333c54c803b8bae0a42001c081001a3634692806f06360c5c6698003238a3f548c783fd07e247f48e8938d23de1dfc2eb8905062e3634692938d23de0c6c7ea806f231e028c73c8e770c2e3c540eb8491090e1d7c4768a931aea15f45474003810200346c68d2500de0c6c18b861719a603e47248e4b22923eec89783fd07e200ec09780a322fe45549c691710efe175c00180c31e2a25a40eb92cf0922121c2a6875f11da2a4c2be8d7481f302040068d8d0ef23494426806f19a60a4c07c812f0006051c19583b31396271c96392eb05a1051e8cb83fd030d000e09785d7000612a207cc29300de0c6c7e3832b028d02060408d8d004201bc18b8cd310fe21cc0f182f1228e44b48bb83fd07e20cc48bc80f922a50bc61498ace83c7334c0f191c3227646348fb83f10686473c07cc8eb197102066c6802100de0c5c04091f5227a463c43a91fb068600d2040cd8d00de03e41498081028f00843fd40f99b1a00840379175225e21d48be8331006902061958337236621d48da400d801a0ca46c680f92de61d6c30b82790ebe3494010806f062e334c01a808111ba27ec0a38acf006a0aa43ea828c828f334c46e8147159e0fc41498abc81030c5c03780211b1a1e046928329199a003413c86170ebe03e4b79875b0502015c01a829111ae213418d8cd311d623b4178823d01020be4181904b1f320c1483443038606415c8298f95054e24b42a58d6486070cac7cb830503450be602b80350e76334c1fd8181028e3cbc425888f0cde167436981a9036a2aac1ea8521045e0e5c8df414780664fdc0a3914506564702178c73b11da003a118cc25159d03e613c800d269e1cec1948ccd1b1a1de46928781062e185c45c87470f7e03e40d482f905ae12fc3d3857528a903e618b8d8d0f0234943bc8329199a003413c861711721d1c07c86e7090e1932117c1f103e6082668884991a1507ce27f850d1a6107c62798c6881f31efc373873b0c2e06d43b982d71ba61e9c44780f90ce104c60fa8e12801b09e46c6800d0652349401086170ebe04c414081f30a4a) (ReplayFast.packedGroup 6 0x16401284430006334c23e842f020a527c0ee8426804b0fa4412913118f61d543b081dd08fa00941de903f05ba21e4008412b8dde069c095821b006e363422180dd02fa07a41f4913118f64aec3aa8761003e0ba41de417d834e04ac10d80371b1a110c0a180cf01ba000c567820d26761bbc30b8cd3085e0414ae088e511d600b4448817d035619c4ae28563012a00cc75741a7a67605b402c87751b1904ae99d8041088636340018127034e11f481f83210256596401a412b800611f442688d706de04ac56782a7087d0c8681f8879023d069e99d88b682fb000c4488669019e083409080030c2e086c06e80cf044208346dc802d0cd61a140d3817d185a0c8438e445f9e9201cc7d8445d91723bf222bc52502da036a228d03d08224432223c42b2d1910fe8b5829323cd10f6312843f087a003a222c2f705c23e5a220d137054e45aa21fc7010e06003a21ec715044910ee108931528b22b42021c1b50e76185c77e81950616086c021435b831e3bf2053c35b1ab5010e39681b50f6a010c9478577014d0aae15594b084eb179c13a4007800e0b720aec01f2b4e51ec0ae4431911a40fc0b5409f8e76548c291809e885f0164291803883cb09540c881e4879b095439681f90dd22a5c944437b99a6086c10a865a865f1cbcb548602865b01a4a25861d0af507a60f481ad0689094e12993de8397334c0b68525144506c677c8f4d08223baa055c0ab1dc611f201ec03d0eee176c96e40a9885653d2041c71f0dae040c5c74081816202a45bf407d9b1a23ac448888929220df41ba837b00fa23ac444837b06ea2dfc022823c80fb2b3c3198b7f047a020c05495b080d71c9c0ae406184be0cb201dc7110dfa3334b66402380d623ac4728081043608441e6802303ae193c0e5823d033a2b3c0178b7f1baa33343694023879a082c10d821f00d623ac01d852900c22dfc001878708860bac3e1930b00460bc2030c06b079a23ac0308373094e10fc03e4061a57e01ac10d820b079a00ec02380610422011c4728617090e114c0d882c5298e0cbc6c640618c2e35140308487012606bc142842d015e0dbc18e8d8c815f2dfc0018787015e110a01dc3cd0416084410d821f00d623ac21784431b1a08f40ce82eb16fe002498587870efa008e01d8023111e12ac025419d833a0db41dfc1651502010613d8041077d10be1e6821b00d623ac001842f16fe0dbc03e442f879a01ac213c8eb04790f3612f8d8c87031a9c22941138c2e151455c403b8006139422140238c2e008c41d813d015d008e12f86170702008c2678687050a00ec243402382265102004c00905c2008a1e1c3c304be0f3210bc1ad25961214377854f0f46140c10b4405881a0fd490c43f3884e10141f991bc884f16648e4425b84b622ba180c3011fa510966ef8680883b1cb40098195044d0f56ad681931e4614ec2f442278446089ca3f868881d72e9c5b78c35186e03ac61c400b80160f5459d80731729106e1a48cd287ab002c719807907a9106635e86bb2ba510262968000880f09042838cd287e30fc489782971e690fc615682991e250a7e14f916b052e3db214fc2ad053d0fb615682991e490fae6a089311a8d073644288f2800b073400243e787ce11a4236845718510f9e2388c3f08ba309a0f5c6d103d64f22002c09b02820012192c3252b210f8e37395ad03090f86b5686512da90ef630b8759090a03c216cc1811625097e6698acf04be0ef20bcc24d05b205e21e4c3c907ea102c70443d387a6354c26a8d2287a713642698d32879339fc1fd8e0a84d709ac26c8ae2877f0ecc57443b58dce04942c185b6876709ec4988cae874f1fb44444399819e00b21cbc7150e261a0c34284cb099a14641f543859d72383c1ff8e8485d718ac17582e11bd50c0618091da848309040bb894719a50dfe231874486ef41d4669436982ae334a1b2c8ef0da610bc1a242418aba334a119c23303fe00a43c2824084d709ac65a8ae686bf017c049434f8836106219bc4db19a50cd6300848c86631bbc6ef432d85ca22220e3c0b1038d0cae375855a865319a40f8431d8cde2742077c5c10c6e13e407780f9046e2dec35893c280871dec33f86e52bc6374c46880430d863cba18dc53700010c5e0a18592860f24843b640df8e5e037a181c75300fd0be631e84de85a71b8416941f389e607ca17ac63511590bc6311800285df0e64001412f914604ba176c78108750b4639685c684bb1edc00142538862510a0f3c25501160214344822704520634360413d84ba227434041018dc61a3c3b281a904a648543b4842b254a079c09e8223094a040214ac1d705290afe12a87628547149c9d742a18c2e07d459394590249006600a8019002e155a14fc2991e3905262a98149088109ae08e826b07a50a1e04d811715c6050476a426b996a558211dc365013507c60a18d5083c71e8c19a41419cc62b5a097c4c31ccd04a632c89110a69048e02e85f4823f050408f8f8b025e3fe208fc1292c8d00c603b8b1880230044002812300623b62008c11f0021077e0738474836706cc17b82f483670bd418090c8831302c412d85f50d4e0f8a0a3cefb05263bfa090c891083a2222018c871006103f6108820b036a569c1228c9516c62b22073c0e701f903e69568a4b132628ac39e86a526b902fe150829f1e79))) (q (ReplayFast.packedGroup 6 0x40a07ec61707ba1b9c21240c78912006c24340a5832e031c0278ad481171b343ac878b15a9013600d8184804309e41f1827905021b9c0b1801b1b1a000c33f861711761c5c01a80210a4208bc0378acf004a121c026827716d501be63482088043000c6c6861704f2058c45d871705021cb4373801b0cfe233c56788f9009a003c0108435036a06dc0b6829f1b120f0454e404d959e09e4140872d0dce006c6c6873b1b2a1494759806f054e0a6454b8e751c8e177c6f1402184f21b9c46788f90e5a058c6c68acf0006185c45d87170502006c33f86d30e86022c02688890bbe0c2418a8d8900422bfa045c1f51ede149407b402187e200d46698343068e029414f852508560084045869704e20a4407e83ed055a176c78f40fda2e2176c8bd40a59d8e0ab47dd4021836a07d46698021071208449ea842b07e20d0c045404d8f4e15a2021cd8d0886029402188cf11e2334c3e287c901fa10ac219804d0e061c4408c856100660e1208cc7c9003603ccb2f809b023101369a7851d119e23c43e487c50006010c0da81f50e76006c369856b0306014c122809b042a01343da89d90026159c2ff8119910a0462026c7b10ac2013401f829106a2334c02b8035159e00fc0198291055216348f983ff2381046666981b10232055c14e8ace809b026c442804c8307233c39d81b50da623c43e487c5254e000c0218617003608fc313832d00d2336c44689d90ac2177c18a83c5021503f646788f10f8a4a9c2218003036a07d439d8617049a03f422992c518b20a0c256810f07b6276207ec1b514c2233c47887c903ea091c188824d0f8a4a9c22180a500861cec1dc8365085a0cb403489d90f6a1584026ccd3159e00fc019829106a2013414b916e814b110c0da87cb08563634047c003043e086c02188cf11e2006c66987c9011e1a143888197009e180c0198e8507fa3ae2047c01b00864c5446788f10f924a9c0da8211254a1cec66986d313b20cb43da80d5011e015c1488acf007e06fc56c864308be38e2021c8cf11e206d439d86170cfe52a41ad8efd014a0c2c07e9449009e4a841088443008615ec00e83b482570f9c6618c1d08ca335a082cb7f06de223207ac89d11d6106a065c3a704c903062fe86a9044d02ce11181f7045102ae0d28cd2814b19fc37383e3169a52a2040c6e705e500de1cd8442804b030456740218712091200dc01b004232340d684852596233c08286ef0c2e193c1e68f230b52012428195cd09e90086082801b073644c200dcd8d00360f440018037020a008447580810f9e097c23e888906e60092040c3d1050202ac010848519a6147c2758acf010202cc0ee80a48167041447584850dde0a7c037852a8103075c04040ab87a200842428281067d025e546827a80370f4401b82150156185c669821b041a037406781432b8200b46dc86790036025a055c0ab07a20c540018037020a0084475848511120a042918024815708541e886ef0c2e086c40d80dd019e327c9a781830b11025631282251c261c0c21080951481022e78b83fb20ae0ab4773403787361bbc30b80ab0ed2041401088eb090a235c2218255083e00dc02c80b3087a032c045808501221acc0fc93651b1a2b3c019884d0bbe11047f4830524bd032e02c81e8816f199c6c640b38042041412a84430006107c1dd80b300fa0592059c3bb0c2e022c04283a30d120b2415840ab820a008437786170046075c080839b01031214275851f020a23ac377806f0a5607a2037ceb30472377201bc6170a42148c011876880430e6c01b86ef04aa302c30b8101079a334c037842f013e0164291821f0d1600846c681050886000c2ef898d015501be01b81e50c2e1bbc12a8c0b0d12040406588cf0b624b2c1f2874b035a0d742278ddf06761a2c12f80f50cee02e40b587110e16096201bc1050dde363401b825f07860a0404082110322087c105818d03262634037873b2676327c0d493bd0a5e160429080b3040d01be01b83c3050202041088d8d04be334c1ae852500dd020601b83c30502363412f86ef19a61d941ae842e806f1bbc6c68ddf19a602043b288dd008202dc21788cf07ca06b401b835d089e0a0c33b8b7f0caa000a05bc281073a2b3a040c6ef1b1a377c08286170422064410d821f041602dc0f593bd03da1d048ff80410d9618ec540808101660bc4177887f0d6a597a05bcd8d034e02dc364821713f62caa05bc10503260a044c68003043611f40e4818d0416087c0c882110c2e16043888c95016e0af40c192cb1112148c09541a78392064c10d8191034e0724105821f03221bbc6c68ddf020a110c25384b507ca550410b85810e220af411842179c7e2b3a0d3c1050dde00245bf82eb0f0e0af42ac415782ae10441fd914a82af41641fe904c820b0e6c1d786ef0886000c10b810507d220941dc834518f61d543b088cb003e005c1de815725763634174841f0bbe18945bf84310cce27620abc3af042e04141f487550ec220941de8cd303ba093c12a816700b201046c68acf0f9200fc03b81a71de1041610b83af19a6055c127810482af334c10b8156820b01642918104842f087c10884c5075e185c66982c309f907a614f8ace834f10447b8417d854a0a4c78e4025804a233c1d78775090a085c327952b2c39009622180030256084410a933b0082) (q (ReplayFast.packedGroup 6 0xc04d803982ae0eb41488025159e01cc7ac8f530bb63b2a00bc08b01d636341e885df0502006c669803922624a7c467801f002e27ec04993652b3a055c1d68acf0b3e015a01cc25f07a2177c140801b007227ec04d81268073334c467861b00de00d40f98038811703ac6c6825f07a2177c14083150036000c30b872f2d8e022c06f8cdb016a053404d86690a9e27ec46583c6829b0f442ef801b024f334c0ab83ad004a2b3c03984bd07f63d1205ac2810036005444e929f016a316c6c28157075a00945678035235e01cc78c8f2b06823b6a06fc3d101d63634045872f0bbe0c5400d8cd304ae08940bd865a8117177c18a801b0006037c09389fb0f92154430b824901c6022a093c01b0bbe084418a80030e5e5b1c12f8127050d037e108820b062a000c39796c704be177c140801b0c2e0104297945908761afc39588f9110a037a020c28100061a5c417804081d700541e8800308fa006c66982810746050c10a814d0d721cec364873911f236340ab83ad02a61ec471189fb08d603ac1f081b6829b00541e8800308fa0a040a982492c0e05320a9c21b028656746be8d8d0f9200820a6c3d1002a000c23e820d04421604067814306f61bd43c181211b19051e00a8674825b334c03a83e10c7a194423593c71b51041600d827881e70784476849081a3054c1e140b5913a084405a8281049e4a7c00f8017012502d612b82190036143c45f404d803603440264015806e0a0400a4095836a485202ac8cf0c09010630b8211032a063c1da40159b1a005413c4007816a001a011cf8907f63e3a00ac01b0046325401b80150e7607d402086e700422ff43e287ef01fa581c02184868083005400d8023012a1adc0208037012a1bac01f8cd30036055c02b818100460c24567802500f203cc02a87bf11de0b04830952b0526413a02ac0950dd6005401b802300aa14840da801b00060c24444889111e62df44ab92ff047903ce01b8003061223b44748c251dda54344444095802a00dc01180550a4206d430d873b00360c2404a824901e6482c16e849500a658a411e40f38f8a23ac37a8cfe812b010c47a4055802a07d439d8023006a006c64a8cd3012a015411781b5049a48549058b63043209243298ce500863e0a02ac0230036005404a8cd3006e055c02b8181000601541e080f314c200cc35f86d11562041204ac7cb0d8a010202ac023006e00d4184833d20c901060fa873b0129005600d803702ae008c64a830f0612334c292816d00aa015c0c080150082095c06d81871c4e40f40f78ac90566072a00accd3003600dc0ab805500ae0604011816d0a4a3254001830f06120f049f18033020a15842b180150f310416757908b1d62082c04ac21f28b2161a02ac037004605b4292801b02ae325400183090cfe1b9c01087bf0f922b3c012803f00f201549f180951e7a37747a8800f02f90256a9594b70a2e332202ac037061e0c2402082570136115a011c037061e0c2430b82c900aa008c04a867f2b5a09e477e835b29521b9c10886a9032a0ed401088e70f921f14243931905061ed45678105077e43c404d410581f601746e88322812b09e40118055006e000c1848095020a07d40218c8911de2d92082c01b00aa115409687c9020a051c1b88198820b04b43e487b1003600dc001830f061212b40df8104828f04b43e487b1003600dc0018309033a22341c38633029a2b3c0ab803f036e01e411d8146833b04b43e4801b00aa115481f8199806e0c3c1848cd302ae2b3c02b803f030201e49e58291047650d412b8146825b008c00d805508aa00dc001830919a62224026836f0dd62b3c78a807104760a440ab8057162200fa04ac01b090e0152011c055006e000c184812d111222440ce88bf0036121c45f88e500360dbc1b98023114e115401b82c900060c3c184861719a602541c08453033206d45678f1500e20684024832f02ae015c14881810db6070c4ad8a3d1e65025645f88ed11ca0dbc81f8023006e0c3c184817b267e32245678f15034202520cec037004204b61168055806e0b2c001830f061206940d38055025a1ec413c87bf0f921f1465688e9003603f437a86fd02ae00fc567802500f207242568105117a18cc22681b7036a06720e4ccc90892337402c9467013504b601b8003061222241b7823080ab01540d380370596000c18783090c2e1ec413c87c90f8a006c3ac88f5255612ec09695d7095a04149ea81bf8c662b3c0ce81b799a6055c01f80570a860a420cec36f006e0c3c184823b0f76095c0ce412d806e0c3c1848cd30cc2055c01f8acf00ae01bc03c8181033e04b4148823b05823374108819c834f00dc16580030612185c1b8837306d6222444682790f921f143ac80fd036e4aac0d38acf006e09e400d830919a6055c01f802500f2337415a81ef0b7906de01b82cb0612000c1b9888904f21f1407e801b111a18cc3e487b106d60dc44538acf02ae00fc01281b700f20ad466e41b782ae00fc567805700f2119c66e82910f9a026a0d3c03704f2006c1848cd3089e148c9528211056a237414d8ace834b00dc165800306121cec36586c9034a0dcc1b585231112113c13c87bf0f8a04f417141a58d921b2c35c8cd304f20b8c47c8ddf0f0604f4226809e8307334c00d80570302055e555811998fa308a081c71f0dae) (ReplayFast.packedGroup 6 0x34f41e984d909a607e469b40cb8f02032a0d2c6830eb619cc78a4029a8da07fc1198a07005208040d2420d89ae1cb43cf820b89b2134c1f541eb84c64c5a052c685077207ac55c80a4841305d405240d78ade1ce4636883f0f5e0db406b86312c66121c0bd824f0469081e383871b00b907e617e840f118900e600089bf13821ef44f1842908460fdc95c867d122a35e2015c03915f1000e001802a83ef000c19a40f5800603d2065c0030195030600180c08167000c05941f3800610720f7c003081107b600183f283d7000c1e441e98006101a0f3c00304810796001830083c3000c1cb41cd80060dda0e5c00307a90726001831a8387000c5824129800604a20dfc00303cd06de00182a28143000c05041b3800606ca0d8c0030f2d05860018160834f000c2fe41a58006126a0d1c0030f49067600184768333000c29c418780060b6a0c1c0030bdd05f6001847a82f7000c2d6417380060b420b6c0030afd059e001853082a7000c3e8414d80060c9a0a3c003052904f6001839e8263000c13f412d80061f02093c00329150496001885c8243000c430411580063e82082c003141503f6001870881d7000c28040df80062862068c0030ab9031e00187b2817b000c69540b5800658b2057c003069102ae0018c8a8147000cacf409980062772049c0030d21023e001848c8103000c68b407f8006130203ec00304dd017e00188ae80bb000c114404f800608aa026c0030445012e001804b0a1241fa025c40b28c9010e00184890cf50106001867a807b000c0fa87c08073123c62e40378006088c114870314c50096001825b111a2224361867080430174b14811480371e0c09e4019864a09ea00bcc771b2100060018000802b013c15d400999ea000e06f8279003600240128017002a334c1e88003050236340ab803d16fe08341108143019e02ac00c88eb0042048402b898d0302381438e401984f2006c00c83d1002a000c01e8b7f02860a440ab82810012009400b845519a6134477e803700ae0f3c01c86db03021c942289045206a104c4878533017900661e88015000600f45bf80cf01ba0a0413c8009002e185c16a8125003200dc21580c68033006400b88eb00fa08f42198520807b0f446c6884d075a09e400d81570502235c00480250032005c669831504be031c56780730096025409881af0856015c0d8818111d63b0c77383051de900de004802506d100260048041004a00646698215049e00dc021815700ae060456780731d85002600480030082005c012801908aa00546698037049e055c56780730086015c0c082d9278e3ba477b89850fb6028c01e87bd009a1b6c392868c809b1e8496c90b68087005c0048279004a3bf44758020806f09441d640098012010412883c28013010400b81f50e76009400c80150c2e00dc10a8b7f001209e46c6821903064c2c77e959d08ba57cc17888eb0d0217b40f1823c806f009400a8215006d010613c801b01be095a01bc44520b5009601280370005009608282110436005433a802504f2005c00a821b16fe087c10880190502055c6c687c704be5b1c1d680c7159e01cc02581b508761b9c0208042809700640264025802a086c5bf82110032009414081571b1a097c2ef8acf075a01cc025804d8a4a05b4783404b802e00946c680c7050209e410880950856012c4ae88ef011d012e00b801504362dfc0128d8d018e084404a8433036a177c1d68157159e01cc12f82790032008421d832b0522006458a80331da60a6478f40258422086c0a34023808e020200cc39b0032005422180248033005c00c81d7002a084410d802304f201344ae80b480470f0c521401984f2005c00c80eb11d6006c453807108aa334c0118143004200ee0ab829100ae06049c78f32804700640498215002a38d400c802301260834110821501d6005430b87870bd617dc221830312d61d6caba86b48047005c00c8093044203ac47588ed0c2e008c3c3825d05be05cc6c6837f00fd008e00c8093042a034200cc0eb002e23ac47288ed0036229c0118037000600840258d8d0e5e177c11d803b0cd2006434e870b06bd012e00d8cd30042055c6c68acf0522015c79985df147a0eb44ad82d8804703ac00a8b7f00060bac178801516fe000c17580eb0f0e333400b88eb11ae1cbc02f879309ce363417788d903f612ac42682750896012c559896b111e060c3ad884b06fa0de4011905a80bf00545bf8003088600545bf800301d6333400b88ed11ca0bac02f87870c2e07ec1778099027a02ba04cc72f01d6005c476801b0eb6026446140eb84f2037c026c01b013609f402640df802a00dc012c0030049034600a8e348127034418a4039802e10ac0b3402399a600e417b80228073005466982e1034609a41fd82f706c63e5200bc01507a2000c00b80258746177c6c640178072005c1e88003002a050c23e8143000600546698d8d04f22b3c1d687b5003623cc0e6802502ae1f143e4887b04e601cc04d803f10163d6c7ac8f550ca203f4487812d1b6500e600b83d10006334c6c68279159e0eb400d88f3004a055c3e287c900e6026c160821b263200e2045c2ab0115005e00b8278811752c41568830802f0f4400d80eb1b1a177c0458017271a024c67187c9016b008407140938116005c9c680eb07a236342ef83150036)))) (q (q (ReplayFast.packedGroup 6 0x334c02e825702f21cfc64b92850021002e0029315001a1d44146878303f6038c051805d001623940458ace81470014006878b01c6334c3978213017227ac2438ce3006500360718249000a4c54669861711861bd43ac875b051a028c397821328a602b400680b9815602be64b8010815b121c05440ab842e0002054c12519a5028e30b875903f60174005ccd304ae003424380010cc227ec2d0800b028224c426c845f18b9027e0168205019a0b3405c40978e021cec12b805c804f43bc9188027203d022627c9410810300146c640618e5e02ac06c866d2d3901460c880d30099013e64f8bb70146041c345403b81ba0e62018cc311a7235041738d36800b0f4412f861700760014692875f0f021de4018804f0dd6052c2ad88f10dfa01842438051271a17842dc92e70d8e1d1c0b1889b28b217443b7808f047a2b3c0d7836d2022095c070405184be08f4567842d050610e46ea86d300a20374067820080a3097c04782c906de0804447859500a1018630b80050ebe00c4027803b0f02052c3bc8d2504be4b2c37588f10dfa185c11e8acf005e06946ea88c3116a072a027c031000a1de430b875f0076097c02782e502c60184692806a809f097c30b803b000a34943af8031009e01840b1806b8022334a030d2cb0dde0694567404f800a1de430b80610dfa00c43af8d250076097c3a388c30e5a1b9c47c806b07b2127c0a6804d009e004c38780812596073cb11823c8103185c03080050ef2230c373825f0ebe00c43a388f90076121c142823c80d71b9c39686172b3a3c8c24382850f5e15e406086a9041e0b24047406199a6185c0028d250ebe00c44788d9b0dde0042018c0050ef2349430b87c90f7e1d1c01886e71172320c98c948e806300143e48d2519a60044002887f0f92349401d825f19a6017c5678001007e0a44018827b076613645b0405f883e09540b74033959e055c01f803300f211bc7a94011959e055c237804a800b097c30b803b000a04c443682c900220b2c3df87c50d02017c47583dd19a602f407a841f01ba083c0cb806b0055017e30b80bd11d623a406e80f5041e1d02002c0050023097c444803b0021012e0ab803f00f2074a008c05f06de08f2002c0050c2e097c3e487c510f204c4165886d0eb203440088061021e012a030c25f0262185c3e282cb0eb21efc340868319a6001443c80d110da00441b683710f92012c39c810d0c3a02f406e85f50312079c02c8365080a0002025c671028602f2008c25f19a6012c0308011075e01642918001070e19ac55d840480230184243825700220202030cc9f03ea3224243404b9ac200ac0fa8c8902d900ae12b8120802302a4b4640058076185c12f8cd311220bec44687c90f8a04c441b883d06ea1d640088005083e05a2002c13106e60dd4164886d06de185c02588ef017a03740a193b1295208640028c0500b2000420284c518f604241d08dd1005500160028d9902ae015c01f826d0521012e48e816c8023097c446889102620dcc1ba82c910da185c1b7883705f600ec66988eb0036112402580590752086400080dd0022025a025c44919a62b3c0378459199100ee30b825f19a600ec0258891111a1f243e28131106e0b944368373017a1d643418045083e050c9d8818b013613dc7918c0518f6027c09e88eb1d15012e01d825f00c21bbc02595ad075e4a9c044888911e620dc0e183bd0286053c3c640898dde097c66986170f921f1409882cb10da02f40b687590d0205540a18bb103a21a0c338806319dd012e030803b04be04c405e886d008a05540a1804b0f921f1447186710dfa1ce40c5404b84be02f40aa80ad19a6185c44492cb05fe20f41b99131193e19c402c80890d16012a030c03b04be334c30b80f10f920f0437585a3111258a403080e3030a04c405e83752602011400f8617026221b41b9929f043202bc0d0809880c3058ca5488bb00c103c604d80d1883e02f201dc7810c2e1d7c068887f007623e437381448077034443a887f0ef2185c3af8d2500761d1c07896f311da1cb4231896b1e46090c24382832c6903c6953841901e100ee068887510fe1de43c086170ebe097c0b1803b04c6070c0e883bd0626011406784732a8a080201dc87f02c6115430b875f1a4a01c466981cd0dd623c4453803a839b4bfc04d81eb083e0132068c7790f02185c3af8d2500e2334c0ee80d110e60b949658163028a11540e688f121461bac00083d303a7055c1488b1100ad073622a8163114e01c401d414591e611cc10d40d18f02185c3af8d2504be223c3e487bf296e1d1c0688485075e06b400d80f5089e06340c881d304062caa068c7c904be026c20f80d111d652a498b804d039a051422340d18f92334c1ee931701ea03420eec7810c2e1d7c12f8cd303ba223c3e487bf2a861d1c341821f011e21b41648221090e05b4474801b01ea027c03642218d061efc66986170dde070c6b0801b01ea027c0e9828e843f0c4c6e6838283bb1de43c086170ebe334c43982e501e2058c239821b090e075c0ee80988437334c30b814b03d602ba10cc1f50761080634485c883ff07fc100409784f608042698096842f045c13583f51ff500aea7484d90055029e053864b0671085610883f508160a648719441208508461fa840b213a5104818420189b24fa20ffc4d909a6) (q (ReplayFast.packedGroup 6 0x12c4783842b07ea3c0200ccd8d0002334c26b85df008609e43e486eb0ab609e401580011b1a334c26b8041090a002c45380190d2e00ca021c279005600046c68cd309ae0104242809b01c6002c34b80188083233c0e481991b1a431c7118e2113f6177c01f8acf075a01dc781809b0316011c3a54037813210ac205903c805f431c865842b07ea4312015c0011b1a334c0f78199006e097c017802b159e00d413b8c68806f103420583f521ae40d4a2090c4805f334c0208043005e121c00286ef051254cc14581ab26d22334125402b842210348564023959e002401140299b3e2e6c6c68cd31b66004416c800b130a229c3de8f3280470eb40008d8d19a62b3c26c8b9b00e6001401a8dc703f6135c0f78199012e004c4c18989255a277c4bc808914e2366403792810a3203940998d1f003a36cc00a81810362423c2ec8d9e803b14640da867f0e5a1b9c07b83cb025e01f2009c001075a2c4c16c817f041a015a004c3ad0002363466984d9173601cc002803509ae066430b80bb01ba050c6cf8009027604cc31980170c7203940749585001636a46cc877b192e15bc20095fd0f160b5a004c3ad000225dc4c3840b1625001e103817b001207d439d8bfd1b1a01340038047011e0a840918727031a004c00a8278801300340268007008e00240478cd3024605dc0924009811e00746c6816b0cde06cc006804d000e011c0be817b017a00243bc8023010a06fc0c6819303b21a2c04f87030ab20b2429280c90b761692011c0471a8a08c200ec1b319a6023c1d68d8d001a01340038047040e05f40bd8121023e049409382cd074a05dc25b872d005a065c07580630ce218c456788791a29003600381c3009a011c0be808f090e124408288cf0046051c0068025010e00742fa80b102ea05dc51a94ff027e0dc41c0402586be1c3c04b401d83860414026804702fa05ac043859d0b5e024c104834b01650036082808f009a001c023873b012a27acad3835f001a014a003c17d009a028c00e873b03ea017408a8703000e023c05880290912121c0c6819103b64cec34583610216003435680131196233416781bb0b8a009408083ac804b04746c68779004900a6047801d014602544f5800c803b001c01480a302fa013404780b1003a0434345808109210076051808f00520134009801d02a6049c3969315026e02dc0b74029814601340038029005603f40508177036621b4ac4801d01bd00ae01481270e5a001c051804d011e02c41b8811b003a4c52014c029000e028c24881b30102054a014c007014605f4026818d0322007404783711a420eb406d805924fe09e200ec0a3009a06340c8808f0bea01a40098153024e07ec380803704a6028421b8f7b0911001e051808f000e003425b80a88027071c05e400d86ce031a003cd8d000e2f140518cd3011e02c4006801300ce019400e812b04ce039a00ec307098e1982006c0a3011e02c4669800702fa013434581df0cc202540068137005606cc436400d814605bc3338009027e0152003c0a302fa013406283ad02de007400380931b1a023c03d868f01fe00a4006407b8cce023c05880050235001e00e80c5075a028c0268013003e1f5403280ab01f6131c003401d803a03141d6817d01262f1403d401d818a0eb4051804d0026007c3ea80ab01f60074003c0df011e001c03f401d818a0eb405180fb00ce00740098bc502fa01349448741018622ac8ac91d50b6a48cc1998c0c8157028c03380a1089202ac1d6805901b502ae05180670892028400f801302fa348403784eb21da0d3c85040a382ca2a041d6409d87860c62045c1ed23a901ae1e887b480773634002803b271a1cbc0a18669074a068a01dc8e51b1a1f240bf8005006a229c66980010c2e325c194803b0c6619bc13d806b00ae4edc6bc8d7b1ac630ec48984d5121a12bc0768d2900de27ac055811708e64012035c6eb0cfe072c39681f3031e069c2db8545022e2b8c56a8df506bd00ee6c683290522115437587c902fe4d5c2d9807103ae15cc0ab81bd130a1ef479980570e5a030200ccd8d19a6000426b83291b1a000466984d909ae239437587c9192e001430b80190cfe072c39681f3031e069c2a281590b662b546cc94ff0cde0d7c65a8df480333634669800109ae1f244538019034e00cc0c68191022500ce6c68057000214b466984d70c2e055c98a8015090e27f401d841f02ba366200ccd8d043a1c0c3808cd30002135c37587c9000a000c567800f090a085200ac00519a6000c005803f262e003400a81850daa0274008872f0f6a34940948019006a01ac1d98033072a54f45c786111ad101ae5cf8dc71b762d846d88651282e03b42c74033876631cc1c98357126236a200ccaf918d62dd46208c1718a60fbc1ab40158006002c6698015001207c4008400d833a000c035800b8dd61f240c24003800a09240058d252de657443ad80030bbe003464b884b063900362ef93152de61d6c1468d252ba2334c98b823d199e00ca001c005262a002cb79875b051a3494ae887870492516466980e3001a0b740fb808f26ae220401f8acf000613240ff8018801702f42ef8005262a0924a2c807d05ba00343a8828d0f161d54669800b24ce12dc045872f0426281c08880af0002212c1359007006a3ffc1a68ff4811701f425b81fb000a) (ReplayFast.packedGroup 6 0x35e426d841f09aa34a400982790f8a1efca5b8007011e09542e280110e5a22e434c402580e236346698001001a00146bc8009002e00fc26d841f04f223e422a81c303a600046c68cd3001a00146bc84db0026107c13c88f111f2070c0048017154a1cb431f8031159d005e6c68cd3000200340028d7909aa34a40fd84db083e004c552801904f21f2425c831d0cde032c69281d502960afc0388087011a11540478157090e0b349e3802d0d4e015c0c783de801b006413c8d8d02e2005c01f86eb0f92009400984b9063a19bc3ae87e103aa00243ac814b00e2021c046809105221df447884552a16055c567841f114e390436f800d0c6e0944011819b038a26143de8cd3000a121c79983b700b6015a012c005075a363413c8017007e1f243758019006a000466980250e72198c2ad8f2f00e2009c037806b05221c84325802b02ae2b3c0ad845904ee454c20581d720a900ae22d9310804f012437588cf259623c41af878b0df900961d68d8d04f2005c01f87c9003200d400083b70c8203b4012806f25962b3c0ab82a900e626dc09c953d12f224545289340804b006401a83ad01da36346698279002e00fc3e486eb02e2009402b872d004e055c22d819f00560a446ac86690aa60b1c0a4402b875a1b7c3208721290612cc5258a4d149e01c45128a21130e0f5c0e080bb02fe061a013c019006a03b400b803f02e659ac011829101f2504a012c3ad0c82334c00c8035004a040c0ab802700530e5456740278c82006401a95e900461cec38f841501da36346698279002e00fc3758171000206a499d824f03fa13a42908acf007a116413b82910b82009c6c38913122200e41a982b903c200a4b1f856b0da61d7c8c188e522ad00a65148a2713c60fdc2114027871e27142e74025875a006401a95e9004610546698279002e00fc37580010722136c04181a9049e07f456783c30a7d005e6c680170c86194414880090759007e64f881b1b9a013200bc6dd0afa05c400c803504f2363400f8157004a00140b9802303060eb4013806f002e1bec378829100d60eda013c72d090a06b47be8daf026a0982012c279003e055c3778171003200d402b941714aa25ec56780250046327c08080e5075a0aa4a0c4025803e055c02b8acf282e29544bd802500ae15f40008d8d04aa334c02881f900c20a42012c019006a0eb415480e92831008e6cc88b6803f2b3c2be8079003e4d045278cd3130e01e413c846f0eae06f42a4817f0302567402b401f803200d46c687230e420a440028d87003e004c0ce80d90cda0e340f2401f8372006401a8d8d075a026c1548481076e197c3da83c31e8100660408278802f142ca9a8cb280270f442ef400987a20672002c0011b1a07240f78cd309ae136400c80050bbe097c1d6802504f22b3c01a80131b8e00246cc825701d20054289806f119e121496589fb110a00fc01380170c7a050c39796c71b5100560fd825f0bbe027418684a1036e149c05a81608013363466980190002135c00285df004a09e4567825f006a004c1d684d903de185c39d824f0046002418688831a4a22043af81e10052366c373872d11f2061c243800f271a182c0368519053d004e1d6800109b2135c6c68931002a093c08c8073003e0a440a1872f1a4a5b1c0098db1131219044bc8ce8803f2844325948300de2954940897b0bf5005649883ad03de06646c68d9904ae03a427186ef055e1c84077864b0e6236c44ba803f14da04e2002c01f033207bc0e48015239600640008d8d19a6136426b8617004a09e463480050a4e00d411f8251049e40541d6811901da067c01789311b621ed4176829100561c84a27803e805f046400084d704f213646c68dc71b520bb4015803f05a62b3a015c7c90cc6052c44840258002082c669401f8002334c26984d907d600046c68cd309ae09e4467819903de072400a91cb003214646cc8025003e1f146d392cb11e6015c4dc8118804b06640e480150002334c851889d07ea46ea00fcd8d119e27ec6698617003e34943a383311bbe1b9c008401f99a6007c461808b096e04c200fc8cf13f61b9c18b80bc802b09e400f8015003236340f78199000a2b3c24380250f9200fc12a824f075a149c03b8f3c804b005424386ef1b1a2b3c002801903de0664127852723ce39d473980bf001e44da00fc01506b2006200ac279003200046c68cd309ae07bc0cc8005159e005400f8025041e00ac8f5906b0856319a015c3f9081e4194215905e804b03cc4758f151baa10cc739800e803f12144678cd30c2e054402284172602095c04d9629058a050c940801f00c61cec52d87c900160c7c05240158002363466984d7159e121446780050032185c0178213002a19fc3738629032a02f46928033005600c40af802480671b9c00581670d3100c6373867f11d64e3445c8745111e1e9c0f185b3185a01b2017c0011b1a334c26b84850232134c56788cf000a006426c81c90c2e02d405e808f1a4a1de4148802f114e03cc47586fd005601c4019805702c6566c3968747009215942d1879f01ae078c01840339e661d9c2f9402f9b1a334c0058efd009500ae07988eb0dfa3c546ea800e8033000466981ef03920664015802f0002334c26b802b04f201040f780371b1a000466984d70bbe09e40158041159e12140f780430032))) (q (ReplayFast.packedGroup 5 0x54195800900de4b2c0068d79119e2a9400c800119a6135426d8d290f6a0bb400886e71b361ce433f88b91b4e003c34088392d8100560018739001201bc00382791b1a0054242809b0f92009c64b401580061ce413c800900de233c003800d154a00646c689fb01361bbc96581ad075e0cc43e2952b089e006c2e5850303f61a1c5fe943280270cdc3da400b9a5213546694003801a35ec13c800900de233c00383ad003200d46c68d630006002c4fd803f07c22d2c516897b00e2006401a8007075a33a4567400b800600346bd8d7904f200240378007003200d40008d8d090a026c0108cd30016135426d8d292502008c12b8511007600da001c00d1af6006401a8d631052001c1d680ed1af2002403782790002004c2428acf02ae334c154807309aa34a40018291014e25cca34400383f600046c68cd309b604b40a18d250d36095c04b8129003a000a009c019006a001c1d6800d1ac635ec13c800900de233c6c689fb007e2d2c516897b159e006401a800705f20eb2004c00d001200146bd4009800a2b3c00b8739000200346bc8913003200d42868277000e00241e1841504f2363401281570dde14ac66984d5002634a4293801522d9004e6c682790026334c3778001001a35e44888455003200d45678277000e0eb45528bb7009e327c0b9870501ca041c02b868b00720d54411824f1426007a012c013082a4f5a00bc007075a003400c8035000235e46b1890d095d004e00c8035159e09dc0038009078610541d6800d154a09e40008d8d19a6001422c8d791af6244c48684d5095e34a46b187b505da0a4400981570b36455c440875f23fd004e000800d000a35e44888d7b1b1a334c22c8019006a09dc004838b082a001c1d68aa504f201cc53889e113ca1ef44d88f33056e015c3d886e702c607a46ef88bb0d01002620a8007075a003400c803504f2000466980051af235ec4868acf0f360aa425784591ac61ce40048157090e01cc2c54009882a1bbc2958cc6800f00345528019006a00046c68cd3000a35e46bd8913122a243426a8d29002e00fc00386330cda199c1488d630ada20a45699327143e342c51683ab2066265c0c18bdd02ae066c288948c800f005c01f8d8d19a6000400680051af2136c20f8d7b0026006401a800700be18240b4815704a203943708bdd0336144411b8991130e100c03c8ace800f36346698001001a00146bc80090522005c01f891304f201c400386d50dce1bbc02b81572752060451e82f512b6358c06a8bdd0336100a003cd8d19a6000400680051af2002426d8013154a09e400388910ebe0092003c0171b1a334c000800d000a) (q (ReplayFast.packedGroup 2 0x1f143df800b0022015c49787b5052100462d38cd30d02136c176400b800200340058d78801f00540018001001a35e44898279001201bc4678007075a006401a8d8d2596055c195803f001e01d447988f90dce004419283ab27ee3ddc7b9888300523cfa008c003001a35e400080131b19003e6c682790006) (ReplayFast.packedGroup 1 0x2800d000235e419b8007075a363413c800f0f9200fc5678077000200346bc89110f622a94004806f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40918 : (runProg 6 (evenMask 217) (s40918,get4 s40918 0) p40918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h18 h64 h78 h84 h90 h96 h112 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u82 := (R u18 Z883 18)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s40918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2755,(R Z7061 u16 16),(R u1 Z3 1)⟩,⟨(R u109 Z660 109),Z3612,Z7688,(R u109 Z660 109)⟩,⟨(R u18 Z1318 18),(R Z5316 u84 84),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z1993,Z6160,Z1993,Z1993⟩⟩,⟨⟨Z166,Z2879,Z7258,Z166⟩,⟨(R Z962 u17 17),Z3842,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1437,Z5443,Z1437,Z1437⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6502,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z335,(R u45 Z3115 45),(R Z7367 u16 16),Z335⟩,⟨(R u18 Z1112 18),Z4810,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1584,(R (R Z5651 u90 90) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2313 109),(R Z6768 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z475,Z3418,Z7561,Z475⟩,⟨Z1196,(R Z4988 u90 90),Z1196,Z1196⟩,⟨Z1848,(R (R Z5785 u96 96) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2549 113),Z6874,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2786 u126 126),Z7137,(R u65 Z26 65)⟩,⟨(R u78 Z717 78),Z3672,Z7733,(R u78 Z717 78)⟩,⟨Z1378,(R (R Z5346 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2034,(R Z6254 u16 16),Z2034,Z2034⟩⟩,⟨⟨(R u1 Z195 1),(R u113 Z2934 113),(R Z7312 u16 16),(R u1 Z195 1)⟩,⟨Z999,Z3889,Z999,Z999⟩,⟨Z1489,(R Z5522 u96 96),Z1489,Z1489⟩,⟨Z2206,Z6584,Z2206,Z2206⟩⟩,⟨⟨Z356,(R u64 Z3266 64),(R Z7390 u16 16),Z356⟩,⟨(R Z1144 u82 82),(R Z4859 u96 96),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨(R (R Z1620 u96 96) u127 127),(R (R Z5707 u126 126) u127 127),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u45 Z2331 45),Z6800,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u43 Z525 43),Z3495,Z7597,(R u43 Z525 43)⟩,⟨Z1215,(R Z5194 u84 84),Z1215,Z1215⟩,⟨Z1875,(R (R Z5831 u112 112) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z6919 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2834 u127 127),(R Z7182 u16 16),(R u1 Z44 1)⟩,⟨Z761,Z3718,Z7773,Z761⟩,⟨Z1400,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1400,Z1400⟩,⟨Z2058,Z6364,Z2058,Z2058⟩⟩,⟨⟨(R Z269 u14 14),(R Z2996 u90 90),(R Z7329 u16 16),(R Z269 u14 14)⟩,⟨(R Z1065 u17 17),(R Z4576 u96 96),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1509,(R (R Z5586 u126 126) u127 127),Z1509,Z1509⟩,⟨(R u107 Z2232 107),Z6713,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z382,(R u64 Z3282 64),Z7512,Z382⟩,⟨Z1160,(R Z4882 u127 127),Z1160,Z1160⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5745 u112 112) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),Z6823,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3539,Z7636,(R Z588 u16 16)⟩,⟨Z1243,(R Z5234 u127 127),Z1243,Z1243⟩,⟨(R u45 Z1892 45),(R (R Z5865 u112 112) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2660,Z6961,Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2850,Z7228,(R u65 Z117 65)⟩,⟨(R u18 Z896 18),Z3795,Z7806,(R u18 Z896 18)⟩,⟨Z1420,(R Z5412 u84 84),Z1420,Z1420⟩,⟨Z2079,Z6430,Z2079,Z2079⟩⟩,⟨⟨(R u78 Z293 78),Z3076,(R Z7347 u16 16),(R u78 Z293 78)⟩,⟨(R u18 Z1096 18),Z4769,(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨(R Z1544 u14 14),(R (R Z5624 u90 90) u127 127),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u43 Z2251 43),Z6742,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z398,Z3357,Z7534,Z398⟩,⟨Z1180,(R (R Z4903 u126 126) u127 127),Z1180,Z1180⟩,⟨Z1778,(R Z5768 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z6850,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z610,Z3574,Z7657,Z610⟩,⟨Z1293,(R (R Z5276 u96 96) u127 127),Z1293,Z1293⟩,⟨Z1970,Z6008,Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z7003,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2760,(R Z7066 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z702 78),Z3619,Z7693,(R u78 Z702 78)⟩,⟨(R u18 Z1322 18),(R (R Z5327 u84 84) u90 90),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2006,Z6190,Z2006,Z2006⟩⟩,⟨⟨Z176,(R Z2888 u128 128),Z7263,Z176⟩,⟨(R Z983 u84 84),Z3849,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R Z5471 u96 96) u126 126),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨Z2175,Z6516,Z2175,Z2175⟩⟩,⟨⟨Z343,(R (R Z3153 u126 126) u127 127),(R Z7373 u16 16),Z343⟩,⟨Z1123,(R Z4821 u112 112),Z1123,Z1123⟩,⟨Z1588,(R Z5665 u96 96),Z1588,Z1588⟩,⟨(R u109 Z2317 109),(R Z6773 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z484 u14 14),Z3436,Z7568,(R Z484 u14 14)⟩,⟨Z1200,(R Z5012 u96 96),Z1200,Z1200⟩,⟨Z1853,(R Z5791 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6884,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2807,Z7141,(R u65 Z30 65)⟩,⟨(R u78 Z721 78),Z3683,Z7737,(R u78 Z721 78)⟩,⟨Z1385,(R Z5360 u84 84),Z1385,Z1385⟩,⟨Z2043,(R Z6264 u16 16),Z2043,Z2043⟩⟩,⟨⟨(R u65 Z221 65),Z2956,(R Z7316 u16 16),(R u65 Z221 65)⟩,⟨(R u18 Z1003 18),(R (R Z4306 u84 84) u126 126),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1495,(R Z5544 u96 96),Z1495,Z1495⟩,⟨(R u43 Z2214 43),Z6588,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z363,(R u64 Z3270 64),Z7489,Z363⟩,⟨Z1148,(R (R Z4863 u96 96) u112 112),Z1148,Z1148⟩,⟨Z1626,(R (R Z5712 u96 96) u112 112),Z1626,Z1626⟩,⟨(R u45 Z2337 45),Z6806,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u107 Z545 107),Z3501,Z7601,(R u107 Z545 107)⟩,⟨Z1219,(R Z5199 u84 84),Z1219,Z1219⟩,⟨Z1879,(R (R Z5845 u112 112) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R Z6924 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2838 u127 127),(R Z7186 u16 16),(R u65 Z65 65)⟩,⟨Z774,Z3756,Z7778,Z774⟩,⟨Z1407,(R (R Z5392 u84 84) u112 112),Z1407,Z1407⟩,⟨Z2063,Z6382,Z2063,Z2063⟩⟩,⟨⟨(R Z273 u14 14),(R u43 Z3018 43),(R Z7334 u16 16),(R Z273 u14 14)⟩,⟨Z1071,(R (R Z4588 u96 96) u127 127),Z1071,Z1071⟩,⟨Z1515,(R (R Z5598 u90 90) u96 96),Z1515,Z1515⟩,⟨(R u107 Z2236 107),Z6719,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z386,Z3317,Z7517,Z386⟩,⟨Z1164,(R Z4888 u127 127),Z1164,Z1164⟩,⟨Z1731,(R Z5753 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z6833,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z593,Z3546,Z7643,Z593⟩,⟨(R Z1251 u96 96),Z5247,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u109 Z1925 109),(R Z5870 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,Z6967,Z2671,Z2671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z2854 64),Z7233,(R u65 Z127 65)⟩,⟨(R u18 Z901 18),Z3811,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1424,(R (R Z5416 u84 84) u127 127),Z1424,Z1424⟩,⟨Z2087,Z6456,Z2087,Z2087⟩⟩,⟨⟨Z308,Z3092,(R Z7351 u16 16),Z308⟩,⟨(R u18 Z1100 18),(R Z4783 u127 127),(R u18 Z1100 18),(R u18 Z1100 18)⟩,⟨Z1572,(R Z5632 u90 90),Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z6751,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z402,Z3375,Z7539,Z402⟩,⟨Z1184,(R Z4935 u126 126),Z1184,Z1184⟩,⟨Z1782,(R (R Z5772 u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6854,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z614,Z3581,Z7663,Z614⟩,⟨(R Z1302 u90 90),(R Z5287 u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1976,Z6054,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z7009,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2772,Z7092,(R (R u1 Z18 1) u17 17)⟩,⟨(R u78 Z709 78),Z3635,Z7701,(R u78 Z709 78)⟩,⟨(R u18 Z1327 18),(R (R Z5335 u84 84) u112 112),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2021,(R Z6238 u16 16),Z2021,Z2021⟩⟩,⟨⟨Z185,(R Z2892 u128 128),Z7270,Z185⟩,⟨Z988,Z3866,Z988,Z988⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R Z5502 u112 112) u127 127),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨Z2195,Z6540,Z2195,Z2195⟩⟩,⟨⟨Z347,(R u64 Z3171 64),(R Z7378 u16 16),Z347⟩,⟨Z1130,(R (R Z4828 u90 90) u96 96),Z1130,Z1130⟩,⟨Z1592,(R (R Z5670 u96 96) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2322 109),(R Z6777 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 Z496 78),Z3463,Z7574,(R u78 Z496 78)⟩,⟨Z1204,(R (R Z5020 u96 96) u127 127),Z1204,Z1204⟩,⟨Z1862,(R (R Z5809 u112 112) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6892,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2811,(R Z7174 u16 16),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z3694,Z7742,(R Z746 u16 16)⟩,⟨Z1390,(R (R Z5371 u84 84) u126 126),Z1390,Z1390⟩,⟨Z2048,(R Z6272 u16 16),Z2048,Z2048⟩⟩,⟨⟨(R u65 Z232 65),Z2965,(R Z7321 u16 16),(R u65 Z232 65)⟩,⟨Z1007,(R Z4404 u112 112),Z1007,Z1007⟩,⟨Z1499,(R (R Z5549 u96 96) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2223 43),Z6604,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z372,(R u64 Z3274 64),Z7501,Z372⟩,⟨Z1152,(R (R Z4867 u96 96) u127 127),Z1152,Z1152⟩,⟨(R u64 Z1632 64),(R (R Z5716 u96 96) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6811,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u107 Z554 107),Z3512,Z7613,(R u107 Z554 107)⟩,⟨Z1223,(R (R Z5207 u84 84) u127 127),Z1223,Z1223⟩,⟨Z1883,(R (R Z5852 u126 126) u127 127),Z1883,Z1883⟩,⟨Z2628,(R Z6928 u16 16),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u64 Z2842 64),Z7206,(R Z87 u82 82)⟩,⟨(R u78 Z805 78),Z3761,Z7784,(R u78 Z805 78)⟩,⟨Z1411,(R Z5399 u84 84),Z1411,Z1411⟩,⟨Z2067,Z6406,Z2067,Z2067⟩⟩,⟨⟨(R u78 Z282 78),(R u107 Z3041 107),(R Z7338 u16 16),(R u78 Z282 78)⟩,⟨Z1082,(R (R Z4708 u112 112) u127 127),Z1082,Z1082⟩,⟨Z1519,(R (R Z5611 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u107 Z2240 107),Z6725,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z390,Z3322,Z7524,Z390⟩,⟨Z1168,(R Z4895 u112 112),Z1168,Z1168⟩,⟨Z1756,(R Z5758 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6840,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z599,Z3555,Z7647,Z599⟩,⟨Z1255,(R Z5257 u127 127),Z1255,Z1255⟩,⟨Z1939,Z5976,Z1939,Z1939⟩,⟨(R Z2678 u84 84),Z6974,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z2859,Z7240,Z141⟩,⟨(R u18 (R Z907 u17 17) 18),Z3818,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨Z1428,(R Z5421 u96 96),Z1428,Z1428⟩,⟨(R Z2097 u112 112),Z6460,(R Z2097 u112 112),(R Z2097 u112 112)⟩⟩,⟨⟨Z323,(R Z3099 u128 128),(R Z7357 u16 16),Z323⟩,⟨Z1104,(R Z4791 u84 84),Z1104,Z1104⟩,⟨Z1576,(R Z5640 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6756,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z406,Z3388,Z7547,Z406⟩,⟨Z1188,(R (R Z4947 u84 84) u112 112),Z1188,Z1188⟩,⟨(R u107 Z1818 107),(R (R Z5777 u96 96) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z6861,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z618,Z3591,Z7670,Z618⟩,⟨(R u18 Z1309 18),(R Z5296 u126 126),(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨Z1983,Z6072,Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z7037 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2782 u126 126),Z7112,(R u65 Z22 65)⟩,⟨(R u78 Z713 78),Z3652,Z7710,(R u78 Z713 78)⟩,⟨Z1362,(R (R Z5339 u84 84) u127 127),Z1362,Z1362⟩,⟨Z2026,(R Z6246 u16 16),Z2026,Z2026⟩⟩,⟨⟨(R Z191 u84 84),(R u113 Z2921 113),(R Z7307 u16 16),(R Z191 u84 84)⟩,⟨(R u18 Z993 18),Z3876,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1471,(R Z5513 u90 90),Z1471,Z1471⟩,⟨Z2202,Z6576,Z2202,Z2202⟩⟩,⟨⟨Z351,Z3183,(R Z7384 u16 16),Z351⟩,⟨Z1137,(R Z4835 u90 90),Z1137,Z1137⟩,⟨Z1610,(R Z5698 u112 112),Z1610,Z1610⟩,⟨(R u109 Z2326 109),Z6796,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z512,Z3488,Z7584,Z512⟩,⟨Z1211,(R Z5042 u112 112),Z1211,Z1211⟩,⟨Z1867,(R Z5823 u112 112),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6905,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2819,(R Z7178 u16 16),(R u1 Z40 1)⟩,⟨Z752,Z3712,Z7769,Z752⟩,⟨Z1394,(R (R Z5375 u84 84) u96 96),Z1394,Z1394⟩,⟨Z2053,(R Z6286 u16 16),Z2053,Z2053⟩⟩,⟨⟨Z244,Z2975,(R Z7325 u16 16),Z244⟩,⟨Z1042,(R Z4434 u90 90),Z1042,Z1042⟩,⟨Z1504,(R Z5578 u112 112),Z1504,Z1504⟩,⟨(R u107 Z2227 107),Z6646,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R Z378 u16 16),(R u64 Z3278 64),Z7505,(R Z378 u16 16)⟩,⟨Z1156,(R Z4874 u126 126),Z1156,Z1156⟩,⟨(R u64 Z1640 64),(R Z5736 u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6819,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z565,Z3522,Z7630,Z565⟩,⟨Z1227,Z5224,Z1227,Z1227⟩,⟨Z1887,(R Z5861 u127 127),Z1887,Z1887⟩,⟨Z2652,Z6950,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2846,Z7213,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3767,Z7789,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1415,(R (R Z5408 u84 84) u112 112),Z1415,Z1415⟩,⟨Z2074,Z6418,Z2074,Z2074⟩⟩,⟨⟨(R u78 Z288 78),(R u64 Z3063 64),(R Z7343 u16 16),(R u78 Z288 78)⟩,⟨Z1091,Z4742,Z1091,Z1091⟩,⟨Z1532,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1532,Z1532⟩,⟨(R u43 Z2244 43),Z6736,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z394,Z3328,Z7529,Z394⟩,⟨Z1176,(R Z4899 u126 126),Z1176,Z1176⟩,⟨Z1771,(R Z5762 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z6844,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z606,Z3561,Z7653,Z606⟩,⟨(R Z1278 u17 17),(R Z5267 u127 127),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1959,Z5994,Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z6986,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z161,Z2872,Z7249,Z161⟩,⟨(R Z957 u17 17),Z3824,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1432,(R (R Z5433 u90 90) u96 96),Z1432,Z1432⟩,⟨(R Z2101 u112 112),Z6476,(R Z2101 u112 112),(R Z2101 u112 112)⟩⟩,⟨⟨Z331,(R Z3103 u128 128),(R Z7363 u16 16),Z331⟩,⟨(R u18 Z1108 18),(R (R Z4797 u84 84) u126 126),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1580,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z6762,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3395,Z7555,(R u65 Z446 65)⟩,⟨Z1192,Z4955,Z1192,Z1192⟩,⟨(R u107 Z1830 107),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 (R u18 Z2529 18) 49),Z6869,(R u49 (R u18 Z2529 18) 49),(R u49 (R u18 Z2529 18) 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3606,Z7676,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1314,(R (R Z5306 u112 112) u127 127),Z1314,Z1314⟩,⟨Z1989,Z6124,Z1989,Z1989⟩,⟨Z2748,(R Z7056 u16 16),Z2748,Z2748⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2756,(R Z7062 u16 16),(R u1 Z4 1)⟩,⟨(R u109 Z663 109),Z3613,Z7689,(R u109 Z663 109)⟩,⟨Z1319,(R (R Z5317 u84 84) u96 96),Z1319,Z1319⟩,⟨Z1994,(R Z6170 u16 16),Z1994,Z1994⟩⟩,⟨⟨Z167,Z2882,Z7259,Z167⟩,⟨Z979,Z3845,Z979,Z979⟩,⟨Z1439,Z5461,Z1439,Z1439⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6504,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z336,(R u45 Z3121 45),(R Z7368 u16 16),Z336⟩,⟨(R u18 Z1113 18),(R Z4812 u127 127),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1585,(R (R (R Z5652 u90 90) u126 126) u127 127),Z1585,Z1585⟩,⟨(R u109 Z2314 109),(R Z6769 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z480 u14 14),Z3432,Z7562,(R Z480 u14 14)⟩,⟨Z1197,(R Z4992 u96 96),Z1197,Z1197⟩,⟨Z1849,(R (R Z5786 u96 96) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6875,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2787,Z7138,(R u65 Z27 65)⟩,⟨(R u78 Z718 78),Z3675,Z7734,(R u78 Z718 78)⟩,⟨Z1381,(R (R Z5349 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2035,(R Z6256 u16 16),Z2035,Z2035⟩⟩,⟨⟨(R u1 Z200 1),(R u113 Z2937 113),(R Z7313 u16 16),(R u1 Z200 1)⟩,⟨(R u18 Z1000 18),(R Z4266 u84 84),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1490,(R Z5532 u96 96),Z1490,Z1490⟩,⟨(R u43 Z2210 43),Z6585,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z357,(R u64 Z3267 64),(R Z7392 u16 16),Z357⟩,⟨Z1145,(R Z4860 u96 96),Z1145,Z1145⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5708 u96 96),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u45 Z2332 45),Z6801,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u43 Z530 43),Z3496,Z7598,(R u43 Z530 43)⟩,⟨Z1216,(R Z5196 u84 84),Z1216,Z1216⟩,⟨Z1876,(R (R Z5837 u126 126) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z6920 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z2835 u127 127),(R Z7183 u16 16),(R u18 (R u1 Z45 1) 18)⟩,⟨Z767,Z3719,Z7774,Z767⟩,⟨Z1401,(R (R (R Z5381 u84 84) u96 96) u127 127),Z1401,Z1401⟩,⟨Z2060,Z6366,Z2060,Z2060⟩⟩,⟨⟨Z270,(R (R Z2997 u90 90) u126 126),(R Z7330 u16 16),Z270⟩,⟨(R Z1067 u17 17),(R (R Z4582 u96 96) u126 126),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1510,(R (R Z5588 u90 90) u96 96),Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z6714,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z383,(R u64 Z3283 64),Z7513,Z383⟩,⟨Z1161,(R Z4884 u112 112),Z1161,Z1161⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5746 u112 112) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z6824,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z589,Z3540,Z7637,Z589⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5236 u90 90),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u45 Z1904 45),(R (R Z5866 u112 112) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z6962,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z2851 64),Z7229,(R u65 Z118 65)⟩,⟨(R u18 Z898 18),Z3799,Z7815,(R u18 Z898 18)⟩,⟨Z1421,(R (R Z5413 u84 84) u126 126),Z1421,Z1421⟩,⟨Z2081,Z6434,Z2081,Z2081⟩⟩,⟨⟨Z296,Z3080,(R Z7348 u16 16),Z296⟩,⟨Z1097,(R Z4774 u96 96),Z1097,Z1097⟩,⟨(R Z1545 u14 14),(R Z5626 u90 90),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u43 Z2252 43),Z6745,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z399,Z3359,Z7535,Z399⟩,⟨Z1181,(R Z4921 u84 84),Z1181,Z1181⟩,⟨Z1779,(R (R Z5769 u96 96) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z6851,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z611,Z3575,Z7658,Z611⟩,⟨Z1296,(R Z5280 u112 112),Z1296,Z1296⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨(R u113 Z2712 113),Z7004,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2763,Z7086,(R u1 Z9 1)⟩,⟨(R u78 Z703 78),Z3620,Z7695,(R u78 Z703 78)⟩,⟨(R u18 Z1324 18),(R Z5328 u84 84),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2017,Z6198,Z2017,Z2017⟩⟩,⟨⟨Z178,Z2889,Z7265,Z178⟩,⟨(R Z984 u84 84),Z3854,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R Z5472 u96 96) u127 127),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2176,Z6528,Z2176,Z2176⟩⟩,⟨⟨Z344,(R u64 Z3160 64),(R Z7374 u16 16),Z344⟩,⟨Z1124,Z4822,Z1124,Z1124⟩,⟨Z1589,(R (R Z5667 u96 96) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2319 109),(R Z6774 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z485 u14 14),Z3439,Z7569,(R Z485 u14 14)⟩,⟨Z1201,(R (R Z5016 u96 96) u112 112),Z1201,Z1201⟩,⟨Z1856,Z5792,Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6885 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2808,Z7142,(R u65 Z32 65)⟩,⟨(R u78 Z722 78),Z3684,Z7738,(R u78 Z722 78)⟩,⟨Z1387,(R (R Z5361 u84 84) u126 126),Z1387,Z1387⟩,⟨Z2044,(R Z6266 u16 16),Z2044,Z2044⟩⟩,⟨⟨(R u65 Z225 65),Z2958,(R Z7317 u16 16),(R u65 Z225 65)⟩,⟨(R u18 Z1004 18),(R (R Z4310 u84 84) u127 127),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1496,(R (R Z5546 u96 96) u112 112),Z1496,Z1496⟩,⟨(R u43 Z2216 43),Z6590,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z365,(R u64 Z3271 64),Z7492,Z365⟩,⟨Z1149,(R Z4864 u96 96),Z1149,Z1149⟩,⟨Z1627,(R Z5713 u96 96),Z1627,Z1627⟩,⟨(R u109 Z2360 109),Z6808,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u107 Z547 107),Z3503,Z7602,(R u107 Z547 107)⟩,⟨Z1220,(R Z5201 u84 84),Z1220,Z1220⟩,⟨Z1880,(R (R Z5846 u112 112) u127 127),Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R Z6925 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2839 u127 127),Z7203,(R u65 Z66 65)⟩,⟨Z775,Z3758,Z7779,Z775⟩,⟨Z1408,(R Z5393 u84 84),Z1408,Z1408⟩,⟨Z2064,Z6384,Z2064,Z2064⟩⟩,⟨⟨(R u78 Z275 78),(R u107 Z3028 107),(R Z7335 u16 16),(R u78 Z275 78)⟩,⟨Z1072,(R (R Z4702 u112 112) u126 126),Z1072,Z1072⟩,⟨Z1516,(R (R Z5607 u90 90) u127 127),Z1516,Z1516⟩,⟨(R u107 Z2237 107),Z6721,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z387,Z3318,Z7520,Z387⟩,⟨Z1165,(R Z4889 u112 112),Z1165,Z1165⟩,⟨Z1742,(R Z5754 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2499 49),Z6834,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z594,Z3547,Z7644,Z594⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z5248 u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R u109 Z1930 109),(R (R Z5871 u126 126) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z6971,Z2675,Z2675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z2855 64),Z7236,(R u65 Z128 65)⟩,⟨(R u18 (R Z904 u17 17) 18),Z3813,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1425,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1425,Z1425⟩,⟨Z2088,Z6457,Z2088,Z2088⟩⟩,⟨⟨Z309,Z3093,(R Z7353 u16 16),Z309⟩,⟨(R u18 Z1101 18),(R Z4784 u84 84),(R u18 Z1101 18),(R u18 Z1101 18)⟩,⟨Z1573,(R (R Z5637 u90 90) u127 127),Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z6753,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z403,Z3378,Z7541,Z403⟩,⟨Z1185,(R (R Z4939 u84 84) u90 90),Z1185,Z1185⟩,⟨Z1784,(R (R Z5773 u96 96) u127 127),Z1784,Z1784⟩,⟨Z2522,Z6857,Z2522,Z2522⟩⟩,⟨⟨Z615,Z3582,Z7665,Z615⟩,⟨(R Z1304 u90 90),(R Z5290 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1979,Z6056,Z1979,Z1979⟩,⟨(R u113 Z2719 113),Z7022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2773,Z7098,(R u65 Z19 65)⟩,⟨(R u78 Z710 78),Z3637,Z7703,(R u78 Z710 78)⟩,⟨Z1330,(R Z5336 u84 84),Z1330,Z1330⟩,⟨Z2022,(R Z6240 u16 16),Z2022,Z2022⟩⟩,⟨⟨(R Z188 u84 84),Z2893,Z7272,(R Z188 u84 84)⟩,⟨(R u18 Z990 18),Z3868,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1466,(R Z5504 u126 126),Z1466,Z1466⟩,⟨Z2196,Z6552,Z2196,Z2196⟩⟩,⟨⟨Z348,(R u64 Z3173 64),(R Z7379 u16 16),Z348⟩,⟨Z1131,(R Z4829 u90 90),Z1131,Z1131⟩,⟨Z1594,(R (R Z5671 u96 96) u127 127),Z1594,Z1594⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 Z498 78),Z3464,Z7576,(R u78 Z498 78)⟩,⟨Z1206,(R Z5024 u112 112),Z1206,Z1206⟩,⟨Z1863,(R (R Z5810 u112 112) u127 127),Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z6895,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2812,(R Z7175 u16 16),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z3707,Z7746,(R Z747 u16 16)⟩,⟨Z1391,(R (R Z5372 u84 84) u127 127),Z1391,Z1391⟩,⟨Z2049,(R Z6278 u16 16),Z2049,Z2049⟩⟩,⟨⟨(R u65 Z233 65),Z2968,(R Z7322 u16 16),(R u65 Z233 65)⟩,⟨Z1008,(R Z4416 u126 126),Z1008,Z1008⟩,⟨Z1500,(R (R Z5550 u96 96) u127 127),Z1500,Z1500⟩,⟨(R u43 Z2224 43),Z6612,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z374 u16 16),(R u64 Z3275 64),Z7502,(R Z374 u16 16)⟩,⟨Z1153,Z4868,Z1153,Z1153⟩,⟨(R u64 Z1634 64),(R Z5723 u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6812,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u107 Z556 107),Z3517,Z7618,(R u107 Z556 107)⟩,⟨Z1224,Z5208,Z1224,Z1224⟩,⟨Z1884,(R (R Z5855 u112 112) u126 126),Z1884,Z1884⟩,⟨Z2649,(R Z6930 u16 16),Z2649,Z2649⟩⟩⟩,⟨⟨⟨Z88,Z2843,Z7208,Z88⟩,⟨Z808,Z3763,Z7785,Z808⟩,⟨Z1412,(R (R Z5401 u84 84) u126 126),Z1412,Z1412⟩,⟨Z2068,Z6410,Z2068,Z2068⟩⟩,⟨⟨(R u78 Z284 78),(R u107 Z3045 107),(R Z7339 u16 16),(R u78 Z284 78)⟩,⟨Z1083,(R (R Z4730 u126 126) u127 127),Z1083,Z1083⟩,⟨Z1520,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1520,Z1520⟩,⟨(R u107 Z2241 107),Z6726,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z391,Z3324,Z7525,Z391⟩,⟨Z1169,(R (R Z4896 u112 112) u126 126),Z1169,Z1169⟩,⟨Z1768,(R (R Z5759 u96 96) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6841,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z602,Z3557,Z7649,Z602⟩,⟨Z1260,(R Z5258 u96 96),Z1260,Z1260⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R Z2679 u84 84),Z6976,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩⟩,⟨⟨⟨Z158,Z2867,Z7242,Z158⟩,⟨(R u18 (R Z908 u17 17) 18),Z3820,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1429,Z5423,Z1429,Z1429⟩,⟨Z2098,Z6462,Z2098,Z2098⟩⟩,⟨⟨Z328,(R Z3100 u128 128),(R Z7358 u16 16),Z328⟩,⟨Z1105,(R Z4792 u84 84),Z1105,Z1105⟩,⟨Z1577,(R (R Z5641 u90 90) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2301 45),Z6758,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3390,Z7549,(R u1 Z414 1)⟩,⟨Z1189,(R Z4949 u84 84),Z1189,Z1189⟩,⟨(R u107 Z1819 107),(R (R Z5778 u96 96) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 (R u18 Z2526 18) 49),Z6863,(R u49 (R u18 Z2526 18) 49),(R u49 (R u18 Z2526 18) 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3598,Z7671,(R u45 Z634 45)⟩,⟨Z1311,(R Z5301 u126 126),Z1311,Z1311⟩,⟨Z1984,Z6088,Z1984,Z1984⟩,⟨Z2731,Z7044,Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2783,Z7119,(R u65 Z23 65)⟩,⟨(R u78 Z714 78),Z3653,Z7718,(R u78 Z714 78)⟩,⟨Z1365,(R (R Z5341 u84 84) u90 90),Z1365,Z1365⟩,⟨Z2028,(R Z6248 u16 16),Z2028,Z2028⟩⟩,⟨⟨(R Z192 u84 84),(R u113 Z2924 113),(R Z7308 u16 16),(R Z192 u84 84)⟩,⟨Z994,Z3879,Z994,Z994⟩,⟨Z1477,(R (R Z5519 u90 90) u126 126),Z1477,Z1477⟩,⟨Z2203,Z6578,Z2203,Z2203⟩⟩,⟨⟨Z352,(R u64 Z3220 64),(R Z7385 u16 16),Z352⟩,⟨Z1141,(R (R Z4837 u90 90) u127 127),Z1141,Z1141⟩,⟨Z1612,(R (R Z5700 u112 112) u126 126),Z1612,Z1612⟩,⟨(R u109 Z2327 109),Z6797,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u43 Z519 43),Z3489,Z7588,(R u43 Z519 43)⟩,⟨Z1212,(R (R Z5049 u112 112) u126 126),Z1212,Z1212⟩,⟨Z1869,(R Z5826 u126 126),Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z6910,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z2820,(R Z7179 u16 16),(R u18 (R u1 Z41 1) 18)⟩,⟨Z755,Z3713,Z7770,Z755⟩,⟨Z1395,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1395,Z1395⟩,⟨Z2054,(R Z6288 u16 16),Z2054,Z2054⟩⟩,⟨⟨Z247,Z2986,(R Z7326 u16 16),Z247⟩,⟨Z1056,(R Z4440 u90 90),Z1056,Z1056⟩,⟨Z1505,(R (R Z5579 u112 112) u126 126),Z1505,Z1505⟩,⟨(R u107 Z2228 107),Z6656,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z379 u16 16),(R u64 Z3279 64),Z7506,(R Z379 u16 16)⟩,⟨Z1157,(R Z4875 u127 127),Z1157,Z1157⟩,⟨(R u64 Z1643 64),(R Z5737 u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6820,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z579,Z3524,Z7633,Z579⟩,⟨Z1230,(R Z5225 u96 96),Z1230,Z1230⟩,⟨Z1888,(R (R Z5862 u126 126) u127 127),Z1888,Z1888⟩,⟨Z2653,Z6954,Z2653,Z2653⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2847,Z7215,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3769,Z7791,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1416,(R (R Z5409 u84 84) u112 112),Z1416,Z1416⟩,⟨Z2075,Z6420,Z2075,Z2075⟩⟩,⟨⟨Z289,(R u64 Z3065 64),(R Z7344 u16 16),Z289⟩,⟨Z1093,(R Z4746 u112 112),Z1093,Z1093⟩,⟨Z1537,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1537,Z1537⟩,⟨(R u43 Z2246 43),Z6738,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z395,Z3339,Z7531,Z395⟩,⟨Z1177,(R Z4900 u127 127),Z1177,Z1177⟩,⟨Z1772,(R (R Z5763 u96 96) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z607,Z3563,Z7654,Z607⟩,⟨(R Z1279 u17 17),(R Z5270 u96 96),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1962,Z5996,Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6997,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z162,Z2873,Z7251,Z162⟩,⟨(R Z958 u17 17),Z3825,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1433,(R Z5435 u90 90),Z1433,Z1433⟩,⟨Z2102,Z6480,Z2102,Z2102⟩⟩,⟨⟨Z332,(R Z3104 u128 128),(R Z7364 u16 16),Z332⟩,⟨Z1109,(R (R Z4798 u84 84) u127 127),Z1109,Z1109⟩,⟨Z1581,(R (R (R Z5646 u90 90) u112 112) u127 127),Z1581,Z1581⟩,⟨(R u45 Z2310 45),(R Z6765 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3399,Z7557,(R u65 Z449 65)⟩,⟨Z1193,(R (R Z4981 u90 90) u96 96),Z1193,Z1193⟩,⟨Z1833,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6870,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3608,Z7679,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u18 Z1315 18),(R Z5309 u127 127),(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨Z1990,Z6134,Z1990,Z1990⟩,⟨Z2750,(R Z7057 u16 16),Z2750,Z2750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2757,(R Z7064 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z664 109),Z3614,Z7691,(R u109 Z664 109)⟩,⟨Z1320,(R (R Z5322 u84 84) u112 112),Z1320,Z1320⟩,⟨Z1995,(R Z6172 u16 16),Z1995,Z1995⟩⟩,⟨⟨Z172,Z2885,Z7260,Z172⟩,⟨Z980,Z3847,Z980,Z980⟩,⟨Z1449,(R Z5465 u96 96),Z1449,Z1449⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6506,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z340,(R u109 Z3150 109),(R Z7370 u16 16),Z340⟩,⟨(R u18 Z1114 18),(R Z4816 u96 96),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1586,(R Z5653 u96 96),Z1586,Z1586⟩,⟨(R u109 Z2315 109),(R Z6770 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z481 u14 14),Z3433,Z7564,(R Z481 u14 14)⟩,⟨Z1198,(R Z4997 u112 112),Z1198,Z1198⟩,⟨Z1850,(R (R Z5787 u96 96) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6876,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2795,Z7139,(R u65 Z28 65)⟩,⟨(R u78 Z719 78),Z3680,Z7735,(R u78 Z719 78)⟩,⟨Z1382,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1382,Z1382⟩,⟨Z2038,(R Z6260 u16 16),Z2038,Z2038⟩⟩,⟨⟨(R u1 Z206 1),Z2942,(R Z7314 u16 16),(R u1 Z206 1)⟩,⟨(R u18 Z1001 18),(R (R Z4274 u84 84) u96 96),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1493,(R Z5541 u127 127),Z1493,Z1493⟩,⟨(R u43 Z2212 43),Z6586,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z359,(R u64 Z3268 64),(R Z7393 u16 16),Z359⟩,⟨(R Z1146 u82 82),(R Z4861 u96 96),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z5710 u96 96),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u45 Z2334 45),Z6802,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u43 Z531 43),Z3498,Z7599,(R u43 Z531 43)⟩,⟨Z1217,(R Z5197 u84 84),Z1217,Z1217⟩,⟨Z1877,(R Z5842 u127 127),Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R Z6922 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2836,(R Z7184 u16 16),(R u65 Z62 65)⟩,⟨Z772,Z3733,Z7776,Z772⟩,⟨Z1403,(R (R Z5385 u84 84) u112 112),Z1403,Z1403⟩,⟨Z2061,Z6368,Z2061,Z2061⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z2998 u90 90) u126 126),(R Z7332 u16 16),(R Z271 u14 14)⟩,⟨(R Z1068 u17 17),(R (R Z4584 u96 96) u126 126),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1513,(R (R Z5593 u90 90) u112 112),Z1513,Z1513⟩,⟨(R u107 Z2234 107),(R Z6715 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z384,(R u64 Z3284 64),Z7515,Z384⟩,⟨Z1162,Z4885,Z1162,Z1162⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5751 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2493 49),Z6829,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3543,Z7638,(R Z590 u16 16)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5241 u90 90),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u109 Z1918 109),(R (R Z5867 u112 112) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,Z6965,Z2665,Z2665⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2852,Z7230,(R u65 Z125 65)⟩,⟨(R u18 Z899 18),Z3800,Z7821,(R u18 Z899 18)⟩,⟨Z1422,(R (R Z5414 u84 84) u127 127),Z1422,Z1422⟩,⟨Z2082,Z6438,Z2082,Z2082⟩⟩,⟨⟨Z300,Z3082,(R Z7349 u16 16),Z300⟩,⟨Z1098,(R Z4779 u112 112),Z1098,Z1098⟩,⟨(R u78 Z1553 78),(R Z5629 u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2270 107),(R Z6748 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z400,Z3372,Z7536,Z400⟩,⟨Z1182,Z4928,Z1182,Z1182⟩,⟨Z1780,(R Z5770 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z6852,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z612,Z3577,Z7660,Z612⟩,⟨Z1299,Z5281,Z1299,Z1299⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z7005,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2764,Z7090,(R u1 Z12 1)⟩,⟨(R u78 Z705 78),Z3632,Z7697,(R u78 Z705 78)⟩,⟨(R u18 Z1325 18),(R (R Z5330 u84 84) u96 96),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2018,Z6204,Z2018,Z2018⟩⟩,⟨⟨Z180,(R Z2890 u128 128),Z7266,Z180⟩,⟨(R Z985 u84 84),Z3861,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z5499 u112 112),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨Z2177,Z6536,Z2177,Z2177⟩⟩,⟨⟨Z345,(R u64 Z3162 64),(R Z7375 u16 16),Z345⟩,⟨Z1125,(R Z4824 u126 126),Z1125,Z1125⟩,⟨Z1590,(R Z5668 u96 96),Z1590,Z1590⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3460,Z7572,(R u78 Z486 78)⟩,⟨Z1202,(R Z5018 u96 96),Z1202,Z1202⟩,⟨Z1858,(R Z5801 u127 127),Z1858,Z1858⟩,⟨(R Z2574 u82 82),Z6889,(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2809,Z7143,(R u65 Z34 65)⟩,⟨(R u78 Z723 78),Z3688,Z7739,(R u78 Z723 78)⟩,⟨Z1388,(R (R Z5362 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2046,(R Z6268 u16 16),Z2046,Z2046⟩⟩,⟨⟨(R u65 Z226 65),Z2959,(R Z7318 u16 16),(R u65 Z226 65)⟩,⟨(R u18 Z1005 18),(R Z4384 u96 96),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1497,(R Z5547 u96 96),Z1497,Z1497⟩,⟨(R u43 Z2218 43),Z6592,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z366,(R u64 Z3272 64),Z7495,Z366⟩,⟨Z1150,(R Z4865 u96 96),Z1150,Z1150⟩,⟨(R u64 Z1629 64),(R Z5714 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6809,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u107 Z548 107),Z3505,Z7608,(R u107 Z548 107)⟩,⟨Z1221,(R (R Z5203 u84 84) u112 112),Z1221,Z1221⟩,⟨Z1881,(R Z5849 u127 127),Z1881,Z1881⟩,⟨(R u113 Z2617 113),(R Z6926 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2840,Z7204,(R u65 Z68 65)⟩,⟨Z776,Z3759,Z7782,Z776⟩,⟨Z1409,(R (R Z5396 u84 84) u127 127),Z1409,Z1409⟩,⟨Z2065,Z6402,Z2065,Z2065⟩⟩,⟨⟨Z276,(R u107 Z3033 107),(R Z7336 u16 16),Z276⟩,⟨Z1076,(R (R Z4704 u112 112) u126 126),Z1076,Z1076⟩,⟨Z1517,(R (R Z5609 u90 90) u96 96),Z1517,Z1517⟩,⟨(R u107 Z2238 107),Z6722,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z388,Z3319,Z7522,Z388⟩,⟨Z1166,(R Z4892 u126 126),Z1166,Z1166⟩,⟨Z1754,(R (R Z5756 u96 96) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2502 49),Z6837,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z596,Z3551,Z7645,Z596⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5253 u112 112),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 Z1931 109),(R (R Z5872 u126 126) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u84 84),Z6972,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z2857 64),Z7238,(R u65 Z130 65)⟩,⟨(R u18 (R Z905 u17 17) 18),Z3816,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1426,(R Z5418 u90 90),Z1426,Z1426⟩,⟨Z2091,Z6458,Z2091,Z2091⟩⟩,⟨⟨Z310,Z3094,(R Z7354 u16 16),Z310⟩,⟨(R u18 Z1102 18),(R (R Z4789 u84 84) u96 96),(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨Z1574,(R (R Z5638 u90 90) u112 112),Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z6754,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z404,Z3380,Z7542,Z404⟩,⟨Z1186,(R Z4940 u84 84),Z1186,Z1186⟩,⟨(R u43 Z1789 43),(R (R Z5774 u96 96) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z6858,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z616,Z3585,Z7667,Z616⟩,⟨(R Z1305 u90 90),(R Z5293 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1981,Z6066,Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z7025,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2776,Z7108,(R u65 Z20 65)⟩,⟨(R u78 Z711 78),Z3639,Z7706,(R u78 Z711 78)⟩,⟨Z1360,(R Z5337 u84 84),Z1360,Z1360⟩,⟨Z2023,(R Z6242 u16 16),Z2023,Z2023⟩⟩,⟨⟨Z189,(R u49 Z2902 49),Z7278,Z189⟩,⟨(R u18 Z991 18),Z3873,(R u18 Z991 18),(R u18 Z991 18)⟩,⟨Z1467,(R (R Z5508 u126 126) u127 127),Z1467,Z1467⟩,⟨Z2197,Z6572,Z2197,Z2197⟩⟩,⟨⟨Z349,(R u64 Z3174 64),(R Z7380 u16 16),Z349⟩,⟨Z1135,(R Z4830 u90 90),Z1135,Z1135⟩,⟨Z1596,(R Z5692 u127 127),Z1596,Z1596⟩,⟨(R u109 Z2324 109),Z6794,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 Z503 78),Z3465,Z7581,(R u78 Z503 78)⟩,⟨Z1207,(R Z5028 u127 127),Z1207,Z1207⟩,⟨Z1864,(R Z5815 u127 127),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6903,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z2816,(R Z7176 u16 16),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z748 u16 16),Z3708,Z7748,(R Z748 u16 16)⟩,⟨Z1392,(R (R Z5373 u84 84) u96 96),Z1392,Z1392⟩,⟨Z2050,(R Z6280 u16 16),Z2050,Z2050⟩⟩,⟨⟨(R u65 Z237 65),Z2970,(R Z7323 u16 16),(R u65 Z237 65)⟩,⟨Z1009,(R Z4422 u90 90),Z1009,Z1009⟩,⟨Z1501,(R Z5570 u126 126),Z1501,Z1501⟩,⟨(R u43 Z2225 43),Z6620,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z375 u16 16),(R u64 Z3276 64),Z7503,(R Z375 u16 16)⟩,⟨Z1154,(R Z4871 u112 112),Z1154,Z1154⟩,⟨Z1636,(R Z5724 u127 127),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u107 Z557 107),Z3519,Z7624,(R u107 Z557 107)⟩,⟨Z1225,(R Z5222 u90 90),Z1225,Z1225⟩,⟨Z1885,(R (R Z5856 u112 112) u127 127),Z1885,Z1885⟩,⟨Z2650,Z6947,Z2650,Z2650⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2844,Z7209,(R u1 Z89 1)⟩,⟨(R u78 Z814 78),Z3764,Z7787,(R u78 Z814 78)⟩,⟨Z1413,(R (R Z5402 u84 84) u127 127),Z1413,Z1413⟩,⟨Z2069,Z6414,Z2069,Z2069⟩⟩,⟨⟨Z285,(R Z3047 u127 127),(R Z7340 u16 16),Z285⟩,⟨Z1089,(R (R Z4732 u126 126) u127 127),Z1089,Z1089⟩,⟨Z1526,(R (R Z5613 u90 90) u96 96),Z1526,Z1526⟩,⟨Z2242,(R Z6732 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z392,Z3325,Z7526,Z392⟩,⟨Z1173,(R (R Z4897 u112 112) u127 127),Z1173,Z1173⟩,⟨Z1769,(R (R Z5760 u96 96) u127 127),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z6842,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z603,Z3559,Z7650,Z603⟩,⟨(R Z1275 u17 17),(R Z5263 u112 112),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1955,Z5984,Z1955,Z1955⟩,⟨(R Z2680 u84 84),Z6977,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩⟩,⟨⟨⟨Z159,Z2869,Z7246,Z159⟩,⟨Z936,Z3821,Z936,Z936⟩,⟨Z1430,(R Z5429 u126 126),Z1430,Z1430⟩,⟨(R Z2099 u112 112),Z6464,(R Z2099 u112 112),(R Z2099 u112 112)⟩⟩,⟨⟨Z329,(R Z3101 u128 128),(R Z7360 u16 16),Z329⟩,⟨(R u18 Z1106 18),(R (R Z4794 u84 84) u112 112),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1578,(R (R Z5642 u90 90) u127 127),Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6759,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3392,Z7552,(R u65 Z434 65)⟩,⟨Z1190,(R (R Z4950 u84 84) u126 126),Z1190,Z1190⟩,⟨(R u107 Z1827 107),(R (R Z5779 u96 96) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),Z6864,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3601,Z7673,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u18 Z1312 18),(R Z5304 u112 112),(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨Z1986,(R Z6108 u16 16),Z1986,Z1986⟩,⟨Z2734,(R Z7054 u16 16),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2784 u126 126),Z7128,(R u65 Z24 65)⟩,⟨(R u78 Z715 78),Z3654,Z7721,(R u78 Z715 78)⟩,⟨Z1371,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1371,Z1371⟩,⟨Z2029,(R Z6250 u16 16),Z2029,Z2029⟩⟩,⟨⟨(R Z193 u84 84),(R u113 Z2928 113),(R Z7309 u16 16),(R Z193 u84 84)⟩,⟨Z995,Z3881,Z995,Z995⟩,⟨Z1487,(R (R Z5520 u90 90) u127 127),Z1487,Z1487⟩,⟨Z2204,Z6580,Z2204,Z2204⟩⟩,⟨⟨Z353,Z3237,(R Z7386 u16 16),Z353⟩,⟨(R Z1142 u82 82),(R Z4849 u96 96),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1615,(R (R Z5701 u112 112) u127 127),Z1615,Z1615⟩,⟨(R u109 Z2328 109),Z6798,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u43 Z521 43),Z3491,Z7590,(R u43 Z521 43)⟩,⟨Z1213,(R (R Z5050 u112 112) u127 127),Z1213,Z1213⟩,⟨Z1870,(R Z5828 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z6911,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2823,(R Z7180 u16 16),(R u1 Z42 1)⟩,⟨Z756,Z3715,Z7771,Z756⟩,⟨Z1397,(R (R Z5378 u84 84) u96 96),Z1397,Z1397⟩,⟨Z2056,Z6350,Z2056,Z2056⟩⟩,⟨⟨Z263,(R (R Z2994 u90 90) u126 126),(R Z7327 u16 16),Z263⟩,⟨(R Z1063 u17 17),(R (R Z4570 u96 96) u112 112),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1506,(R (R Z5580 u112 112) u127 127),Z1506,Z1506⟩,⟨(R u107 Z2229 107),Z6682,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z380,(R u64 Z3280 64),Z7507,Z380⟩,⟨Z1158,(R Z4878 u112 112),Z1158,Z1158⟩,⟨(R Z1646 u16 16),(R Z5741 u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2457 u16 16),Z6821,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z586 u16 16),Z3525,Z7634,(R Z586 u16 16)⟩,⟨Z1231,(R Z5230 u112 112),Z1231,Z1231⟩,⟨Z1889,(R Z5863 u112 112),Z1889,Z1889⟩,⟨Z2654,Z6959,Z2654,Z2654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z2848 64),Z7222,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3793,Z7792,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1417,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1417,Z1417⟩,⟨Z2076,Z6422,Z2076,Z2076⟩⟩,⟨⟨(R u78 Z290 78),Z3067,(R Z7345 u16 16),(R u78 Z290 78)⟩,⟨Z1094,(R Z4749 u126 126),Z1094,Z1094⟩,⟨(R Z1540 u14 14),(R Z5622 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u43 Z2247 43),Z6739,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z396,Z3352,Z7532,Z396⟩,⟨Z1178,(R Z4901 u126 126),Z1178,Z1178⟩,⟨Z1774,(R (R Z5766 u96 96) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z608,Z3569,Z7655,Z608⟩,⟨(R Z1280 u17 17),(R (R Z5272 u96 96) u112 112),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z1964,Z6000,Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z7001,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨Z164,Z2876,Z7255,Z164⟩,⟨(R Z959 u17 17),Z3830,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1434,(R Z5440 u90 90),Z1434,Z1434⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6484,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z333,Z3105,(R Z7365 u16 16),Z333⟩,⟨Z1110,(R Z4803 u96 96),Z1110,Z1110⟩,⟨Z1582,(R (R Z5648 u90 90) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z6766 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z455,Z3413,Z7558,Z455⟩,⟨Z1194,(R Z4985 u90 90),Z1194,Z1194⟩,⟨Z1837,(R Z5783 u96 96),Z1837,Z1837⟩,⟨(R u49 (R u18 Z2531 18) 49),Z6871,(R u49 (R u18 Z2531 18) 49),(R u49 (R u18 Z2531 18) 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3609,Z7680,(R u109 Z657 109)⟩,⟨(R u18 Z1316 18),(R Z5310 u126 126),(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨Z1991,Z6136,Z1991,Z1991⟩,⟨Z2753,(R Z7059 u16 16),Z2753,Z2753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2759,(R Z7065 u16 16),(R u1 Z7 1)⟩,⟨(R u78 Z699 78),Z3618,Z7692,(R u78 Z699 78)⟩,⟨(R u18 Z1321 18),(R (R Z5325 u84 84) u126 126),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z1996,Z6182,Z1996,Z1996⟩⟩,⟨⟨Z174,(R Z2887 u128 128),Z7261,Z174⟩,⟨Z981,Z3848,Z981,Z981⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R Z5468 u96 96) u112 112),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨Z2155,Z6514,Z2155,Z2155⟩⟩,⟨⟨Z341,(R u109 Z3151 109),(R Z7371 u16 16),Z341⟩,⟨Z1115,Z4819,Z1115,Z1115⟩,⟨Z1587,(R Z5662 u127 127),Z1587,Z1587⟩,⟨(R u109 Z2316 109),(R Z6771 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z483,Z3434,Z7567,Z483⟩,⟨Z1199,Z4999,Z1199,Z1199⟩,⟨Z1852,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6879,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2801,Z7140,(R u65 Z29 65)⟩,⟨(R u78 Z720 78),Z3682,Z7736,(R u78 Z720 78)⟩,⟨Z1383,(R (R Z5353 u84 84) u96 96),Z1383,Z1383⟩,⟨Z2041,(R Z6262 u16 16),Z2041,Z2041⟩⟩,⟨⟨(R u1 Z213 1),Z2946,(R Z7315 u16 16),(R u1 Z213 1)⟩,⟨(R u18 Z1002 18),(R (R Z4296 u84 84) u112 112),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1494,(R Z5543 u96 96),Z1494,Z1494⟩,⟨(R u43 Z2213 43),Z6587,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z360,(R u64 Z3269 64),(R Z7395 u16 16),Z360⟩,⟨(R Z1147 u82 82),(R Z4862 u96 96),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z5711 u96 96),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u45 Z2335 45),Z6803,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u107 Z542 107),Z3500,Z7600,(R u107 Z542 107)⟩,⟨Z1218,(R (R Z5198 u84 84) u96 96),Z1218,Z1218⟩,⟨Z1878,(R Z5843 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R Z6923 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2837 u127 127),(R Z7185 u16 16),(R u65 Z63 65)⟩,⟨Z773,Z3735,Z7777,Z773⟩,⟨Z1404,(R (R Z5389 u84 84) u127 127),Z1404,Z1404⟩,⟨Z2062,Z6372,Z2062,Z2062⟩⟩,⟨⟨(R Z272 u14 14),Z2999,(R Z7333 u16 16),(R Z272 u14 14)⟩,⟨Z1070,(R (R Z4586 u96 96) u127 127),Z1070,Z1070⟩,⟨Z1514,(R Z5595 u90 90),Z1514,Z1514⟩,⟨(R u107 Z2235 107),Z6717,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z385,(R u64 Z3286 64),Z7516,Z385⟩,⟨Z1163,(R Z4887 u126 126),Z1163,Z1163⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5752 u126 126) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z6830,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3545,Z7641,(R Z591 u16 16)⟩,⟨(R Z1250 u84 84),(R (R Z5246 u90 90) u127 127),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u109 Z1924 109),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z6966,Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2853,Z7232,(R u65 Z126 65)⟩,⟨(R u18 Z900 18),Z3810,(R u18 Z900 18),(R u18 Z900 18)⟩,⟨Z1423,(R (R Z5415 u84 84) u126 126),Z1423,Z1423⟩,⟨Z2085,Z6442,Z2085,Z2085⟩⟩,⟨⟨Z304,Z3087,(R Z7350 u16 16),Z304⟩,⟨Z1099,(R Z4782 u126 126),Z1099,Z1099⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5630 u90 90) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u107 Z2271 107),Z6750,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z401,Z3373,Z7537,Z401⟩,⟨Z1183,(R Z4932 u112 112),Z1183,Z1183⟩,⟨Z1781,(R Z5771 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z6853,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z613,Z3578,Z7662,Z613⟩,⟨(R Z1301 u90 90),(R Z5283 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7006,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2770,Z7091,(R u1 Z16 1)⟩,⟨(R u78 Z708 78),Z3633,Z7700,(R u78 Z708 78)⟩,⟨Z1326,(R Z5333 u84 84),Z1326,Z1326⟩,⟨Z2020,Z6206,Z2020,Z2020⟩⟩,⟨⟨Z182,(R Z2891 u128 128),Z7268,Z182⟩,⟨(R Z986 u84 84),Z3862,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1464 u84 84) u96 96),(R (R Z5501 u112 112) u126 126),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨Z2178,Z6538,Z2178,Z2178⟩⟩,⟨⟨Z346,(R u64 Z3169 64),(R Z7377 u16 16),Z346⟩,⟨Z1129,(R Z4825 u127 127),Z1129,Z1129⟩,⟨Z1591,(R Z5669 u96 96),Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z6776 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u78 Z492 78),Z3462,Z7573,(R u78 Z492 78)⟩,⟨Z1203,(R (R Z5019 u96 96) u126 126),Z1203,Z1203⟩,⟨Z1859,(R Z5807 u112 112),Z1859,Z1859⟩,⟨Z2575,Z6890,Z2575,Z2575⟩⟩⟩,⟨⟨⟨Z35,Z2810,Z7167,Z35⟩,⟨Z724,Z3691,Z7741,Z724⟩,⟨Z1389,(R (R Z5363 u84 84) u96 96),Z1389,Z1389⟩,⟨Z2047,(R Z6270 u16 16),Z2047,Z2047⟩⟩,⟨⟨(R u65 Z227 65),Z2962,(R Z7320 u16 16),(R u65 Z227 65)⟩,⟨Z1006,Z4392,Z1006,Z1006⟩,⟨Z1498,(R Z5548 u96 96),Z1498,Z1498⟩,⟨(R u43 Z2222 43),Z6602,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z369,(R u64 Z3273 64),Z7496,Z369⟩,⟨Z1151,(R (R Z4866 u96 96) u126 126),Z1151,Z1151⟩,⟨Z1630,(R (R Z5715 u96 96) u126 126),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6810,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u107 Z551 107),Z3506,Z7610,(R u107 Z551 107)⟩,⟨Z1222,(R (R Z5206 u84 84) u126 126),Z1222,Z1222⟩,⟨Z1882,(R Z5851 u127 127),Z1882,Z1882⟩,⟨Z2626,(R Z6927 u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2841,Z7205,(R u65 Z70 65)⟩,⟨(R u78 Z804 78),Z3760,Z7783,(R u78 Z804 78)⟩,⟨Z1410,(R (R Z5398 u84 84) u112 112),Z1410,Z1410⟩,⟨Z2066,Z6404,Z2066,Z2066⟩⟩,⟨⟨(R u78 Z281 78),(R u107 Z3035 107),(R Z7337 u16 16),(R u78 Z281 78)⟩,⟨Z1077,(R (R Z4706 u112 112) u127 127),Z1077,Z1077⟩,⟨Z1518,(R (R Z5610 u90 90) u96 96),Z1518,Z1518⟩,⟨(R u107 Z2239 107),Z6724,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z389,Z3320,Z7523,Z389⟩,⟨Z1167,(R Z4894 u112 112),Z1167,Z1167⟩,⟨Z1755,(R Z5757 u96 96),Z1755,Z1755⟩,⟨(R u49 (R Z2505 u17 17) 49),Z6839,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨Z597,Z3553,Z7646,Z597⟩,⟨Z1254,(R Z5256 u126 126),Z1254,Z1254⟩,⟨(R u109 Z1936 109),Z5903,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2677 u84 84),Z6973,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z2858 64),Z7239,Z139⟩,⟨(R u18 (R Z906 u17 17) 18),Z3817,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨Z2094,Z6459,Z2094,Z2094⟩⟩,⟨⟨Z320,Z3098,(R Z7356 u16 16),Z320⟩,⟨Z1103,(R Z4790 u84 84),Z1103,Z1103⟩,⟨Z1575,(R Z5639 u90 90),Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z6755,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z405,Z3384,Z7546,Z405⟩,⟨Z1187,(R (R Z4942 u84 84) u96 96),Z1187,Z1187⟩,⟨(R u107 Z1815 107),(R Z5776 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z6860,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z617,Z3589,Z7668,Z617⟩,⟨Z1306,Z5294,Z1306,Z1306⟩,⟨Z1982,Z6068,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z7027,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2781 u126 126),Z7109,(R u65 Z21 65)⟩,⟨(R u78 Z712 78),Z3641,Z7708,(R u78 Z712 78)⟩,⟨Z1361,(R (R Z5338 u84 84) u126 126),Z1361,Z1361⟩,⟨Z2025,(R Z6244 u16 16),Z2025,Z2025⟩⟩,⟨⟨(R Z190 u84 84),Z2916,Z7281,(R Z190 u84 84)⟩,⟨(R u18 Z992 18),Z3875,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1468,(R Z5510 u90 90),Z1468,Z1468⟩,⟨Z2201,Z6574,Z2201,Z2201⟩⟩,⟨⟨Z350,Z3176,(R Z7381 u16 16),Z350⟩,⟨Z1136,(R (R Z4833 u90 90) u112 112),Z1136,Z1136⟩,⟨Z1609,(R Z5696 u126 126),Z1609,Z1609⟩,⟨(R u109 Z2325 109),Z6795,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z509 u90 90),Z3467,Z7583,(R Z509 u90 90)⟩,⟨Z1209,(R Z5031 u112 112),Z1209,Z1209⟩,⟨Z1866,(R (R Z5816 u126 126) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6904,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2817,(R Z7177 u16 16),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),Z3710,Z7761,(R Z749 u16 16)⟩,⟨Z1393,(R (R Z5374 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2051,(R Z6284 u16 16),Z2051,Z2051⟩⟩,⟨⟨(R u65 Z239 65),Z2971,(R Z7324 u16 16),(R u65 Z239 65)⟩,⟨Z1014,(R (R Z4432 u90 90) u96 96),Z1014,Z1014⟩,⟨Z1503,(R Z5571 u127 127),Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z6630,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z377 u16 16),(R u64 Z3277 64),Z7504,(R Z377 u16 16)⟩,⟨Z1155,Z4872,Z1155,Z1155⟩,⟨(R u64 Z1638 64),(R Z5730 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6815,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u107 Z558 107),Z3521,Z7625,(R u107 Z558 107)⟩,⟨Z1226,Z5223,Z1226,Z1226⟩,⟨Z1886,(R Z5858 u126 126),Z1886,Z1886⟩,⟨Z2651,Z6949,Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z2845 64),Z7210,(R u1 Z91 1)⟩,⟨(R (R Z828 u96 96) u112 112),Z3765,Z7788,(R (R Z828 u96 96) u112 112)⟩,⟨Z1414,(R (R Z5403 u84 84) u112 112),Z1414,Z1414⟩,⟨Z2072,Z6416,Z2072,Z2072⟩⟩,⟨⟨(R u78 Z287 78),Z3052,(R Z7341 u16 16),(R u78 Z287 78)⟩,⟨Z1090,(R Z4741 u96 96),Z1090,Z1090⟩,⟨Z1530,(R (R Z5614 u90 90) u96 96),Z1530,Z1530⟩,⟨(R u43 Z2243 43),Z6735,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z393,Z3326,Z7527,Z393⟩,⟨Z1175,Z4898,Z1175,Z1175⟩,⟨Z1770,(R Z5761 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z605,Z3560,Z7652,Z605⟩,⟨(R Z1276 u17 17),(R Z5266 u126 126),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z2681,Z6978,Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z160,Z2870,Z7248,Z160⟩,⟨Z941,Z3823,Z941,Z941⟩,⟨Z1431,(R Z5430 u127 127),Z1431,Z1431⟩,⟨(R Z2100 u112 112),Z6474,(R Z2100 u112 112),(R Z2100 u112 112)⟩⟩,⟨⟨Z330,Z3102,(R Z7362 u16 16),Z330⟩,⟨(R u18 Z1107 18),(R Z4795 u84 84),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1579,(R (R Z5644 u90 90) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z6760,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3394,Z7554,(R u65 Z440 65)⟩,⟨Z1191,(R (R Z4951 u84 84) u127 127),Z1191,Z1191⟩,⟨(R u107 Z1828 107),(R (R Z5780 u96 96) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z6865,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3602,Z7675,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1313,(R (R Z5305 u112 112) u126 126),Z1313,Z1313⟩,⟨Z1988,Z6118,Z1988,Z1988⟩,⟨Z2744,(R Z7055 u16 16),Z2744,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2785 u126 126),Z7131,(R u65 Z25 65)⟩,⟨(R u78 Z716 78),Z3671,Z7725,(R u78 Z716 78)⟩,⟨Z1377,(R (R Z5344 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2032,(R Z6252 u16 16),Z2032,Z2032⟩⟩,⟨⟨Z194,(R u113 Z2930 113),(R Z7311 u16 16),Z194⟩,⟨Z996,Z3884,Z996,Z996⟩,⟨Z1488,Z5521,Z1488,Z1488⟩,⟨Z2205,Z6582,Z2205,Z2205⟩⟩,⟨⟨Z354,(R u64 Z3265 64),(R Z7388 u16 16),Z354⟩,⟨(R Z1143 u82 82),(R Z4857 u126 126),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R Z1619 u96 96),(R Z5703 u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 Z2330 45),Z6799,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u43 Z522 43),Z3493,Z7593,(R u43 Z522 43)⟩,⟨Z1214,(R (R Z5056 u126 126) u127 127),Z1214,Z1214⟩,⟨Z1873,(R (R Z5830 u112 112) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z6918 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z2832,(R Z7181 u16 16),(R u18 (R u1 Z43 1) 18)⟩,⟨Z758,Z3716,Z7772,Z758⟩,⟨Z1398,(R (R Z5379 u84 84) u96 96),Z1398,Z1398⟩,⟨Z2057,Z6356,Z2057,Z2057⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z2995 u90 90) u126 126),(R Z7328 u16 16),(R Z268 u14 14)⟩,⟨(R Z1064 u17 17),(R (R Z4572 u96 96) u112 112),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1507,(R Z5584 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2230 107),Z6684,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z381,(R u64 Z3281 64),Z7510,Z381⟩,⟨Z1159,Z4879,Z1159,Z1159⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5742 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6822,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3538,Z7635,(R Z587 u16 16)⟩,⟨Z1237,(R Z5233 u126 126),Z1237,Z1237⟩,⟨Z1890,(R (R Z5864 u112 112) u126 126),Z1890,Z1890⟩,⟨Z2659,Z6960,Z2659,Z2659⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z2849 64),Z7227,(R u65 Z116 65)⟩,⟨(R u18 Z894 18),Z3794,Z7798,(R u18 Z894 18)⟩,⟨Z1419,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1419,Z1419⟩,⟨Z2078,Z6426,Z2078,Z2078⟩⟩,⟨⟨(R u78 Z291 78),(R u64 Z3070 64),(R Z7346 u16 16),(R u78 Z291 78)⟩,⟨Z1095,(R Z4750 u127 127),Z1095,Z1095⟩,⟨Z1541,(R (R Z5623 u90 90) u126 126),Z1541,Z1541⟩,⟨(R u43 Z2249 43),Z6740,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z397,Z3353,Z7533,Z397⟩,⟨Z1179,(R Z4902 u127 127),Z1179,Z1179⟩,⟨Z1775,(R (R Z5767 u96 96) u127 127),Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z6849,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z609,Z3572,Z7656,Z609⟩,⟨Z1292,(R (R Z5275 u96 96) u126 126),Z1292,Z1292⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u49 Z2700 49),Z7002,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨Z165,Z2878,Z7257,Z165⟩,⟨(R Z960 u17 17),Z3835,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1435,(R (R Z5441 u90 90) u126 126),Z1435,Z1435⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6498,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z334,(R u45 Z3108 45),(R Z7366 u16 16),Z334⟩,⟨Z1111,Z4809,Z1111,Z1111⟩,⟨Z1583,(R (R Z5649 u90 90) u127 127),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(R Z6767 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z459,Z3417,Z7559,Z459⟩,⟨Z1195,(R (R Z4986 u90 90) u112 112),Z1195,Z1195⟩,⟨Z1841,(R (R Z5784 u96 96) u126 126),Z1841,Z1841⟩,⟨(R u49 (R u18 Z2532 18) 49),Z6872,(R u49 (R u18 Z2532 18) 49),(R u49 (R u18 Z2532 18) 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3610,Z7685,(R u109 Z659 109)⟩,⟨Z1317,(R (R Z5312 u126 126) u127 127),Z1317,Z1317⟩,⟨Z1992,Z6140,Z1992,Z1992⟩,⟨Z2754,(R Z7060 u16 16),Z2754,Z2754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40918 ok40918)
