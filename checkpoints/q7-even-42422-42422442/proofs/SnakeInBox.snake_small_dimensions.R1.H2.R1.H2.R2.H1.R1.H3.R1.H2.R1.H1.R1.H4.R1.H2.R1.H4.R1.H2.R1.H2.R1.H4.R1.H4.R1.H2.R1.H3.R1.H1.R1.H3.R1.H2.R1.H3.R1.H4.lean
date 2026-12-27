import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29401 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958031) (lf 1144001175226662940) (lf 1958031) (lf 1958031)) (node (lf 5973286937) (lf 7822347340931912024140) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 1153055656971763762) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403029131) (lf 1135030262339436640) (lf 10403029131) (lf 10403029131)) (node (lf 12685107381) (lf 86864371712030) (lf 12685107381) (lf 12685107381)) (node (lf 141302345375905) (lf 738678308946083848) (lf 141302345375905) (lf 141302345375905)) (lf 3195173)) (node (node (lf 117108257235077) (lf 1008905279020367888) (lf 117108257235077) (lf 117108257235077)) (node (lf 7969930299079227113608) (lf 927840484519739432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 1098966279539032078) (lf 128108541542600) (lf 128108541542600)) (lf 3490139)) (node (node (lf 10551960982613777399822) (lf 954846689523728408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62127843434513) (lf 7379535397975390371892) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724904574675183108148) (lf 1062942981286101034) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 109964249595920))) (node (node (node (lf 872488965) (lf 138546786959395) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 116553870049308) (lf 1482805) (lf 1482805)) (node (lf 1007643) (lf 954876378217087054) (lf 1007643) (lf 1007643)) (node (lf 2105569) (lf 140753059151976) (lf 2105569) (lf 2105569))) (node (node (lf 81000834017446539126980612) (lf 1008889885857349648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1614019) (lf 7527082316872943042590) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 140746615619592) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 10671562903) (lf 109958679560208) (lf 10671562903) (lf 10671562903)) (node (lf 44535388872717) (lf 1135023662652096552) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 738671706507608084) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 1008921229322191048) (lf 9371864822732938641460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298262528114529304756) (lf 114361827065936) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 83567380365336))) (node (node (node (lf 11074183301) (lf 918841538850160698) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 927843783054671900) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321749) (lf 87970326142988) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 9346855575561) (lf 86864371630096) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670172896167502018) (lf 9298059819944828796958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 765699906978791436) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 88520954929301) (lf 1135023662652096528) (lf 88520954929301) (lf 88520954929301)) (node (lf 130305886822541) (lf 954865381221548076) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1098959680723943444) (lf 1957999) (lf 1957999)) (lf 3506545)) (node (node (lf 10847144904496058220550) (lf 9298059816646293913624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726248130400632852) (lf 9298059835337991585850) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599027) (lf 846770199440212004) (lf 16980599027) (lf 16980599027)) (lf 107214463729692))) (node (node (node (lf 40134926016521) (lf 954875284275494988) (lf 40134926016521) (lf 40134926016521)) (node (lf 1405154423310975000) (lf 1144026463994478620) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 140752455024682) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 116553870016528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729796874309) (lf 9371954882630858309662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1062952875548573708) (lf 16040911047) (lf 16040911047)) (lf 3539277)) (node (node (lf 3959676955) (lf 83570400133144) (lf 3959676955) (lf 3959676955)) (node (lf 131405666967695) (lf 1144026463994478636) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657386792662171728) (lf 1044925284241702948) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506557)) (node (node (lf 32438613270539) (lf 9298167903037351002136) (lf 32438613270539) (lf 32438613270539)) (node (lf 1777875) (lf 1144016568390123578) (lf 1777875) (lf 1777875)) (node (lf 139105067245805) (lf 140748628885542) (lf 139105067245805) (lf 139105067245805)) (lf 900827138461597726)))) (node (node (node (node (lf 1335429) (lf 107214866432044) (lf 1335429) (lf 1335429)) (node (lf 16040386703) (lf 112155286634524) (lf 16040386703) (lf 16040386703)) (node (lf 14564368537) (lf 9371873843126332932172) (lf 14564368537) (lf 14564368537)) (node (lf 140754603163870) (lf 127555966140472) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 11476885643) (lf 138551552344176) (lf 11476885643) (lf 11476885643)) (node (lf 138551150198964) (lf 810734797835304990) (lf 138551150198964) (lf 138551150198964)) (node (lf 9445746397715736690848) (lf 103364831543304) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162407)) (node (node (lf 954846693886673028) (lf 900822184887795728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663051) (lf 954865381221548072) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 738678309751390228) (lf 7449960491) (lf 7449960491)) (lf 3408225)) (node (node (lf 999887088878043278) (lf 900803493190008856) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 62128917192781) (lf 8264979113515059462196) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662549) (lf 103366039699506) (lf 16443662549) (lf 16443662549)) (lf 116561319460880))) (node (node (node (lf 2483134469) (lf 837768490630152227) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 139646432804892) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 9298167932724164952142) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 140753864458356) (lf 3227907) (lf 3227907))) (node (node (lf 13691363466) (lf 86863432089616) (lf 13691363466) (lf 13691363466)) (node (lf 46734412161093) (lf 810734801861902366) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1153035862943596552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277113)) (node (node (lf 1237139) (lf 954875276826345488) (lf 1237139) (lf 1237139)) (node (lf 100344237589254090412032012) (lf 138546787516456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 6567806583544469602324) (lf 68727060930637) (lf 68727060930637)) (lf 3342697)) (node (node (lf 29140078370853) (lf 9371756720948718764056) (lf 29140078370853) (lf 29140078370853)) (node (lf 123159329734856) (lf 9298086853637220974644) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443580633) (lf 134153036365940) (lf 16443580633) (lf 16443580633)) (lf 900827138058944536))) (node (node (node (lf 1006706695) (lf 1008913531397734458) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 1135009369000722460) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241820749) (lf 122608164175892) (lf 6241820749) (lf 6241820749)) (lf 3211535)) (node (node (lf 1224988445433233416) (lf 918821190502694928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1630279) (lf 9298077834343338311710) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 882793497290637324) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 119307817394325) (lf 1144037459110920208) (lf 119307817394325) (lf 119307817394325)) (node (lf 8707800064226900869260) (lf 1144016568389681196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995278) (lf 140750106034196) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3228021)) (node (node (lf 1892519) (lf 8265060162915189489688) (lf 1892519) (lf 1892519)) (node (lf 8117540287063797563540) (lf 9298077849736501100602) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 1153019372147982372) (lf 17114816747) (lf 17114816747)) (lf 113262784528412))) (node (node (node (lf 110511187370119) (lf 954876383787122766) (lf 110511187370119) (lf 110511187370119)) (node (lf 11585104751532957909018) (lf 1135020364117164060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 17181696188) (lf 778271) (lf 778271)) (lf 3391773)) (node (node (lf 46732801122323) (lf 98959536521232) (lf 46732801122323) (lf 46732801122323)) (node (lf 99135754527527676485877828) (lf 98959536521256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 8707745985290935238668) (lf 62129454243913) (lf 62129454243913)) (lf 3457359)) (node (node (lf 12550627475) (lf 6641539518842936737816) (lf 12550627475) (lf 12550627475)) (node (lf 8781650092566125265038) (lf 1135020364117164076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 140748495519780) (lf 7852679219) (lf 7852679219)) (lf 3408255)) (node (node (lf 15772115115) (lf 9372080980121890029592) (lf 15772115115) (lf 15772115115)) (node (lf 1728711) (lf 8265060189303468556360) (lf 1728711) (lf 1728711)) (node (lf 141304224719037) (lf 103365501976618) (lf 141304224719037) (lf 141304224719037)) (lf 1008913529518686238)))) (node (node (node (node (lf 1597575) (lf 116559171977260) (lf 1597575) (lf 1597575)) (node (lf 11289920815357093109794) (lf 7516520476) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1777865) (lf 9371900864724097204300) (lf 1777865) (lf 1777865)) (node (lf 17249067261) (lf 17180377144) (lf 17249067261) (lf 17249067261))) (node (node (lf 24740957888523) (lf 83565568262160) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548449) (lf 927828389891768350) (lf 1548449) (lf 1548449)) (node (lf 942115) (lf 1071944681372106760) (lf 942115) (lf 942115)) (lf 3309863)) (node (node (lf 954862087250813060) (lf 1008908577555300368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 13893214411) (lf 1135017065582231592) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 87970862792724) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 123705863954585) (lf 1008889885857513496) (lf 123705863954585) (lf 123705863954585)) (node (lf 53331750363153) (lf 7600959377255090946100) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 12617777208) (lf 16980549861) (lf 16980549861)) (lf 13087146000))) (node (node (node (lf 4630814725) (lf 927848737702264884) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 927840484519739420) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 9371954912317672259668) (lf 1826971) (lf 1826971)) (lf 3326211)) (node (node (lf 43432789811215) (lf 102258473926672) (lf 43432789811215) (lf 43432789811215)) (node (lf 97926681115943859833552900) (lf 7527109338470707314718) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 720657313635139596) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 1253401) (lf 1144026463994478608) (lf 1253401) (lf 1253401)) (node (lf 100344827939109294114897932) (lf 954862082686615596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 801722101290909716) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162479)) (node (node (lf 88255274414894044026257412) (lf 8264979098121896673304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1745107) (lf 9371900851529957670964) (lf 1745107) (lf 1745107)) (node (lf 16376463576) (lf 140751448309840) (lf 16376463576) (lf 16376463576)) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 927851487487967304) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574676) (lf 109958679560220) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241755165) (lf 14966587448) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 1225023080250834952) (lf 86868935032848) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6912794631) (lf 927828392173748254) (lf 6912794631) (lf 6912794631)) (node (lf 9003074085041038983332) (lf 1098966279404814348) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539273)) (node (node (lf 972861642219094152) (lf 711652306021744664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1695823) (lf 109958679560236) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 1153052356423565332) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3449251)) (node (node (lf 31338833174537) (lf 7822347312344609701912) (lf 31338833174537) (lf 31338833174537)) (node (lf 729171) (lf 8265096210403906191418) (lf 729171) (lf 729171)) (node (lf 9372081034555501134010) (lf 103365099372580) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 13087146012))) (node (node (node (lf 109960357789828) (lf 1008922875703066708) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916399648923) (lf 1135023662652096540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 720652915320127496) (lf 1826975) (lf 1826975)) (lf 3522845)) (node (node (lf 46730922074117) (lf 116553870049296) (lf 46730922074117) (lf 46730922074117)) (node (lf 114912455614601) (lf 113254932512808) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 1153051256375050252) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375445)) (node (node (lf 10478164980977407000588) (lf 7600770210677578252312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412365) (lf 1135023662652096556) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126034063570387122) (lf 1062940782262845478) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 139651063988259)) (node (node (lf 59926403964941) (lf 837756396002066460) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630359) (lf 927851481917931592) (lf 1630359) (lf 1630359)) (node (lf 9445872513900345131196) (lf 103366038847538) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1134993975838007326)))) (node (node (node (node (lf 1335443) (lf 123151745310764) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 102258474057756) (lf 16308936883) (lf 16308936883)) (node (lf 1007709) (lf 1135019264605814860) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 17181409342) (lf 17249067233) (lf 17249067233))) (node (node (lf 42334217707533) (lf 900803493189845008) (lf 42334217707533) (lf 42334217707533)) (node (lf 17181409440) (lf 1134993975837818910) (lf 17181409440) (lf 17181409440)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 1677910023) (lf 918844280247222288) (lf 1677910023) (lf 1677910023)) (node (lf 13893197963) (lf 954876376337989672) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1071944682177413140) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 303139) (lf 6862999526919656341528) (lf 303139) (lf 303139)) (node (lf 114912858317001) (lf 7822338320538517733428) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547829) (lf 134151156957240) (lf 16443547829) (lf 16443547829)) (lf 878288798956634136))) (node (node (node (lf 13221568645) (lf 107214464221236) (lf 13221568645) (lf 13221568645)) (node (lf 103915996995749) (lf 1135006070465789980) (lf 103915996995749) (lf 103915996995749)) (node (lf 1663131) (lf 1135030259722092640) (lf 1663131) (lf 1663131)) (lf 3227913)) (node (node (lf 13892706443) (lf 123151744991248) (lf 13892706443) (lf 13892706443)) (node (lf 117111478853765) (lf 9297996769550045495326) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 9002677717688710758412) (lf 7852564517) (lf 7852564517)) (lf 3277119)) (node (node (lf 10330573011789929414664) (lf 1135020364117164048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114912724033677) (lf 1144013269854748716) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371817700) (lf 103364025581588) (lf 138554371817700) (lf 138554371817700)) (lf 3375473)) (node (node (lf 1026919682161262724) (lf 7527172385566955733016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1744981) (lf 1135006070466281524) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 1099009161700474990) (lf 8389615675) (lf 8389615675)) (lf 107212987154460))) (node (node (node (lf 1122313) (lf 1135017070347386952) (lf 1122313) (lf 1122313)) (node (lf 11946737814) (lf 954875276826345500) (lf 11946737814) (lf 11946737814)) (node (lf 16980386013) (lf 17181696160) (lf 16980386013) (lf 16980386013)) (lf 3391763)) (node (node (lf 10134659219) (lf 98959536488464) (lf 10134659219) (lf 10134659219)) (node (lf 15503843527) (lf 9298113863140357341214) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118569510) (lf 103363488710668) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375437)) (node (node (lf 2080612379) (lf 837753097467166744) (lf 2080612379) (lf 2080612379)) (node (lf 100948774286038799349235726) (lf 954875276826345516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 801730904363253796) (lf 62129722695761) (lf 62129722695761)) (lf 3391869)) (node (node (lf 57728185999397) (lf 954846691403137048) (lf 57728185999397) (lf 57728185999397)) (node (lf 680007) (lf 1008908578629353530) (lf 680007) (lf 680007)) (node (lf 1711436586065756252) (lf 1098981674178215972) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 89620801224734))) (node (node (node (lf 2885787659) (lf 1135023667417153620) (lf 2885787659) (lf 2885787659)) (node (lf 846779546229620890) (lf 1144037459110920220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457348696) (lf 720657313366704136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 46732801187861) (lf 139646432804880) (lf 46732801187861) (lf 46732801187861)) (node (lf 128106595131529) (lf 138546786959400) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 1153002877996924942) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490133)) (node (node (lf 1279072873654419468) (lf 9297870665461944008728) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 62127843434569) (lf 1144037459110920236) (lf 62127843434569) (lf 62127843434569)) (node (lf 64329148440629) (lf 93469226237994) (lf 64329148440629) (lf 64329148440629)) (lf 10939105296)) (node (node (lf 1400975) (lf 954849988058529820) (lf 1400975) (lf 1400975)) (node (lf 5973385289) (lf 9371900862525073948744) (lf 5973385289) (lf 5973385289)) (node (lf 9445872510601273245884) (lf 103366038896690) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 10939105320))))) (node (node (node (node (node (lf 1106053) (lf 139651063988264) (lf 1106053) (lf 1106053)) (node (lf 11476983951) (lf 2953117724) (lf 11476983951) (lf 11476983951)) (node (lf 15101272277) (lf 8265069198701746569292) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 12616974392) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11476770955) (lf 1135030264486920288) (lf 11476770955) (lf 11476770955)) (node (lf 16980091067) (lf 1008893184392364062) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191888) (lf 765699906710355976) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227941)) (node (node (lf 117110136316053) (lf 98963563118608) (lf 117110136316053) (lf 117110136316053)) (node (lf 8560226109437932765320) (lf 1008905279020367912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 140750105985038) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 10551960982613777367054) (lf 1134990677302902808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750395977) (lf 7527109350565335220276) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676543674628493180980) (lf 1098971778305130538) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 112163272884240))) (node (node (node (lf 2483101701) (lf 138549404860460) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579237) (lf 123151745122332) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608356753915930) (lf 9298113889528636407886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 1099008064067895404) (lf 3162371) (lf 3162371))) (node (node (lf 81000834017453136196747268) (lf 83570400100368) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1630403) (lf 7600869293167915466782) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1044938476770623496) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 10268893319) (lf 1135017065582231568) (lf 10268893319) (lf 10268893319)) (node (lf 59928820162573) (lf 1144030862041055272) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712141) (lf 846766899831537684) (lf 62129722712141) (lf 62129722712141)) (lf 3211625)) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 114912791199944) (lf 7822347327737772490804) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800691) (lf 127555966599272) (lf 8523800691) (lf 8523800691)) (lf 107212584615960))) (node (node (node (lf 13221666949) (lf 927848738104918074) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573461) (lf 954865381221548060) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321741) (lf 140752454778892) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 44531361898509) (lf 810734797835190288) (lf 44531361898509) (lf 44531361898509)) (node (lf 8412634141899923931268) (lf 7822338308443889827870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 801728703997820940) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 84122774184073) (lf 1144030862041055248) (lf 84122774184073) (lf 84122774184073)) (node (lf 130306960629901) (lf 1008908577555300396) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574827) (lf 140747420925972) (lf 69826572574827) (lf 69826572574827)) (lf 3539313)) (node (node (lf 10847144904496058220550) (lf 9371846792941266337816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726246480931749908) (lf 7822338323837052616762) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980599019) (lf 801730897383931940) (lf 16980599019) (lf 16980599019)) (lf 107214866432028))) (node (node (node (lf 40134926082057) (lf 112163273179212) (lf 40134926082057) (lf 40134926082057)) (node (lf 171527639564328) (lf 954876376337989660) (lf 171527639564328) (lf 171527639564328)) (node (lf 794719) (lf 17181409363) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 1220629) (lf 123151745089552) (lf 1220629) (lf 1220629)) (node (lf 44535120437257) (lf 1134993975838375966) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 140750105968652) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 10671579283) (lf 1134990677302804504) (lf 10671579283) (lf 10671579283)) (node (lf 8781650092566125297862) (lf 954876376337989676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138960) (lf 1062939682751217700) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539325)) (node (node (lf 10994736873683535806474) (lf 9371954879332323426328) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1827033) (lf 9372080998813587701818) (lf 1827033) (lf 1827033)) (node (lf 139105067245757) (lf 140750106181670) (lf 139105067245757) (lf 139105067245757)) (lf 918841536971112478)))) (node (node (node (node (lf 1597573) (lf 112161125400620) (lf 1597573) (lf 1597573)) (node (lf 130853293572238) (lf 113254932480028) (lf 130853293572238) (lf 130853293572238)) (node (lf 15101272265) (lf 8265096220299510841420) (lf 15101272265) (lf 15101272265)) (node (lf 1153061709118554334) (lf 129754989428792) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 13624500363) (lf 1144052856904466556) (lf 13624500363) (lf 13624500363)) (node (lf 69823216705567) (lf 837756396002181150) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 936836692550746120) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 954862087250813074) (lf 918836583665713168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 5302231115) (lf 1135009369000722472) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 747685509006147604) (lf 7181262891) (lf 7181262891)) (lf 3440993)) (node (node (lf 999887088878010510) (lf 918817891967926296) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 53331750395921) (lf 837768494254080052) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 1044932980823097394) (lf 16443662517) (lf 16443662517)) (lf 123156241842192))) (node (node (node (lf 4630618117) (lf 837768497676632116) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 837768490630152220) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 1144027563506401358) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 1153051260938453072) (lf 3252619) (lf 3252619))) (node (node (lf 13691363460) (lf 2684583952) (lf 13691363460) (lf 13691363460)) (node (lf 97926681115943860034904130) (lf 9297969747952281223198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 1153051256106614792) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 10671546503) (lf 1008918473160097808) (lf 10671546503) (lf 10671546503)) (node (lf 100344827885064449117683724) (lf 837768490630152236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 765693304271880212) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 29139809902597) (lf 7379535382582227583000) (lf 29139809902597) (lf 29139809902597)) (node (lf 696403) (lf 8265096207105371308084) (lf 696403) (lf 696403)) (node (lf 140753864818904) (lf 17181409440) (lf 140753864818904) (lf 140753864818904)) (lf 918841536568459288))) (node (node (node (lf 2617319431) (lf 107214866874426) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 1144016568389681180) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369941) (lf 140751649538068) (lf 8389369941) (lf 8389369941)) (lf 3293455)) (node (node (lf 10035389073414974177288) (lf 927828389891653648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 5302198343) (lf 9371864810638310735902) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1044923083876270092) (lf 16443547845) (lf 16443547845)) (lf 3408201)) (node (node (lf 119307817394313) (lf 138546787516432) (lf 119307817394313) (lf 119307817394313)) (node (lf 8707854109071898132620) (lf 918844280247222316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 8781587009179482718228) (lf 17114718443) (lf 17114718443)) (lf 3277173)) (node (node (lf 31338833174565) (lf 918817894384107544) (lf 31338833174565) (lf 31338833174565)) (node (lf 9003002018649834406036) (lf 9371864826031473524794) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816699) (lf 103365099323428) (lf 17114816699) (lf 17114816699)) (lf 116559171977244))) (node (node (node (lf 110511187370117) (lf 1008919579315667022) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104751532957843482) (lf 1144027563506122780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 17181696062) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 15944596496389) (lf 102258474057744) (lf 15944596496389) (lf 15944596496389)) (node (lf 99135754527527676485877768) (lf 102258474057768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243881) (lf 1153029266142167052) (lf 62129454243881) (lf 62129454243881)) (lf 3539279)) (node (node (lf 12550627467) (lf 6862900447727854010392) (lf 12550627467) (lf 12550627467)) (node (lf 8781650092016033906830) (lf 1144027563506122796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 91270202982438) (lf 16846332147) (lf 16846332147)) (lf 3473791)) (node (node (lf 1053944578863022218) (lf 86864103194652) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728663) (lf 918844282663174216) (lf 1728663) (lf 1728663)) (node (lf 139104664527037) (lf 1098971775351849002) (lf 139104664527037) (lf 139104664527037)) (lf 107212987826206)))) (node (node (node (node (lf 1204363) (lf 116561319460908) (lf 1204363) (lf 1204363)) (node (lf 11289920812058490978322) (lf 138546786926620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14564270233) (lf 1008918474234003532) (lf 14564270233) (lf 14564270233)) (node (lf 17249067261) (lf 1099008059235991608) (lf 17249067261) (lf 17249067261))) (node (node (lf 15944059559941) (lf 83565836697616) (lf 15944059559941) (lf 15944059559941)) (node (lf 2105533) (lf 954849988058644510) (lf 2105533) (lf 2105533)) (node (lf 106994141370981130044981282) (lf 1098966279136378888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 1237015) (lf 102262098051088) (lf 1237015) (lf 1237015)) (node (lf 15772262603) (lf 954875276826345512) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 103364831641620) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 15100813471) (lf 83570400264216) (lf 15100813471) (lf 15100813471)) (node (lf 62127843385361) (lf 8265042163909842763828) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549845) (lf 10737926200) (lf 16980549845) (lf 16980549845)) (lf 138551552344080))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 954862082686615580) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 1135023662652325972) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 9961593089371192508422) (lf 112155286536208) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 117111747322053) (lf 7822257243650597011486) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 6567707499954620760076) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 31337759285257) (lf 954876376337989648) (lf 31337759285257) (lf 31337759285257)) (node (lf 130306155323595) (lf 1008905279020367916) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 8707664924895688933396) (lf 139104127639757) (lf 139104127639757)) (lf 3244399)) (node (node (lf 98967120789636) (lf 837753101091291160) (lf 98967120789636) (lf 98967120789636)) (node (lf 1728707) (lf 1008905280094470196) (lf 1728707) (lf 1728707)) (node (lf 17181769944) (lf 1062977066146562152) (lf 17181769944) (lf 17181769944)) (lf 107212585173016))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 1135017065582231580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 14161510560) (lf 8389369885) (lf 8389369885)) (lf 3457297)) (node (node (lf 1204243) (lf 1134993975837704208) (lf 1204243) (lf 1204243)) (node (lf 13893181639) (lf 9298086841542593069086) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 140748226920460) (lf 7449944167) (lf 7449944167)) (lf 3162443)) (node (node (lf 972865490711134344) (lf 83565568294936) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 61028331806795) (lf 1135017065582231596) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946281) (lf 1153055654958497812) (lf 62129856946281) (lf 62129856946281)) (lf 3187075)) (node (node (lf 57728185999399) (lf 927825093638864920) (lf 57728185999399) (lf 57728185999399)) (node (lf 729159) (lf 954865383100809274) (lf 729159) (lf 729159)) (node (lf 2072701) (lf 936852087592583204) (lf 2072701) (lf 2072701)) (lf 138549404860444))) (node (node (node (lf 109961364447366) (lf 1008922877850550356) (lf 109961364447366) (lf 109961364447366)) (node (lf 138001394393267) (lf 1144030862041055260) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 846753704886501384) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 46732801155093) (lf 123151745122320) (lf 46732801155093) (lf 46732801155093)) (node (lf 128106595147913) (lf 116553870049320) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 1153052355886694412) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391829)) (node (node (lf 1279072873654468628) (lf 7822131139562495524888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 62127843434573) (lf 1144030862041055276) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 1098969579281874982) (lf 2007157) (lf 2007157)) (lf 107212584452112)) (node (node (lf 59926403915789) (lf 900806791724777500) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917878626533526) (lf 9298086864632337252424) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9445872513900345000124) (lf 1062947375842525234) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135014319085289502)))) (node (node (node (node (lf 1597587) (lf 123158389325868) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 109955994976284) (lf 12550824083) (lf 12550824083)) (node (lf 761883) (lf 1144026463994773580) (lf 761883) (lf 761883)) (node (lf 17249050849) (lf 140750643232836) (lf 17249050849) (lf 17249050849))) (node (node (lf 42334217805837) (lf 918817891967762448) (lf 42334217805837) (lf 42334217805837)) (node (lf 1597507) (lf 1144001175226777630) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 846767998537875464) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 2080563219) (lf 927851479636181008) (lf 2080563219) (lf 2080563219)) (node (lf 1679437) (lf 1008919572671741992) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1098966279941685268) (lf 15772246187) (lf 15772246187)) (lf 3359079)) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 123709085573325) (lf 8265060178308352278580) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443416757) (lf 17181179960) (lf 16443416757) (lf 16443416757)) (lf 107212584583192))) (node (node (node (lf 10000375941) (lf 1135014320561684532) (lf 10000375941) (lf 10000375941)) (node (lf 103915996995733) (lf 1144013269854748700) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056347) (lf 1144037459111051360) (lf 2056347) (lf 2056347)) (lf 3293449)) (node (node (lf 10671480967) (lf 7516422160) (lf 10671480967) (lf 10671480967)) (node (lf 125908377247941) (lf 7527172388865490616350) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1153002877862707212) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 1144027563506122768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 130306960662733) (lf 900822184887795756) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 81368021663764) (lf 130307833233612) (lf 130307833233612)) (lf 3408241)) (node (node (lf 1026919682161262724) (lf 7600959361861928157208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327135043605) (lf 1144013269855240244) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833459) (lf 140753461575790) (lf 8523833459) (lf 8523833459)) (lf 13086556188))) (node (node (node (lf 13745036271623) (lf 1144024269602144328) (lf 13745036271623) (lf 13745036271623)) (node (lf 1360022) (lf 1008918473160097820) (lf 1360022) (lf 1360022)) (node (lf 14832804045) (lf 122608164306980) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 10403094675) (lf 109955994943504) (lf 10403094675) (lf 10403094675)) (node (lf 13893165191) (lf 9371900839435329765406) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 140746884055052) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 1946378259) (lf 918817891967795224) (lf 1946378259) (lf 1946378259)) (node (lf 100949364644900102929465358) (lf 1008918473160097836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 90170691354660) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3416479)) (node (node (lf 57727112224777) (lf 9298113859841822457880) (lf 57727112224777) (lf 57727112224777)) (node (lf 974919) (lf 9298167921729048674362) (lf 974919) (lf 974919)) (node (lf 1711436586065690716) (lf 140750106165284) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 107212987269150))) (node (node (node (lf 2885804043) (lf 1144030866671910996) (lf 2885804043) (lf 2885804043)) (node (lf 1126003273486450858) (lf 138546787516444) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585320401457348688) (lf 666607515399782408) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 83418980840614172431630340) (lf 837768490630152208) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 128107668971721) (lf 139646432804904) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960214593576) (lf 738678309348737038) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3539285)) (node (node (lf 1302559) (lf 9371657641756916432920) (lf 1302559) (lf 1302559)) (node (lf 44535523123217) (lf 138546787516460) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329300565) (lf 103365502828586) (lf 68727329300565) (lf 68727329300565)) (lf 13086588944)) (node (node (lf 1958059) (lf 1008893184392282140) (lf 1958059) (lf 1958059)) (node (lf 5973385241) (lf 1008916275210747976) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1098981675117740082) (lf 2089087) (lf 2089087)) (lf 4496654376))))) (node (node (node (node (node (lf 1138821) (lf 107214463729708) (lf 1138821) (lf 1138821)) (node (lf 16040419495) (lf 98959536488476) (lf 16040419495) (lf 16040419495)) (node (lf 14564368585) (lf 927853680941187148) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 107764756545592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13624254603) (lf 1144037463741677664) (lf 13624254603) (lf 13624254603)) (node (lf 139100906021045) (lf 86868935114782) (lf 139100906021045) (lf 139100906021045)) (node (lf 8302034753247350751392) (lf 801728703729385480) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309861)) (node (node (lf 117110136283269) (lf 1135006070465789968) (lf 117110136283269) (lf 117110136283269)) (node (lf 8560262138234951729288) (lf 1135006070465789992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8707800029585975410702) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 810731499300421656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 62127843418185) (lf 7600896326860307644468) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936101521842143284) (lf 140748898172970) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 113262784528400))) (node (node (node (lf 4630585349) (lf 138551552344108) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579221) (lf 7516553244) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 9371900865823608832078) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 140753327587436) (lf 3187075) (lf 3187075))) (node (node (lf 9463480452) (lf 1134990677302771728) (lf 9463480452) (lf 9463480452)) (node (lf 1663171) (lf 7822230222052832739358) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 140750105935880) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 1253527) (lf 1144024264971190288) (lf 1253527) (lf 1253527)) (node (lf 59928551661581) (lf 1135030259721961512) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 9002749779680795328532) (lf 68727060930661) (lf 68727060930661)) (lf 3228009)) (node (node (lf 1400995) (lf 810731503327019032) (lf 1400995) (lf 1400995)) (node (lf 123159329751244) (lf 8265069185507607035956) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800679) (lf 129754989854828) (lf 8523800679) (lf 8523800679)) (lf 878300893584719896))) (node (node (node (lf 13221798021) (lf 954865386523361338) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 1008908577555300380) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389402717) (lf 1004392886386851854) (lf 8389402717) (lf 8389402717)) (lf 3293453)) (node (node (lf 44531361898505) (lf 837756396002066448) (lf 44531361898505) (lf 44531361898505)) (node (lf 8412670170696942895236) (lf 8265060166213724373022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 87970325921804) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 88520954929289) (lf 123152819290128) (lf 88520954929289) (lf 88520954929289)) (node (lf 8707854109071898132676) (lf 102262098051116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 103364025630740) (lf 69826572574823) (lf 69826572574823)) (lf 3178869)) (node (node (lf 1324114368157466630) (lf 7600977376260437671960) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 134704470204565) (lf 8265060181606887161914) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 846774597486788644) (lf 16980598971) (lf 16980598971)) (lf 109964249595932))) (node (node (node (lf 79791760533807327459983364) (lf 1135019269370642508) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 17181597884) (lf 778319) (lf 778319)) (lf 3522841)) (node (node (lf 46730922074131) (lf 7516520464) (lf 46730922074131) (lf 46730922074131)) (node (lf 57729259970569) (lf 1144001175227334686) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 882782497342472204) (lf 15503777959) (lf 15503777959)) (lf 3408207)) (node (node (lf 10671579275) (lf 1143997876691763224) (lf 10671579275) (lf 10671579275)) (node (lf 8191291231262545068174) (lf 1008919572671741996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792527921232) (lf 1071946882005975076) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3359103)) (node (node (lf 10994736881380117200906) (lf 1134990677303492632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1777863) (lf 7600977402648716738632) (lf 1777863) (lf 1777863)) (node (lf 139105067180221) (lf 801734195918815274) (lf 139105067180221) (lf 139105067180221)) (lf 927848736225869854)))) (node (node (node (node (lf 1138823) (lf 112163272884268) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 116553870016540) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 954875278705459276) (lf 1843417) (lf 1843417)) (node (lf 140754603065566) (lf 134153036005432) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1155085) (lf 83564762955792) (lf 1155085) (lf 1155085)) (node (lf 174826577149982) (lf 900806791724892190) (lf 174826577149982) (lf 174826577149982)) (node (lf 876647) (lf 1044923083607834632) (lf 876647) (lf 876647)) (lf 3227943)) (node (node (lf 7822230218758660702340) (lf 927843783054671888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 5302214667) (lf 954873077803057192) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 765699907515662356) (lf 16040960235) (lf 16040960235)) (lf 3473761)) (node (node (lf 999886538786652302) (lf 927825091356885016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 62127843418129) (lf 9297996781644673400884) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664576213) (lf 1098976176351641650) (lf 139104664576213) (lf 139104664576213)) (lf 123158389325840))) (node (node (node (lf 2483200005) (lf 837768491234181172) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412501) (lf 900818886352863260) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 1008922872280514644) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1153052360450097232) (lf 3293443) (lf 3293443))) (node (node (lf 1171471) (lf 2953019408) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 9371756724247253647390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1153052355618258952) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 1302679) (lf 112157702848528) (lf 1302679) (lf 1302679)) (node (lf 100344827939109294114947084) (lf 918833285130780716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9002776801278559600660) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 7527109335172172431384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 954862084565925940) (lf 680003) (lf 680003)) (node (lf 17181868264) (lf 17181179966) (lf 17181868264) (lf 17181868264)) (lf 927848735823216664))) (node (node (node (lf 2617368583) (lf 1135014320964337722) (lf 2617368583) (lf 2617368583)) (node (lf 846776247694688404) (lf 918844280247222300) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241820701) (lf 140752454844436) (lf 6241820701) (lf 6241820701)) (lf 3326223)) (node (node (lf 1225023080250851340) (lf 954849988058529808) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4899528711) (lf 7822347315643144585246) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 1062937482385784844) (lf 16443547813) (lf 16443547813)) (lf 3424585)) (node (node (lf 720660063086346376) (lf 139646433361936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8707854107422429315212) (lf 954873077803057196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 9003074038853966594068) (lf 17114718439) (lf 17114718439)) (lf 3309941)) (node (node (lf 22542605918217) (lf 9298077831044803428376) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 7822347331036307374138) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 1098968476816965668) (lf 16846315707) (lf 16846315707)) (lf 116561319460892))) (node (node (node (lf 83572078723204) (lf 1135020368882270286) (lf 83572078723204) (lf 83572078723204)) (node (lf 11585104749883086422042) (lf 1008922871206674460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827023) (lf 1071979320820219984) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 29139004497941) (lf 109955994976272) (lf 29139004497941) (lf 29139004497941)) (node (lf 99135754527527676485861384) (lf 109955994976296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227529) (lf 1153035863212032012) (lf 62129454227529) (lf 62129454227529)) (lf 3178833)) (node (node (lf 837756402512576650) (lf 7379409281792660979736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1712209) (lf 1008922871206674476) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 103365234393126) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 24741897609229) (lf 86864371630108) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827015) (lf 9298077857433082495048) (lf 1827015) (lf 1827015)) (node (lf 139104127525053) (lf 1062952877561839658) (lf 139104127525053) (lf 139104127525053)) (lf 1134993975837745182)))) (node (node (node (node (lf 1335435) (lf 123151745122339) (lf 1335435) (lf 1335435)) (node (lf 12550840499) (lf 139646432772124) (lf 12550840499) (lf 12550840499)) (node (lf 1777817) (lf 9298167931624653324364) (lf 1777817) (lf 1777817)) (node (lf 17249067233) (lf 140753863868472) (lf 17249067233) (lf 17249067233))) (node (node (lf 24740957921293) (lf 810731499300257808) (lf 24740957921293) (lf 24740957921293)) (node (lf 17248526497) (lf 1008893184392396830) (lf 17248526497) (lf 17248526497)) (node (lf 1892581) (lf 140748226887688) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 1677910035) (lf 1135009369000722448) (lf 1677910035) (lf 1677910035)) (node (lf 13758980235) (lf 1008918473160097832) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1044923084413141012) (lf 16846282987) (lf 16846282987)) (lf 3195235)) (node (node (lf 15100813465) (lf 1134990677302935576) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192721) (lf 900818889037381684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549813) (lf 127554087092280) (lf 16980549813) (lf 16980549813)) (lf 139651063988240))) (node (node (node (lf 10000343173) (lf 1008905283517022260) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 1008905279020367900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 1144030862041284692) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 9961593097067773902854) (lf 113254932381712) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 112713432342661) (lf 8264979101420431556638) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 666609714423037964) (lf 7315693605) (lf 7315693605)) (lf 3211583)) (node (node (lf 48932092846101) (lf 1008919572671741968) (lf 48932092846101) (lf 48932092846101)) (node (lf 130305886871693) (lf 98963563118636) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 9002812830075578630164) (lf 139104127590605) (lf 139104127590605)) (lf 3285391)) (node (node (lf 125356406513826) (lf 9297996766251510611992) (lf 125356406513826) (lf 125356406513826)) (node (lf 1990867) (lf 9298167918430513791028) (lf 1990867) (lf 1990867)) (node (lf 2056315) (lf 1099005863165591656) (lf 2056315) (lf 2056315)) (lf 1135014318682636312))) (node (node (node (lf 11208351879) (lf 1008916280780783688) (lf 11208351879) (lf 11208351879)) (node (lf 1458342) (lf 1144024264971190300) (lf 1458342) (lf 1458342)) (node (lf 15101305045) (lf 14966816928) (lf 15101305045) (lf 15101305045)) (lf 3490065)) (node (node (lf 3422724115) (lf 1144001175226662928) (lf 3422724115) (lf 3422724115)) (node (lf 15503794375) (lf 8265096195010743402526) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 846766899294666764) (lf 7047274535) (lf 7047274535)) (lf 3195211)) (node (node (lf 972865490711117960) (lf 83565836730392) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 61028331806735) (lf 1144024264971190316) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 747687708834709540) (lf 62129856946257) (lf 62129856946257)) (lf 3219847)) (node (node (lf 57727112241161) (lf 9298086838244058185752) (lf 57727112241161) (lf 57727112241161)) (node (lf 974937) (lf 9298113878533520130106) (lf 974937) (lf 974937)) (node (lf 14020088513050675347548) (lf 1044938478649671716) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 138551552344092))) (node (node (node (lf 109961364447364) (lf 116561319690324) (lf 109961364447364) (lf 109961364447364)) (node (lf 103916399583387) (lf 123152819290140) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 1152998479547695112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 29139004465157) (lf 7516553232) (lf 29139004465157) (lf 29139004465157)) (node (lf 128107132035269) (lf 123151745122344) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 720657313769357326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 1279072873654468620) (lf 8264852997332330070040) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535523155985) (lf 123152819290156) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329415253) (lf 140748629737510) (lf 68727329415253) (lf 68727329415253)) (lf 13086457872)) (node (node (lf 1351139264859242508) (lf 918821190502694940) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1777753) (lf 954873079682203720) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 1098976173398360114) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1144021518340046878)))) (node (node (node (node (lf 7158066364012550996100) (lf 10939662380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308986035) (lf 112155286667292) (lf 16308986035) (lf 16308986035)) (node (lf 1007691) (lf 9372081008709192351820) (lf 1007691) (lf 1007691)) (node (lf 2105597) (lf 1062963873886077008) (lf 2105597) (lf 2105597))) (node (node (lf 80999653353768227677749252) (lf 927825091356721168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 565315) (lf 6862999530218191224862) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1153012773199069192) (lf 1925351) (lf 1925351)) (lf 3260715)) (node (node (lf 2080563207) (lf 954873077803057168) (lf 2080563207) (lf 2080563207)) (node (lf 42336231399437) (lf 1008922871206674472) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 140748226986004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457383)) (node (node (lf 352291) (lf 7527082313574408159256) (lf 352291) (lf 352291)) (node (lf 123709085573321) (lf 918833287546896436) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664461525) (lf 12617777214) (lf 139104664461525) (lf 139104664461525)) (lf 83565836787736))) (node (node (node (lf 11074117765) (lf 1144021519816441908) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460787) (lf 900822184887795740) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956932425629850) (lf 9372081019704308629600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 13892837519) (lf 138546786828304) (lf 13892837519) (lf 13892837519)) (node (lf 117111747289221) (lf 7822320294045380313118) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 738678309214519308) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 10330573028832560988168) (lf 1008922871206674448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 121510062301325) (lf 918836583665713196) (lf 121510062301325) (lf 121510062301325)) (node (lf 138554371817676) (lf 1062930883168108564) (lf 138554371817676) (lf 138554371817676)) (lf 3457393)) (node (node (lf 1368103) (lf 7822320290746845429784) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400632900) (lf 9372080995515052818484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833403) (lf 846768000416923684) (lf 8523833403) (lf 8523833403)) (lf 2953076764))) (node (node (node (lf 22541666230281) (lf 927853686511222860) (lf 22541666230281) (lf 22541666230281)) (node (lf 11946737814) (lf 112157702848540) (lf 11946737814) (lf 11946737814)) (node (lf 16980353237) (lf 1062972118612672548) (lf 16980353237) (lf 16980353237)) (lf 3293461)) (node (node (lf 12013707411) (lf 112155286634512) (lf 12013707411) (lf 12013707411)) (node (lf 8486430125394151096454) (lf 1008893185466564638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 882808890453426188) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 1946378251) (lf 927825091356753944) (lf 1946378251) (lf 1946378251)) (node (lf 100949364644900102929432590) (lf 112157702848556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657386792662171752) (lf 103365100175396) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3441021)) (node (node (lf 57728185999369) (lf 9371900836136794882072) (lf 57728185999369) (lf 57728185999369)) (node (lf 581655) (lf 9371954898024021098554) (lf 581655) (lf 581655)) (node (lf 14020088513050675347548) (lf 1153055656032239652) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 878300893987373086))) (node (node (node (lf 5033517067) (lf 123156241973344) (lf 5033517067) (lf 5033517067)) (node (lf 1126003273486450842) (lf 139646433361948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585320401457315920) (lf 8781316786604770230280) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)) (node (node (lf 117108257235091) (lf 918833285130780688) (lf 117108257235091) (lf 117108257235091)) (node (lf 128107132035209) (lf 837768490630152232) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 103364831592462) (lf 15638257865) (lf 15638257865)) (lf 3359067)) (node (node (lf 10551960965571011592206) (lf 83565836828696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62128917192783) (lf 139646433361964) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 882798996190953514) (lf 68727329169461) (lf 68727329169461)) (lf 107214463729680)) (node (node (lf 1368207) (lf 86868935032860) (lf 1368207) (lf 1368207)) (node (lf 6510288969) (lf 1135017065582559304) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 140750106279986) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 13086588968))))) (node (node (node (node (node (lf 1204357) (lf 102258474057763) (lf 1204357) (lf 1204357)) (node (lf 16040419471) (lf 102258474024988) (lf 16040419471) (lf 16040419471)) (node (lf 1777877) (lf 9298086866831360507980) (lf 1777877) (lf 1777877)) (node (lf 1153061709118554334) (lf 114361826410552) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10403045515) (lf 138549404860528) (lf 10403045515) (lf 10403045515)) (node (lf 16980091061) (lf 1134993975837786142) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191840) (lf 87970057486344) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326245)) (node (node (lf 810731505810817156) (lf 1144013269854748688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8560262142083443753096) (lf 918836583665713192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1153035863346249742) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 999887088878043286) (lf 837753097467297816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535388905489) (lf 7822257255745224917044) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549875) (lf 97867272749106) (lf 16980549875) (lf 16980549875)) (lf 116559171977232))) (node (node (node (lf 1409392645) (lf 139651063988268) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864371) (lf 138546786959388) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 1008919573745631310) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 140753461805166) (lf 3195139) (lf 3195139))) (node (node (lf 112159649513604) (lf 1143997876691730448) (lf 112159649513604) (lf 112159649513604)) (node (lf 1613893) (lf 8264952079822667284510) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 140746615668744) (lf 1990851) (lf 1990851)) (lf 3178809)) (node (node (lf 10671546515) (lf 927853678659469328) (lf 10671546515) (lf 10671546515)) (node (lf 100344827939109294114947140) (lf 1144037459110920232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 1153011674492731412) (lf 62129722662989) (lf 62129722662989)) (lf 3309929)) (node (node (lf 1466531) (lf 9297969744653746339864) (lf 1466531) (lf 1466531)) (node (lf 123159329751240) (lf 927840486801653812) (lf 123159329751240) (lf 123159329751240)) (node (lf 17248985321) (lf 130854501482606) (lf 17248985321) (lf 17248985321)) (lf 878304192119652376))) (node (node (node (lf 7231862348606289805445) (lf 954870335869190202) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859460773) (lf 102262098051100) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321693) (lf 1071979316391034894) (lf 6510321693) (lf 6510321693)) (lf 3162383)) (node (node (lf 44531361882121) (lf 900806791724777488) (lf 44531361882121) (lf 44531361882121)) (node (lf 8412670172895966150788) (lf 918821192918990878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 103364831576076) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 88520954912905) (lf 1135030259721961488) (lf 88520954912905) (lf 88520954912905)) (node (lf 8117504253868195217548) (lf 1135009369000722476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 1098981673104474132) (lf 69826572574799) (lf 69826572574799)) (lf 3195253)) (node (node (lf 1368199) (lf 7822338305145354944536) (lf 1368199) (lf 1368199)) (node (lf 9003002018649834406084) (lf 918836586081779770) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 9002812838871671652388) (lf 17114816755) (lf 17114816755)) (lf 112163272884252))) (node (node (node (lf 79791760605864921497911300) (lf 1144026468625399884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638576115755) (lf 113257214492700) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 17181409375) (lf 1040479) (lf 1040479)) (lf 3375389)) (node (node (lf 46731190509587) (lf 138546786926608) (lf 46731190509587) (lf 46731190509587)) (node (lf 57729796874249) (lf 9372080983420424912926) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 140746884104204) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 12550660251) (lf 711652306961285144) (lf 12550660251) (lf 12550660251)) (node (lf 8781650092566125297806) (lf 113257214492716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 1098968479770247204) (lf 1990771) (lf 1990771)) (lf 3383707)) (node (node (lf 12550758539) (lf 1143997876692451352) (lf 12550758539) (lf 12550758539)) (node (lf 1777815) (lf 7822338331533634011208) (lf 1777815) (lf 1777815)) (node (lf 141304224719085) (lf 9002812842170206535722) (lf 141304224719085) (lf 141304224719085)) (lf 954870333990141982)))) (node (node (node (node (lf 1204359) (lf 113262784528428) (lf 1204359) (lf 1204359)) (node (lf 11289668610479358230546) (lf 123151745089564) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101272217) (lf 9298113888429124780108) (lf 15101272217) (lf 15101272217)) (node (lf 140204511707358) (lf 17181409336) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 15944059559947) (lf 711652306021711888) (lf 15944059559947) (lf 15944059559947)) (node (lf 174830805049402) (lf 918821190502809630) (lf 174830805049402) (lf 174830805049402)) (node (lf 942183) (lf 1062937482117349384) (lf 942183) (lf 942183)) (lf 3260711)) (node (node (lf 954862087049461892) (lf 954865381221548048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99740291179273090748661770) (lf 1008916274136809512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 801728704534691860) (lf 16846266603) (lf 16846266603)) (lf 3490145)) (node (node (lf 10805829785) (lf 954846689523761176) (lf 10805829785) (lf 10805829785)) (node (lf 62128917192777) (lf 9371783757939645825076) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664576181) (lf 140749435043890) (lf 139104664576181) (lf 139104664576181)) (lf 10939662352))) (node (node (node (lf 4630683653) (lf 878304193998700596) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 918833285130780700) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 9298167936022699835476) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 1153052362329145452) (lf 3318163) (lf 3318163))) (node (node (lf 43431850270727) (lf 98959536390160) (lf 43431850270727) (lf 43431850270727)) (node (lf 97926681115941660810297348) (lf 7379535385880762466334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1152999579327774732) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 1237127) (lf 1135019264605519888) (lf 1237127) (lf 1237127)) (node (lf 100344827939107644646129676) (lf 927840484519739436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 1153014973027663892) (lf 68726792233005) (lf 68726792233005)) (lf 3309933)) (node (node (lf 88255274414891845003001860) (lf 7822257240352062128152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 679955) (lf 9298113875234985246772) (lf 679955) (lf 679955)) (node (lf 17181868248) (lf 140750643003460) (lf 17181868248) (lf 17181868248)) (lf 954870333587488792))) (node (node (node (lf 9597689991) (lf 1144021520219095098) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574692) (lf 954873077803057180) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369933) (lf 122606553661476) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 1225023080250851336) (lf 1008893184392282128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 6912860231) (lf 8265069173412979130398) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 1071944681640542220) (lf 15369543845) (lf 15369543845)) (lf 3490121)) (node (node (lf 972865490711134356) (lf 1144052852273938448) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8707854109071898083468) (lf 1008916274136809516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 1153051256911921172) (lf 17114718415) (lf 17114718415)) (lf 3252619)) (node (node (lf 57727112241189) (lf 9371864807339775852568) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002017000365523092) (lf 9298086856935755857978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 140748494667812) (lf 16846250171) (lf 16846250171)) (lf 123158389325852))) (node (node (node (lf 900803497552822404) (lf 1144027568137027662) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916399648939) (lf 116555749425180) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 5460866824533992112136) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 46731190542357) (lf 112155286667280) (lf 46731190542357) (lf 46731190542357)) (node (lf 128107132035271) (lf 112155286667304) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 1153049057351761932) (lf 62129453998121) (lf 62129453998121)) (lf 3244369)) (node (node (lf 1279038238836817932) (lf 7526983234382605828120) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535523156041) (lf 116555749425196) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 1044926383753330726) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 59926403964965) (lf 810734797835190300) (lf 59926403964965) (lf 59926403964965)) (node (lf 1826967) (lf 9371864833728054919240) (lf 1826967) (lf 1826967)) (node (lf 9445872513900345131228) (lf 140750106214442) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1134996726899245086)))) (node (node (node (node (lf 1597579) (lf 123156241842220) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 98959536521244) (lf 12148170899) (lf 12148170899)) (node (lf 761931) (lf 9371954907919625748556) (lf 761931) (lf 761931)) (node (lf 2105599) (lf 134153036005438) (lf 2105599) (lf 2105599))) (node (node (lf 42333143965709) (lf 837753097467133968) (lf 42333143965709) (lf 42333143965709)) (node (lf 2105505) (lf 86868935147550) (lf 2105505) (lf 2105505)) (node (lf 1925349) (lf 846766899026231304) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 2080579607) (lf 1144016568389681168) (lf 2080579607) (lf 2080579607)) (node (lf 15772278987) (lf 112157702848552) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1062937482922655764) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 123156108132504) (lf 1143997876691894296) (lf 123156108132504) (lf 123156108132504)) (node (lf 101553901283135817486237712) (lf 9298059832039456702516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443547861) (lf 129753110380600) (lf 16443547861) (lf 16443547861)) (lf 107212584484888))) (node (node (node (lf 11074084997) (lf 1008913530995081268) (lf 11074084997) (lf 11074084997)) (node (lf 11363716796102272647188) (lf 98963563118620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2056395) (lf 9372081013107238862932) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 10671480971) (lf 116553869918224) (lf 10671480971) (lf 10671480971)) (node (lf 125908377215173) (lf 837756399626174494) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (lf 3244351)) (node (node (lf 10330428896601853558792) (lf 113257214492688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 130306155323589) (lf 1135006070465789996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1153019371074240532) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342703)) (node (node (lf 125355399856260) (lf 9371783742546483036184) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 9371954894725486215220) (lf 1728659) (lf 1728659)) (node (lf 8523849851) (lf 140753327358060) (lf 8523849851) (lf 8523849851)) (lf 1144021517937393688))) (node (node (node (lf 13356032135) (lf 109964249923656) (lf 13356032135) (lf 13356032135)) (node (lf 1458326) (lf 927853678659469340) (lf 1458326) (lf 1458326)) (node (lf 15101305037) (lf 134155385176180) (lf 15101305037) (lf 15101305037)) (lf 3522833)) (node (node (lf 82814444134824463330082835) (lf 2953117712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13490512007) (lf 954849989938020382) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 846770197829599244) (lf 7449927719) (lf 7449927719)) (lf 3293515)) (node (node (lf 1269787) (lf 810731499300290584) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465414) (lf 927853678659469356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 765702107344224292) (lf 62129856913489) (lf 62129856913489)) (lf 3375485)) (node (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 729111) (lf 9371900854828492554298) (lf 729111) (lf 729111)) (node (lf 1711436586065756268) (lf 1062952877159186468) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 139651063988252))) (node (node (node (lf 1006739467) (lf 1135023665269669972) (lf 1006739467) (lf 1006739467)) (node (lf 102816351084699) (lf 1135030259721961500) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 8781289765007005958152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)) (node (node (lf 46731190509573) (lf 138546786959376) (lf 46731190509573) (lf 46731190509573)) (node (lf 114912455598217) (lf 7516553256) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 8781316789903305113614) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473749)) (node (node (lf 10478164980977407000588) (lf 711652311524687896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412361) (lf 1135030259721961516) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415221) (lf 801734202898137130) (lf 68727329415221) (lf 68727329415221)) (lf 107212987154448)) (node (node (lf 1400999) (lf 927828389891653660) (lf 1400999) (lf 1400999)) (node (lf 6510288981) (lf 9298113886230101524552) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 140749434191922) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 2953117731)))) (node (node (node (node (lf 1089541) (lf 13087146028) (lf 1089541) (lf 1089541)) (node (lf 8929061900174174208146) (lf 113254932512796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 614427) (lf 8265096221399022469198) (lf 614427) (lf 614427)) (node (lf 17249050849) (lf 140751448539216) (lf 17249050849) (lf 17249050849))) (node (node (lf 81000833945388945089052676) (lf 954846689523597328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 614467) (lf 7379508364282998194206) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 103363220275208) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 10268893331) (lf 1008916274136809488) (lf 10268893331) (lf 10268893331)) (node (lf 59928820162629) (lf 116555749425192) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613)) (lf 3539303)) (node (node (lf 417827) (lf 7600869289869380583448) (lf 417827) (lf 417827)) (node (lf 123709085556937) (lf 9298077846437966217268) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664330421) (lf 107764757299268) (lf 139104664330421) (lf 139104664330421)) (lf 89620398571544))) (node (node (node (lf 13221601413) (lf 900827140340645946) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 918836583665713180) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 1144052852273938544) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 927828394254614662) (lf 139646432673808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 125908377182341) (lf 900806794409476126) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 747685508469276684) (lf 16443580645) (lf 16443580645)) (lf 3178821)) (node (node (lf 10330573028832560971784) (lf 116555749425168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 130306155323533) (lf 927843783054671916) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554371768524) (lf 1071938082557067284) (lf 138554371768524) (lf 138554371768524)) (lf 3482023)) (node (node (lf 1324080283297005574) (lf 900803495874592792) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 102762089264516544363790356) (lf 7822320309438543102010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114833147) (lf 1153012775078117412) (lf 17114833147) (lf 17114833147)) (lf 4496654364))) (node (node (node (lf 40133852274697) (lf 954875282128011340) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638497305) (lf 1135019264605519900) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353229) (lf 140752454975524) (lf 16980353229) (lf 16980353229)) (lf 3375385)) (node (node (lf 12013723795) (lf 113254932480016) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 9298167906335885885470) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 936852085981970444) (lf 15638257831) (lf 15638257831)) (lf 3490125)) (node (node (lf 3959660571) (lf 954846689523630104) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644899552838074382) (lf 1135019264605519916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 882795697656070180) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473789)) (node (node (lf 10920940888539839889416) (lf 1008889886931681304) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 974871) (lf 1135009369001164858) (lf 974871) (lf 974871)) (node (lf 1711436585663037532) (lf 103365233541158) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 878304192522305566))) (node (node (node (lf 9597722763) (lf 123158389456992) (lf 9597722763) (lf 9597722763)) (node (lf 1126003273486385306) (lf 1144052852273938460) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890896033) (lf 1153002877594271752) (lf 123709890896033) (lf 123709890896033)) (lf 3178789)) (node (node (lf 117110136283283) (lf 954862082686615568) (lf 117110136283283) (lf 117110136283283)) (node (lf 8560262142083443769540) (lf 918833285130780712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 1071944681774759950) (lf 15638241481) (lf 15638241481)) (lf 3391835)) (node (node (lf 10551960982613777399830) (lf 810731499300388888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750412305) (lf 1144052852273938476) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798452) (lf 1044928582776586282) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 107214866432016)) (node (node (lf 1958055) (lf 1134993975837704220) (lf 1958055) (lf 1958055)) (node (lf 6510288921) (lf 1144024264971518024) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 9003074055346641010738) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 109964249595944))))))
set_option maxRecDepth 524288 in
private def p29401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da462a8eb69e1b164c57c8f0715ea16dc20384670ae63c22785c1e909513c2622283b10bb21d643b0875b0e221c24337847b08f20ff41ff8aed12fa063c50188d715020e2c0ac8aef02e6038c7584f078b262be42cd8ae90ae63bfc5014f05825a38f212ec1c904b93bfe229846b0b6e178c0c98195150225f40ac80ed08c305cc77c866e87df0a441f78af30b262be42b98f0508d611bc57a8afb088a16dc2ec87590ec21d6c38887090cde280c2358af508e22a042308425080e3bfc57b4f0587de2bcc2c98af90b3615cc501828908a617a457d85b70bc62bd42ec87591e071d6c33a87090ed23ade2338f0112fa11ec23c836d07ae0f541fe85fd15da150475b8a8102b205f405683551c9a2bc2780c3ff08f13bfe1d8815902e611ec071838f07120f2457682b315dd178e20384550bc514562c484070c2e16cc304860d09b610ec28a4edb88d63b6a77ec75b0eb13bde3ae8c6b07813bae3848e3a8bc7188424343ef875615cc501844d0bc62bec1f78eeb15ea10343108ef31dea2a040c98edb090e2be421685b71dee25f41fd83c11df71be477cc7110ec2176277bc121030d3bd65018ef30c42103422683ab02b23b441e083fb07f225f457681951c923b6c5778af911ae02a457b853d012e14a46664ef38c42103422683ab01c603bc4be8195090e0534244845700b20db457785b309ce0bf457683f905520ef4778c2ed1ddf1bcc3ad86ca9dd7280c22683ab0ae60fdc77583c101f22ba42ca828115f22bac2dc85d91ddb394c71d4eeb87ee178c57d8a03089a1bcc3ad870908ce11e2774c0e301de25f4769c4151da53b9e379875b0e120fdc233844d08f10fbe501844d075615cc238846b15022bd40ac83f707de3b52635c7510de90fbe2388a8107de0f8c2f18afb1406038c07780f912fa2ba4140814f15d60a541458c6a9dcb0eac771c3f71dc30f0427d8e3a9dbf1bcc3ad86609dbb3af43ac875b0cea1da476cc17f07be17fa2f1c5e30bd3172c23786170c11178e2378ed915f217a42f186089db710347604ed994062bac0af844d075615cc2e985b9051209242cc860712fa3b5e1fd80ef1dab0f04768c6f50ea219ac0b946078c2e10542d9860715ea3b445408ed3831e04840a7460788de06542448487029a0bf4215850109b6181a768c469089a3b3e1fb8ecd8bb211e4729ce530eb13b2e092814e9d9302c406745158762165c28a84a89d8f161c2c884a88cf71c4433d4ec59caa05ca761c75b0cd13b0622c861b090d3afe09282569d7b16dc2ec4ebb82e619cc75cc7670ccd3ade0908e3c8a7f11ac29f4eb58b363ace20385ae82cb05940c341ad806206b2758c45b05660f22344c0670d121d4c31a44e589ca0fca757c5cb0c113ab601d80a49d570fc412b46b98a26020c0f540ab898a17ca054c0a9000a02aa34ec6b90e6a1a72754c41107e53a9e20a81509953322c14b8ca88487069c1214ea58a123a8a121c0dd048639ba751c07b03c53a8622a83ca9d3f0a7419282b09d3b39dc33f46c78e0a1b1a74dce830cfd3a6619a834308793a5e01d81069d2b0b5c00e4e9380f2028a157c29d07760aba748c40507e53a3e25f85008e4b1d3c3924e8d82d605a400e46418eaa1902745c45f0be53a2634d862b0381188e31180008c4f189c000474d899214e2396c74f0e591d1e3a387550e451a8e14e84b707760ac20ddc1a1008209140dd46658ea61a8a319c13d0c5f18cc33245f98c5e1d322f8c5f1085617e2163c2a1058d1d2e36286258e6a1d2a109c0d50ad2067c35f86250d46084a743c1a1007a06ca742c507033a3a1234bc6970ea61afa742c079064a3a12736c1a11cd93a16298872b0c4a1a5c0f14e838ea61a22346c1a1008a133c0dc44f38d12189439084f28c5718ac3464e818a1e144421e4e7f8d161a663aa8698841f03541074e7d8a2614e273dce770c7d39e61508045099e0b0a32ec407079918be317865c9cef1d4c34b4e7580820d3e0d081b286930d3c21483488c8b1c143224e738c8639c63a786c29cdf15b410f41c583360712341c1a1008a133c0db451b8e9e1a0a016c4b5005a06c2045c51b011607aa736c4cd0ada087c00381ba8e2f18ac38b84929cd71a5c3a9872a8a7f115420184848a7b14f424b853e9cd3179429c41c1833a01340e04e678c9e2fc63b3867297cb2f947348e67070a0dbc49b4be597ca399c490837312352f965f28beb06ea2fc25f2c38d07022f92734c393070e0dec6024e67924e24b41bc8918860f012c1834e4d88da3932732c0830149398e2e785cd09513986720818d0a2f059400e430789aa070a181c30707ca0c0a28ac5170a2a10f272fc41302a13976209815289f71c2427cc75b0de5122e27d848b09f1396e22683bf02e2396637a87510cd5395e223817108ee39563348e538eb61c22728c31906d5393e23682d306220e641b24e4d85a60da2725c2d308d60e741b24e4988d60e7c22b84829c8f11bc2e5860f040e09fa722c13d0ce61d9c32f427b882a054a13ac5ff0cf61c443b6415582be09a20a6c15507ce0532044c275011207aa13cc27b087609e2721c4d30a121522720c12702c6063271fc5330a6a12a271ec167030d38ee23183f7088211e2194c44307160ca271cc463072a0ffc23e4e378886118c1c58e3587fe11d2719c081010a10f2718c1990359) (q (ReplayFast.packedGroup 6 0xf0c3fc87fd088e315c30e82951e022be438387090b6e1d9c3ad866909d22a040ac846105162bac2768ae9042a095c13c8251049e04a409781e700820072276c0ed02e513a650184471e622bec23381b312fa315c780870b0ea2198c36687090eb61bcc38387670eca187457c85b715ee0ffc3fb87fb11ae1bd4203841115e22bcc57683ab1dd2017c27684e9078204fc09c857d0aea0f7c2fe82630a861aa424987350e311bd650184471e622bec23381b312fa315c78087070ece1b8c57b8673052a3cbc37a8aea9e5f235c50184471e622bec23381b312fa3c04384875b0cd20f0c0af817302ea038c77480971e5d1bd62388167025a096c0c686f5040610cc13f4c5788e619cc0d98197078616b42738a03088e06cc4be8f3115f6119c780870b0ea21b3433185af15e3235c0d9897d07fe280c203841115e62bb4774805f07220bac577c3dd02711c3e0fc827e8ce70f0c57a81b312fa315c5408117140605647988afb08ce0f0c22383ff1e021c1c384870f0e161d9c3ad87110ea219cc33487410d9a198c0bf817d051602b45758f4f0532187457b8af911ae0e540588af115de139c2d8840708222bcc57680ef1ea3017c09c4aef88da15942b185290a822bbc727831115da0dac02f82c905d53d3e0ac828102e603b45744c578786315c57acaf51e07103431085ae98af11c40d9897d14063cc457d8467088e3c0438387090ece1d6c371866915ee3b640968157086a062c0b98ee90dea101c57946f5815a11c47988afb08ce0fcc16480bd11ae2bc41ca854706b906ce5018f3115f6119c1e187f9082a1bd4310861d15ea2bdc57c84470b6e06cc14a818f1502235c0ac839508f61c1c38487670eb61184334875905162bac09282570b62085457481730bb208cc11a8dcb18a3130c0da41b38dea187457c862115ea280c7a78a8102b2111c7988afb07861fe4092827b1e3200d40718eb915d6095c781821518ae314457481b30462313a75cc1590b6e0a2c0b98eb908c13c0e7988afb0b6e111c0b98f030cd13d3e20a87f90ffa3d36090814f02a600d47a54e3d88e238f27a5c4711e96013c0c54f4b88e23b640b2816300393d261fe839108ed0f2e22e83ca9e8f111c7804f45881a3a861d88ea09e873c0408b871302fe19f635e867c9e8336446d482311ab93cfe20685ae9e7b10542d7413b888e0ffc780813b1e771c2c79cc7510cc53cde2e285f29e5f3cbc57747498e9e1d22798ca030786185c2d7840d15ea118c20a897d08222bb479b840715e611042f48aeb1c6a1c243ad866902be3cc40b94f37871e2bda79ac46f030e10ec3044f338b92171c2544f318c2e0f0c2d78415080e25f40778af28cbb0ec432e4f2f9e562bca796c46f0b96183a795c3b108b60f2a794c3b107953c9e15983c69e4b12f429c4f23811a05d2790c3b1078d3c7e388870e9e3b057c0b94f1b82e63aee761866085af056408b8ebb02fd01d609582d707e501ce039800300e93c4e22c85f29e13136c767c4bd0a011bd620a83c30b5d181e0ff825a8b1711bc304451589ce16ca1fac54b0a9a12a21f7c58b0b3212a21e1c3c315f617a4575861707de11bc2b985151502064c0c78a0315ea18244be8ecf02be118c2da85bf07fe0fd457c8f111e122bca28aca0307862bec2f48aeb02c20fd43038af30b36164c28a8af88c0f0f0c57d85e915d63b3c0b0846907de15cc37a8af507ee3b5407180f901de2ba44be85950b322be42dc860687eb3b3c2b983f5082a101c4be8af31e2303bc76ac3ab1da914561e18afb0ba6185c23787f90ffa1824215856b0a2a3bfe2d98ef9897e168277ac21504f10fbe1e18afb07de3b9e30b82989dc716e42ec4ee1842a09f276ec415029d3ade2338eb688c3119c2304ed988e23b5e09681869d6f11e4383876708c319cc3b28ed887873adc57585bd08ce15cc50183c312fa3b3c2308af91dae2bcc2cd8ae91dfe2bd42ec8e531e013b5e5018eb715d63b3c1e1897d02be15cc1d58ed688c3280c76783c312fa3adc575815f0ae61182767c44d08a62bcc2c98af888c3164c2ca8af315d20eac07c83fb1da90f0e75b8aeb1406057c2de84670ae60f0c579859315f2114c2308a8105163b722f1c46b0bc5118622984150242063c0a780e308c10f0e75b8aeb14063b3c574841502be16f423383ef0ae6113407c83c30e221d847708af90c3a3b8c540818f05313b8e501844d075615cc77a8af507ee3b9c1e04ee1940611342ec4ecf9d6e2bac501815f0b7a119c2b985950b362be4579844b1dc22a0477a8ecf15e93b86225841508ce3ba477c83c3875619bc37c870102ee0f041e18423063a0fdc1fc8aef15ea2bb43108e489d6f280c7708a811d6e2bcc2b98f111e263adc5798ee301c603bc4be8f19882a3b2a78bc7071e2b1d9c3b24ee39d6e3b8c5794f139dc22a0475b8af30ae6119c37a8af507ee11341d58e3b0e121d6c37983c101de03e44be8ae91de7049478346f582b211341d5846b1de6065446b897d07f6045c1e086f30dea1d6c3a886750cc219ac0be8f0f02713c4657a8ef588d63bd2787c0c102e13b8e22683ab0ae63b8a770ceb715e60eac2b98f050326063c57a897d140611041fb80ef1dc13c360968f07842a095a782c4711e093ade786859315f23c1c57a84450b6e0fbc2b98a030bb21d643ad86750e12) (ReplayFast.packedGroup 6 0x132c1614fad86220d8a7d5c41f06b113ee23b84fb07813ea628f85f09f4f114c7714edf9dbe04e27cfc30b06ad3d8676184ec9e97111c7d24f49842a0952788cf211e52041416142e98b620a9c27382e89dcb101c2d84ea3866610f2166c077059a3a8a75cc4c105813a8e31486429d3f0b4c17f4e8581c63caa734c5730ba9398601a80390791396e097805380a60fca72bc2bb1e411d9e27385648eb715cc07183cc8b5713142d5475588aa120a3a9c04107991d46094801c8e9f11947cf42b787620ada39fc44d1ec11cde0968f4a8e6b114c75c413b88c604ea16bc46905ad1cc62268f108427089c109472988e2398238fc3ab1cb51c762318e568e37110477244ed88a613b238ac1f11d091c462318f48835b12ec0d6407588e201d2382c19b1d451af62598e9e841f143c734419f833e083a183c1d5060d00b60cc802c830311a40c041bf833606fa23ec46308f908460cf821083c706740f141e5833a0792156c29d05590aae14e82aa85630a7415841b1833206c21acc46506b10f061d583c0877b0eac1de447b88c611ea2ffc4670bfd05f6234817c830711a40c1460188ce18022fec4670bf91816233860486bf11941af435d88ca0d721abc46506ad0d6e232835a835f06640d746b38d7a1aca36bc7110dad195638886548cdf1c4433746cf8e221b3a314c74f0c5118e63a7863889271d5424946318eaa18c2313c7550c4d1b063aa86c08d031d5434044d98e7e136236ec73f0db91a8639f86a08ca71cfc32946958ea21a52352c7510d491b4e3ad86d281af1d6c06b46db8eb61b6a37ec7670df91b563b386d48d5b1d9c35646bb8d761cda381c6bb0e511b2635d86c88cb31c1432c464b8e0a192a31dc7050c751aa639a86a88cb71cd432d430f8ea60c3a311c7530c451c063a987308c8f1d4c32344d98e3a136237fc71f09b11bf638d84d889271c5424944238e06108a36bc70108451b5637e84228da71bfc211430f8da60c3a32cc6d7061d18c636a830e81af196406b40018c620002314c62900012bee2de816115f5070e0cd81c288eb118c23a417f88d205fa7d2c3ff08ef118c23b4f27880a116c793460388ce180a797c45d1e5d3e8e20a85b282cb11c40b24ec188d63b02351c02f0d453a960ce8ea49cdf069c7374e51848239b22b8c46d1ca106e60d081b885830a8416042c585420b121dac3b50ae102260d2808881c30edc07041b5834206d20dbc1a1036d121e2358486890b11ac242448388d6120a1e7c3b1079d0f261d883c8879b0ec41e642c385420b0a1b2c46d06c91226235848885bb0a8c16e41eb834a07aa1b3c46d06cd0d8e236836286d311b41b4436b88da0daa307c46f0c1d182e237860a843f069c10f427b824a09ea0c5c471031506162388184831311c40c4460d88de18321cfc40b073d1ae60d286b8811706940454e4988163922720c4711c813e8627385ac831b11c40c64f9f82fa107c1ac4f9d8a7a3e6e2948db69c6b0ffc231813d1e7638d2319c6330e253e66019806c9e5f0ec42ce8f2e9f2f11b416983f29f2b13bc1754f93846608d46e54f9185e60fca77bc12d04ad1cb62be8ef6873f11ac22b839f09091b0e39686c29f1f114c78e4f7f8afa3dfa36fc7610e221b7a77bc3ab08a63bda7c6c6f90ec13e2e0ac81729f13130c2804f878b6e114c2ec4f8589ce16c2766c4631d993e0e09281509def176407c8ef69f0315cc2d74f4788c63d1a7bfc4531ec111e623184789e373c6c09b47598eb61d642ec4f7d88d2045c0bf4f7b889a03bc78e4c51834231427bcc5c30b8212a2366c7510d993dde79d81369eeb1c4c78e86718d7a19c27b9c4470b7a3ade0af828b04eb3adc1eb83d504e93dc62ca85ac878f105478b418788e2061a1dfc3ab077d0ade1e38f27056e14ea7b7c06101a113761f984dd0a013cde7338f369edb113476b4f6b85960baa57ac45115e90f2e20383ca9dab113476a4f698b2a164c5984f678b663d9626e83f29ec703e40b94f6181f23b52316c0010e0a18b27a1c44702b211a47a14f5f91f2025c5b04eaf88de3aba7aec3ab01c60f02334c7090eb619a40ba4f5b824a0fca37cc7110df1195e35e86568dc71d9c3714f598b8a0a142ca85f29eaf17141428ee0827f00cc0524137827e0f5c09b4f55884210640b94f53825a2be47a7c1fd04b50f2e1d883ca9e4f0ec47934f37812e0dd40664eb187623ac239ec73f0e793cc61f385ae8c1317143044f2f856e0f1a304c46f0c22182278bc5950b5d0f2e2c983ca9e1709fc57c812d0406096a780c5470ac53ba622f85f49daf03bc0b94c578b7a2bee145827588ce09d207fc10501fe007257cc471025a059c0c64af782be13b257ac09702e12bce188843c8ce7118c22285b70ce52bc623586191d5d2bb613c81f704a92bae33787110ec109d613a817e8ff30494204814e8c2711bc30987f895d310ac216827c950310b42128ed694071d6c334817292fb16e477d48d78826053a357c75b0d5d1ff61d582a907791fee3b586e98e7e1ba2194c329083e05d23fcc5bf0c111fde02f813c8ecb167c22e85f28e3302a437ac09719a51bce04b8ccc8ce717fc78b847889d3398c2744663842a094223ac3fd071e11d2274c27d04fe087478543c389be14020d9c3c303662bd2230c2831e6d06ce33981b312fa280c7988afb08ce))) (q (q (ReplayFast.packedGroup 6 0x1c5c31484eb0b4a151416884d889c704b412d86170c1a18b42d684e320fd01f62f48215132e04544c24001a0fa411c0728001152a2ddc096825b037a095c1068819102a03bc22683ab0a862d0c0af8f8f0b721cc4333866b0cde19c42b985750af61ab4635876104da0efc2ed82a70a3e14a42908b5b0c5a2de423386d500fa078c0d9869b0d3e1c5c32c84eb0b4a151416786fe8c5b04b430b860d0b16417c2158437087610441a2818d06c20e9a2a1c5e9042a2de459981158b6e1cb2000c0ef089a3d1c384870b1d8613e43668f3907820efc14e84b70d6a04b412b8543104223dc1ca9085026e201c09c8b47022a04640af8af702e2024c04b808f000218b436486ab055a098c2778aee900f08548308b368a873d1c38486b5025a113407784f907820efc25b829d0ae61c4c32b870b1e723b0c3838f151f1e3fe42ba9083100e23ac1ca8fd920f616dc84285430271421602e81b29fb3417c7ec84111675420e09682570bd22be410a80ad11d22ce41ca900b017a2cba7e7cfcf09ed1ad622680ef09f20f042b98ec315323e3c7fc8a8b151219ce14090788a870f7c33985fd0a8a150c249828d8d6a0a32840c5130e9941fe260904aa0fb05ec0cb507b96fe3e3c5a45079a0ca08542d88251049e010426181b6a0ef3e3c83ace551e8d41ce3848ec31f1541167f3835c9fc310a4241413d827204f411282689dff1c2438584f90d9a3ce47f04ef180a23e62655c2a5087903960728a248f7f1c0c00047bd8e26195c06747678c2e162c2e38411103a207c078474f888211da166cb3b07222d0a072c0e512aa2884166861f08b20fec0c989ed022e22b42068fc506da3c5c2d785b3142e15cc27380f30ece286c02f8ef10272287432f839b17e21b8c3a78a1e8ecf0fec7248a1d0366112482242cd81ca2554510819313da22b4513844b0c4210342d785b30ae6139c3b382cd14351d9e1fd81170726017c77782a9143a115c241839b1ff6287a166ca271c9206cc29e8a1d00ba0e342948e2b05fa32aa072c0e5144503c630b906d1dfe16ba072c76701e20f9c82389551442286c3de87bf088238ec1c787090e161c4c27c86950d9a3ce432b88ad00be096c0de81b309de077c1768aef01a200a415483c101ca0b32838c0bd143d3f6602f86170b1610ec7ec818ca00315f477143bd8a9e1832078ca21208e255471d870909f21c4c32b870b1e721b343b38a1b071e11043df87bd115a017c80083c1077a03c407282a9059a06ca837c281042a09e412a825703ce07a40e481c7025200741f782510082093a836c61720be16cc2c5860d0b3241ae26d8f32a0d3162c306905f20ab16cc2e485c709b612fc25442cd80be13bc82a82eb019e0b3406850018ae64002833cf330c151d9e2088766a0cb0f9c78347678ece288a830c25f03651d9e3b3904712aa28842208e3b0e1213e483083c101e6285c831c61d1e2d3d5e0b38f56a0c315cc30e85ae84eb058414585bd04e91d9e3b38a20a0bf185c2d747678ece289a82ec21515d91d9e4aa8a23115a112c8238e3b072a1c24389870d09f2195c39e82971f020ef41e0802f0ecd416e096818d20b3082412d50578aa617f23b3c2df0b661d9c0d985290a4a415473982aca0ab017406780d100ee028a807c0b1201e0d6a829c1e904fd414605880caa09f02c45b5504d816205f2825cf330b15400e0b09002a09314a450e5047a08e263c1ff8b6ca08f0fec1fb8990a08b017476f46878d921a1a821c4c7058541063678760a07f402c056818aa07b05640bf42dd85ba0fca81dc0f91a913ede1de8fb7066140e63338bf10dc6404e809817c8583132c16050378a5233c2359c2690d661d8a81ac6150b5d40ce2078f82a063395423c502f80fe0292816c12502a540ae1698362a05338fc7bc85eea04f1c247d8cec31dfa3ec2812c41d0659408e3b08f1f08f53c8e791834ca04302c40c0501f85963e7a7dcc3f71d8a11da05dcfb9078102de05b80bb00391d3e165874e876b08741da501d87ca0fc40a8501b86220daa80cc11302f90b1e26782c6a02f1ba438650158242054a809c3dd06b140462a3835d06b60f74807c41f02f9403616983a4a0173c5437185b70a8e17f41ed835ca013143429d50079d8605c2778c2a908923bc41df50058a8217f2801c28b1ef940067c28aee9fff00fc1614ffd86ae1fec2fe46e7822e02c409c8f390dcd3fee16580b11ff61b9a76fcedf07813fee36682ea95df0bb417583bb15dd3fe622580f30afa0f027fbc5931e413fd621b834c9fe702b40c64ff1865a3fbe36e866c8e9f02c43a74fed81523fa62948fe8864f100415480ef064e107c38f4feb80de003c0834fe9812e33c27f3c6e90cf13f967bc843c9ebb15cc7ae4fe1878204e42b983dd1fc216b27f1c5b70bf93f8627382ea9fbf08641da4fdd883a17f27edc1e704fd1d5620187549fb302b40674fd782ce06327eac013020d3bbe1768eef07791b9e33b86e70e9d1cee36d873b0ac13f4e006806e9fa30c541a34fcf89261c8a7e6c4c50a713f2e189843c9f9311647e24751825e1d427e3c0ef0ae63b527e2c40d0c36120a7e1c11702b205f27e0c5b70ba93efe2f2843c9f7b111c23c81591f771c1c5f8817c9f7313e43848478864f0aa41df83271f6f1b7437b4fb58e1211da7d9c43906d53ec67aa85d89f5f) (ReplayFast.packedGroup 6 0x19d404b8451200d3e2e20e83569ed3100c22a8f0f9e423c3c7944f5f82ce065a78dcf291e420374787c043020d3bfe215842d04fd0c6618c801c9d6310147584517807600fc1e4412b824e062c0c4812b0a2d1bc601e86f09df70ffc23c47bf8f7e13d20b1c3e707e20c12093c163024e061a38ec57d0e3502ee22080ba8d0f1a1c15644eb87ee11341c5809708ee1c74384841f0db613e419684eb07813bae1b083a49dbf0c2c1ad4c5781da35225b1c09719612d3e30c8b4f090e0f9c79a4b4f8856162a576c0ed1a392ba60778d1c92fb05647be481d8a522072410c09708a205d240ec5b90bb520661548dae902b128c29d48118a821832403c44905523eda36bc6d70ec11b9e16586e68fb33bec1e047a18a36190a3cec3fb089615f44be8ff88ef314bc2ed476787ce121a3acc0410e9313340dc46e780be1b9a38fc2fb05de0fca37fc6db065906c625f81b08df738a46fe822b1bb51bc626481b88d970aa41df46b59f1a3af2355cf1f08ed1a5620584868c5b057c22981748aeb0e5423d407d888e3e2a000c00116de000403e899281cb0a0410a8ae880fb01f4072800111ea064c2d18a9689c715cc781407d800201f44c942d18cde1ac209bc05d026d04467618eea82170444003810a81d70e2c04b871c80fb0394168807d208e00045ba80ef089a065c07588f508ee138c1bf838b16a22d9c5ae855f817a393a193c05d1e350b46072800105a2264c823832689c7017c38883911dfd0c9e077844d16ea2dec2db8e3b0e5a1c2459a8ec309f23e3c1e08b450ae619ca168c001132601f4072800101de411c226881d103e2dd45bd8b7d0ece17a45a88b450b1618340af8f8f085610dc76a866b1d8615cc63587090b5a0efc23b84db054e0aa41b6904b16ba12f41a2408f889a41cc71d407d8c3a411c0728001132601f414a80ef089a2dd45bd8e3b0b6e1c243968ec309f22cd47c783c1168a15cc83c407d8c2e2df2000c0e50002064c03e8a93011e184c5b9861f131e045c0ac88f1081a3cfc78b8f6901da0b445a090030516315c33b83d505ae3ce409c845100be2d647248b4c85a30a0c576821b02163522047c98f03262a4c0478b7302b22dc4310840d1e7e16cc2b982d11682400c7d38efd0ce90b4625f857316e2114c0788aed05023af459887610cde13b2078c21d042a1682047c811102603c203ec00103260394047807d05a2259c30f840d1e2e261479f85730b6611647e2815911261e8c3cf873f07ae0f541fc8c571312261c72484fd073a1714141898b01523b1c4c685f5012e14342a38cf285a3187c22c844d01de0fec16888c1081a3f142d98f3f1e2e0db4273857315120f0437b86fb0e7a19c457b8a8b0b8a0a0c2fa851f0abe151c548839b073a2a3c5468097064d0b460ac83fb0c3e3f1c79f407d8c26064c4cb88f900fa2a6a047c0e50002064c047896705a2265c4ca8893089a188420684e31f02115c241836d07362634058900b0eae3af2168c7a30f3e03c630c858b0b8e1034078408f81ca00040c983fb011e15d44608621081a1ad42d982d10d96139c22b8e4909062a341b6839b00be3dac548457587f603bc2ba85a38c4215ec2b98f3e8af7045c0ac83fb01de113476f83c10de21bec5f886711e1e05f22bac15911ee1cd47bf88eb11d2150e10a828115d9023e1fd808f15321f643ed8a9b15e22a2c0af8f7f15121034836408f87f603bc0478621022e05641fd80ef089a10342d785b30ae612fc76f83c10de21bec5f8867102fa41ec0b880c10b1618343bc877b20d513ae2b98fa880fb045c0ac83fb01de187c22c844d081a3f14309807d1ebe2d840b8871f0552199c5aa8bf1073a413c0be44e39126265429e8fed131513662b9875885a3230454c853d01523fa4547408f8c4210342f48b7f11f22a6c03e853d1ebe02a481b8b6080fb115c724848316aa0db41cd805f16d60b2c373400181ca000403e861d16da111c4c7904708f21c24761861316e60b445a08f7315ee2a4c7b48b31025a16b42d7828704b6104404742d18b8a0a0c0cb82cd82ce3c2a0efc03d014906c625e85f080fb0004072844d208e065c096825704b603ac71d899111e603bc0d883c10df619c40ef859516662bdc03e8b4283bf18742d685af1aa6104406e808f050e042a0d8c0ef025a096c30e844d0ae616b42d784e700fa10445a18b4f02be0e4c02f81730cd61b3479c8aee81d711343848ec309f203ac0ef85730b2a06c41e041df825a096c30e844d0b5a16bc03e8411130e023c0af828702e606c607c898481d71c2c79c86cd0e1213e4761812d04b6187422680ef078215cc2d685af09ce104403e817302be23ac1668b3b210a2bba047c4df1d9e17c203ec1fd15f1000683e80e50002263c409881116e22db454984531e8e1c1c384870b11e21ab478a8ec31dfa1a541ca812d04ae096c10681bd00fa2d040af8f8f0b722bdc7d381750bb609b40758573012e023c28f85250a422d642718b7303c61a6c0d9851b0e9201740d8858103be168c82b407d8bd22be45b980ad201602f45b14001a0fa411c072844d00021e7c3d1879d0f4226444ca89671c76224c38387090e1a1ab47618efd025a095c12d820d037a01f44c3815f1f1e16e47d381750bb609b407b80e70ae615d42bd8097011e147c290898b09c6265c0f1869b0366)) (q (ReplayFast.packedGroup 6 0x25c7f88820a29314a453a435986160d628a3c44f0ef1451631586428dc30e3404c86e1226d450e2968ccca26b102c1ce848286b30dd41ac432fa26a0cba8a0c5290a5a23da74ac2a31d291b8606686570dc144fe2e2827f03d214ea89ec64f019d44ee20185171d4144e63208636a26f0e3404c852d06590f6623483d89c0f14a42ea43d9861602c41ba8e0702fa0f643698674a26b0a9c2b990f88fb303cc3ec5115889e4452344c19b00961a22899c3d91f3d1ace3598ee2a1e7129c25282a521e52606092825a858f2604030889e808b01141635131808206e2897c52d0ac93ebe06e821e9d43100c7508faf0d61205624c88148663144c0f5432b8656105c198512d8a5e2df2895c3e704ad15ae2b585d0a25302c41ac5127809e01b2892c6190b1531862668c60a247095412d8129043d448608b904ca23f0f8c21e511d898a131c1e7511b841a0942748c46d05a63a4288cce531dc5445e0d48ddaa22b16e43bc511380ba0342888c52f01320cb2806c305201a0c0a887c05100e144361b3836b05a60ea2885c52f0bad24861c18920856f101415b502588863bea703c30b016205f47f38358890312046c845278bb6106620c90248a47149c29184928903381c2408e0e96d72a6c5b580b111f1442615183b307e5441e2968560823f07dc12d40e1823e038287dc1a703460962855c04f006601c2849c38d07120dcc49a47ef8756112436945718f961f3400e40b9817215c23b3c7ef0fe600720c4c189031610b43b3448588160e7424250918a5214bc54b5089825a062a841c54706e61582365c4490d9528fe51f9092903b113c40e507d8a2614ea82ac035212113ee22084fa875f08cc85540d7875e035a32cc29f0cb10c3e14f830e8c630a7c3184ff988de43ea711c2871c453e2e22b90829e5f04848444e3d806e0d3a5a7c3fb1ff106b60cc81ac8d7b00ac35e4759824238f2358c40320a919ee207907c8bff064c5a7424b84961d621b4c4051e5d0c662a38f8b0c01023e07c808e84d309a435886af0cf61da42ff42db86d20d9c16d8318a20b11d41c791038e1a1cf42b25101832a415a71ec18f1c793a461d88e90a1ff3dfc210872ca1fb059c23885c508be10f287dc3b3054610541f94e0b9c1633641928e049c4718742ca85f09baf382c71182311bad207e40f882510ca14b444447d98afa1f62355c6ab0ec1207e87d85290a5e207a87dc8630a56203287cc40308aa3c82413c80f104e151c40f50f78c42103422b8486a1eb185c7d150f38ba210f2878c41520bd35062de85b71099349668f8d4104463492877c43b0be943b615082a308260c120b1c1631cb917fe0b0817f851617fc1ef817e9c6b017471a50eb8b8a17d2874c5c5087940861459020a1cf1104334874ea1cb057c39850e3880e0f227adc41507660a8c7ad50e19e96395457b50df825a096a86ece6304f9426e84d85370a1e182a82ac455079140d604a8097151d1cc61fd87308bbf103430a90350c1a41542c545d78bae10642ef4c478a561582183c0b1188d066e0cd8306a1b706940f584a50039423e01e908ea1b3130c630c03d036d310e63081ed1885435e12485ae9efb05847be50d58986434e01b81b6a1a3127429d50cf8476095a866c30b0b6e1db2865c2fd00e100b628d802c8e2b12cc38a50c98a0e078a863cc69052e3152298c5050a613b861aa8e42885f10c42178ee0a18b3a0c85c50c39d3642e2860c44504e93ade22985b91d6d42fe02590b68423099c10850bd8a12078a85dc4d309e942e602690b789ae070a85ac159088e05c283fc59b20fd1d3e1fb874ea16719a423d50b189ea42be38186929d3b3a740f150ad881e121a855c22f1bb142a601582ad1ce6027a853c0231c6142960148e30a1470bdc73c50a180ce1b2431e413b81da097c09d509f90c2217c00e509d817a2be27e3c0331f8d426e28685369fef34746b4822f1b353f96203845d1fed1d0e22f8fe48da31b443a182eb0ac60b242a0836aa1330be42608039058941fe20a81031e5641fc1e65097882216c2828c37520a1201e1e08e5915e916ae1fc880681b712f42d5408781b6021c00e4fa987fa3ea284ac3fd08f91db61be85470eda17f41ea83db08ee405c1ab476d8ed61db43748f1f06ae0f4c23b507f824a16c40a882c38072130417c82c29bdb1cf43864015801200540524dc1a0fe376a66bcded1b82335c0f78cd49b8307c46e04ded99c2375c0f68deca12723ac50c8097167942460a3806ca11f13240db44fb87ee13ea846c2671bdd422e32b8712a113063c0c35087812e0342841c39b090541fe67181ed1bdd41f60ca8ec09f6b13340da4a3f947e026c04a890a947f22c404c8a3e9b8307cc6e04df59c663ab239fc15f0e7d371e7618fb49b87088c6b44d35a0ea2bda698ce330a2e029268fcd311a6a371c1198d1e9a6b08c41178d349a6337d469882351b85201640287c1012a1df283dc4c9036941e601d810ea0e7114404d8176a0af1154201848682f32d0c04a891082df05bc20d8178a09f413c1c583951395413e45183891135411e1ad841708ed40de0718eb0a00f110c23b4fed88860e2423b4fe98152334a7ecc03f1f8f01fc05343298e121b6c761844706513f16020804507913ede7db852b0a522cb27dbcb9f0a5a2cda37fc6ff0e113ea622284769f1b) (ReplayFast.packedGroup 6 0x18746d5522d825a063c7a7522ba41e250491382870c3a38627a7cf4f0315483e487920f113e22dc7a387091dfa395c4785227921e489c907d21d128604943c4878704ae083413488cd0e3f063c0a7ced9029e062a134c5bd02c20a2c13444dd882a04942358f030c4206542fc920f1f46109c38f84bf09b941de0769076a44f227c47f88e104be489a914c61720d1489e44f88ff116e042c0768d391a860a54688522583263b6a63dc07304be31ea911c6192443449421585f882ab16e40aa4fcb9f9612a290fc0ad21113a7e23d893308ea0db474f891ca43b10543c4878721ea185c87884bf0c2641b4825849f0b411ace2dc86b2a31f463c383521ba37635a290cce251bb6485e0f78deea42b05fc3834ea188aa398475052138b323ffe25e85ac9d133a243824b0da23a0f3c7948341080a3ffa4decd131b5208cc6c84585896e1612163c2c7161a018c02e891c858f0b1c4de5211863e0b8c156520f881e12223a5c34120f916161dd82af0e9616122c0c3bb055e1d2c2c050c38aaa0d541cb449d893a14020d7d0c3035d483665880fb1985061605280810309482e006800500e14826006800500d9481e2aa8530a32300cc7324fd98166192c34f4fc7896206ba74acfd91f8e0c023fbc4010fed01a62098e95003a01a418045f9832a42b22c1c6e317e205648c840fb81aa0eec2b480fb0bf2160a32dc0fb0cb60ac269bcd37045e08a46fb4d379a86088c69b500da40640341d45205994a0b9470d5203882210341d44317862e0daa900c70723ff151c8c751fd8882110c2238a589f7705647dd847aa3f711442298c14a16b111c85a91f99d861c2423d51f7889e1bfe18583710a521bfc23d51f587ba47ce84580cca3e339547c742679b2635e41338d869f7f1d8478f874e9e6b063c09086171e69053e20a8153029e013c01a8086876f0edc1d8810e8bdb17b47df51ef8242063c0c54dc7889e025c6e3862ca3db012401080c100cd156625684d505ce156427a51eb895e066c8e5c2ad23931b043454dfb832a000228cc51903d537666fd8dd9044638328c7c6e31e2a0d6a8bcc6670eae3e3c7d380e322f13f7671d8e531f4d354e30b840720d11fee690822d1b990b7627282dc8c0b03b416b44178dc62fc48c743dd88860e2c23d43d38e721d043718f1f08f611f420b83d306ad0d7e6a98e15045e37721adc35d06b60f6c7ee418386fe476438391c9239506060c1818107ba0f7c20f842106be1fec3024f378162056479b817ca3d30084256832523cf0b9415651e59b360a4c6c851e388ba164c23051e187f21cb272ec18f024a39740358736a3bf111c23c46f381521bca8eec0ef05ad476e0308f94a2ab049487d50599c9e41648c94f339e6645528ecc6e317e2465a823c679208e1ba41e9835ca39711ec23e841723953f9e222847a9f573eac3838fe6a3af1c2477e8e57888a46820b4c597080e395a070c16901c11b2e1fc86ca95df100457751d58702158a403c44d100d34c61d88d309ddf0fe47774e3584be38d28e9c073195114761ed860486270c4c28e5119888a44648a951c7880e471a8e8c241239f15b42d051cd89de033c17580ad200b0b241ed900506d5471e30e85930b5d44a622291a282ff058478a8bf10b7a05fa7f3c0b106fe471c23e841b082e0f4c0c08fe72251472e1eb86eaa393106c23d46eb81621bac1ad493388f638ec499500f81620dfc23d87070c1e2fc43718541201d42561c89094a38f0dfc23d8fab0e0d47160a8910fa21e096a8e1c37f185547062779104a37f15f48ab51ad818611ea586c8e100be2c3279dcf3b02710f161e291aca37b13142d051bb852e373a8dcc21b04ad46de2db85da8c0715cc75e43198c060f6c18c51b58ae61c6a8d9cf1f22a546c67278201232546be2038f2aa35b3f341a64fab8dc62fc4058818303020f747d5493386fa24ca655c3b3195546ae1ca847ca353111475e40e1843603828d3c0691cbd46961888366a347394c2ed465b8cb61b128d0c5b9233f14ac2ed519d8a563892809c05902a12bce2368af287930dfc05886e317e2108420e9012857b0af41e4519b816240428caceb104863c9a807d195201d466627a82ad0e471b04391500f86fe403a8cbc0b1201e46561ee835ca3270c441cc902aa3230c2c8c7c0b1202546360be900f08361b8c3838fa4a31702c40be90478cf22fc43748707208d462616c83f28ab7139c2ad4fdb9d1a3f6c00e518781de0f028c2c0ef00f9460e7618ed6a303001c24c821ea2ff07bc6bd517d871e11f28bdc6bb0d2517de71f85f6a2f315cc7a251779e4e26b28bac1a7034a09e28b9cb831c9e2e128b8c0e31f1d45be26384c51e413fbe01d81088dd71bac33e817c883345b48ae8fef083145b6229852f22ba45ae57585daa2d315cc1e65167893a14e2044c5130111391608b8e4502f91f6622587d8a2cb3c7c23a5163804606ba8b0c41702e94576228915ca2bf10a4725515d813605d2733ce67019d456e0b08268a25b14a4896502182c240828acc09502e9455e29585d6a03f14a42298097071a05d4293c66d0ce21b743b1852686df0dbc80f515587ea183a0cfc665033d2ea62a78ba8a2a7111423c5151a2a20e041c989baa2a322641bc889ca29f26fc4e9837b114545365758174a2971cf43af503981620c2c81c81749fe3)))) (q (q (q (ReplayFast.packedGroup 6 0x3624108848b85be0b949378c88842315a42598625091614ac2bf82110e89122e24584f103a6134c6b681ff1b4d18962b48721042319941088d9c899f12cc01281dd099e0ab4297852d0afe1d1c24544cf8d8a1b1c31287270afe14ac24541639af233046be84b3099e0b7c9358d570a3e35dc6c18d7b0d7a0d3c0da8041006e130c6868c8302c635fc11981dd026625fa6bbcfb5099a1af40db803d24b10abe01782ae8d7b1af4122802f1a19330693586831aad1af612282471a1a360c35e82ae899f49ac6ab851f0d0635f42678d7f0986314486c81b724b233040208247064a34346c186bd0d45133e9358d57099e01041a782451af5133e2678c8324d6355c3418d7d05ca009428f8d0d1aee496466091e90d7a3ed46c18d0d190635e40a681330466266a35ec2470d7a360a6bbc6831afa12cc01e8c61069e360c1578d7b0d7b08e46bb82131af1133e9358d57006e147c71e90d3099a133c6c18d7d24de49646608239048a1af2937d20b014949b616f920aa4d7147c8bf81ef24d30a4c6c25267863602a2932cd5b03de35e2381c6c10e060ab429684f4a4b34964663517fa2fe36920e1c4d503851af66868d771af20eec10986bc807300e48215263925a026c45d50af9af607b46ae44f7a15e13da930c63524bf3a0c0cd525da4ba026404d888ca4bb226c04a895aa4b7132402081b6a4b336940f88d7aa4af091c7da5161848e1d22327c0b102b20254066864f0ca2105c761916085bb071c16e52558ae63c6a859c0b70e5140ae34183cc9f67111c0af8095216509f67558fb304f90d6e33e876f0cf21ba4058854706b53f86205839d1fc240aa929c2931b39444620a8fa31d1e16ba195c0990a5e0caa311c2cb06f60d72248c30b2221035e14e84b7055a1afc36286250afe12442b480d70c45463e8c7874e9fbf17047ef525188a61de21dfc0ef077d493e2238f1c8233012408c81388dbf1b7c2ed432f8cda19c436e87630bb6175c20e832ea28f45742109146a49b41d403e524b880e166c82f524981c6490a8c3c44d230d491e22c8f58900f03bc1fd8806a48b18847244c73812e115420188210cd63ce409c80e31d4244ec6395051812e160c3279050a487166c8d7524182b2208291fc06f195148f6019806f001a029a1a3c45707360d1a91dc44d01de05c291cc40d03261884244523783263b0291ac621081a121a794c0ff1e5148ce5758f86a463164c79e522b829a489e17e8fa29d7b453475e520f95d605da8f9d1f308f540e60ac809706ea40e28f3c54f0c15473e20a9228a2cf15cc8d44f6588221402382c4110b650bce1f982f302a513ce0d381a304a9123625791e687db3a0c73b81c1091a1c121f4c3ed07ca0fc41f48f6505e614020e1c4f303850d1622d82b30689458e2068488a1bb07fc3065065882a3e8c2d784bf239d3dde7bb84789f27471c000459f850e167c22e861f0eaa43e42f885f3098e0cdc2e1853a9ec7097c7074eef818204e2762c0291d53141c03c80a31d3f39ec0f14e739ce6028a029c12300a538360e781ae9be312548b34dc58972458a657c097195d36f63108db692873aa4280494180ba322249fce0f1bb6072c6f1493d9ada0744644493383ae07446de48e191c234e247fc8ff044e08c46e248ff9b9608ac6f848f1875e23867c98e0c919b0e1c1548eee916f3e8c25f90f0913f11347b14789896a07cc85243db8dc63c547cf83db0bf91e1e297852916dd132e229919e84d709ac3c48787099641bc47f45919e0e04947a4821520ca0a042d782990b6616647af84df21b9132e135920f113e1054301893d0bd2250c45b8447024a095c2c889410b6e24fc46685b10ae603c42ec84cb0ec23c7c74f48cd84d6483c44f859111c2088409282570436247414a893f04b61d644668603127a22dc2238159038e105410e92270f121e1c478850109d210d42188e8d07e63e5c035901d1266038c762491d9e3209ec01a810e91e309ac2c8893f116e25042f489430b6e180c49e844709fe247423a87091dfa467c47848e1824a095c20a85af1f4612fc0784591a41e227c13584150442187414185af0b22238447881b5222d489e24a84df0b4216c28d9d1b30ec1483e135920f119a3c14148826b241e233445b8f0501da0884098810b052e3522907d20f01da22da907d20f0e123b0c301893d00fa22da907c603127a05ec13583ff0262454c4a089298c3a0a0c487c1970531180e135860312820a0c45b920f11fe243c0ca889f01da042c69c825f11c1180e45b890f032623340ac8195113e483c47f826b0bd2250c22984ed0ce21d8c3018f02921f22dc2068621090e115c4948edb1282243c478520f8a8609aa487c0a90a5e026c666840d090e115c2e9853c8bbb1b7c2ee426b91e2483c49e92270c42103445b8f7d128209ac2438457125202a4297809b0a7a33c2135c7870f12489c907893d1efa250445b890f03260654466889f04d60a2c2ef89429efb10343108f1684d7114c2dc815f1efa19d476186af1dfa18b413581f10bb548760fe818aa41f22dc9078943243a483c4a186131282243c222893f113e3d1c3848efd234223c2907d20f127d401e7299006a41f489c487920f12820a1c915828b119a22dc0af8447245a227c7a387091d8605cc917889f050e0a5c7078133194a01cc2088f16a45f) (ReplayFast.packedGroup 6 0x4940a9805905562d5c24284271f2d0aae1558b5d16cf0dd482842ab8162151c1c082aa96af14f45ab8b6719062da25a8c3db0ead1b6636c832c8daf1b5c40e41818a8e0d6c058818091db3b6c5a992350c42115c5a58f9d16a11bd674d90a68a7f23b41cf8c870a7e2d7431080a90dea23d229fcc870a7e32342058ec1073e02a447b8c9b812e18846694c8d8a7e14a42058ec1073e14f46de453f8a7e17fc1cf8b61247218841ce8b570a8e36ec10081888a7f14fc643c39f143a102c7608a27073e188429e8f9b144914fe2058ec1073e14fc4ca898b1126264c29e8c838a521bca29fc40b1d820e7c29f8c871536156430c8c82990f102c7608c87022e32342058ec1073e326c30c853d16c244b43794c9b873e02a4205905719a6025c5b08b590af6324e2b9905e991b102c760839f16fe2d7c30c848919060e74645cf3716d114fe2058ec10a7e321e3108c83873e14f447a88ef143745046db453f88163b041cf853f0ab302a454c9035151e14f48488ccc8a7f102c760839f02b2286c6418b5f0ab2038c0858af508aa14fc333848506da160c5b44c8382b2045c1cf80a908ce114c2db8c83012e208481c8c410cce19c436a8bf10ec60c240be85db015a14a47258b6699072cb407685e30c422d360858d1c94370e7c2058ec11436045c5a685a30a862d025a6c39f08aa12142a18b3f1e6e2cf250dc15902fe199c50d80ef169a45e44108b58969b178c5b84a1b82fe199c0ac873513132bd45af48ed93123b6c50d88ed19062a342d185e31699320e6419239246a115c1d14c8396a22d4c91c86210736320a642c5470a5238ba641c53d1f362d2a11cc0a91991084e11c821298e30b2c2a380b1208a41325b1c117238e26524bfc4011ea1235e22b85f8919b3f143a448158802017c7fd47bf82b21cc23a3ce551041196e225865a8e8b35bc0ec8d548e0711b41f946c59d7604e235ec5931d6517062e08e8b10291a4e01a8fea8ccb0a0c14c448d804a123232dc3f9078118964998c9a8c0f05f438383d708ed15fe306906b0b1515a61f386068ab302a45af8a27132a2cdc47b80ed16c5084e1098a1689ef005c00d816d1955133e22488cc891f41ec7da85f0847303b411c448b81620aae8ec913c84cf064c7824247889a4772122c451207108e60778b30842703cc0768a20842318340ff9122838b01ec1aa8fd903c903ee93580fb0cca357207dc0fb038a1a0c1498dae833f067c2ac41c581f61a0c6cf419fa4be1c8207dc21124d603ec33241638076050e0838013014903ee0cf81430422058c0f881c5199603ec1228e8681f700f48b08db51b2a009402c82a71a2a05340998233077603ec6c58239042503ee1dd84b301f507160cf8025042212cc0b181f1098606ec86c8cc5196231440998221048e08e46688cc30776483406a81c481f7035407d81c58a5e196a0cfc1430422058c0f881c5033e31c486c8c8c833f435401b8ccb1b2a458471e8db5048a08e468a819f1b15071693586650421050e10882a702c607c4935814305be0b9417081c504ce32f4640803b24dd099e122824b008238f46388c8b0152029419e8013021e041c12cc4091e4107160a182e505be084493581c51a1231e401b8e3d00e601c411c8051024609620e2d26b02c607140a1821103e232f41728c8105be139c01980a5001a0a4c7d1806e838b050c172816303e2071471e8e8718e1084e32e89a0838b050c17282df0422058c0f88247038a324c1098cd0838b050c17282df02c607c40e28c87198a084e01b926e838b0eec1088239044200bc0a182e505be12cc0b181f1038a31c4661821300e60ac4098852f2419071601e819f190a01c403981231db9067e1dd802f0966084c93382b0828708440b18507033a050c2bf803d1d0e318411082450472067c2c082ab055e13dc26a804d04ce346c6cc802f03a618940e2426789660a742478d0f1a2215a413342af80a23bc4038812511ad099e26a81d31f9d067e0a182110afe3a1c11c8245044231840cf8c87099e324a0cfc143042215fc7438245044231840cf848b09ed067e0a1857f18c208447438221048a08e40cf8d1b099e34420cfc1430afe31841088e87044209140fe82ab0092058c03d81ff004a08e4259829d033a067c6c68d991b7203540ee855309a61efa0cfc143042215fc7438239048a088425984cf055e099c6c3819f0d7d15fe0b18211028612cc0f8857f1f6a0d3c71e8cd1008231c465882af0d7e1b1c7418727033632fc0ff8ccf0aa6134c278457f844209141238cb1091e3342267c48f18f2343c2b484ce89ef342c2478d72855734042478cf48287058c0f8926b197a02a4935821102c607c465e84f71aaa12cc18d81ff1aca15fc15682ab003e009401783b9190234247788143014a004c867810e8aff134c2a986c70afd19961498d6889ef49ac27b8c810917075424544f789ee1354935816303e232f4259858119f602a418d804d055a1afc74181c489ef1354935816303e232f4259801f205e33ec93281d309ee0702312c4b30d161c0c3494581806640ba245c4d505ca009425991eb033614b485842118a3e49ac6ae9259007a058c1a790d918c2368c1088d131b520884245848f805e12cc15785850b021b1c295848f0aff1c9c278421198c236a401e90d91b460d3c110823f1b22)) (q (ReplayFast.packedGroup 6 0x3b0c27c8f3915ee1b4c1df86e702720c34012805a8cfb186c2e981611c9232fc08b904d0cee3ce433e885711ee25fc07787d08cfb3f241b6845908d6058408b904d0cee3ce405885d302f6099427b85b50b7e14743eb886f042a216a28ec67d0ede19e43748547051614741ae4cbf8c3639240588fc906da11640bd846b04ca1ecc3d482cb09ee16fc3db8547208a4082013c5b908a618b47c785db004e01e40508cbd9cf64322620c46506360c2c2288821012e029c3338c410da932ae2de85b9111532a63a7837d0f65326e223844110d1322e2388f5a990f04847fc48f7854221d47f2888890af392442b46018b7a151c300486f854221ec7f2888a90d70a84435486d8a8e3462435c8831fca21ca434c2a10016006c00b80110ae23f943ea485d8ae61972421c2a10016006c35890f91063166c083480f881a32323ecc3fb0fb1200620391088fcb101c64647c9880e166c1e647ad81e634e23c2c46b1eb515662cd84090ab110be68f8d25044a08a46e643e390ba18741f18f310ae604943d6880f0fca200443487c90af61e121f1c80f10de21b442e842f106220044348c4910d60f8c421828311ed0f8e42e861d190e0f8c2d78573100221a4624886b07ee10bc418873f0f91321e624880f10de3d6c0cb4c4988d6103488448f788e61f240cb80f918923d6a437c85d0c3a10bc253801b0cca087c4378ef70fc921be400886910ba3b6c43584410c3a1994421861304ea21ba436c42f1002002c47b485d900221a4217883110da126c25385a11e0621ac1fb90ff0f9121468bf8d5c885f200443487c9085e210c40787e510ba21b4428886b08d63c0c7ad85730f7e1eb2428c85102be200443483b30546128424d90c110de11bc7ad87ad0e6215cc62dcf31128616b242ec80f0fca1f242178843100221a422685950c263c0c437827510d5214630b862110de4304435480f8f0a11c400580111eb632343d6840d082221ac428806f00be0e44331c3a7195110be1408663085e3d6a331c2810f922004434800b00361eb408480ef0cc621ac3108d488cc70fec07780bb0ae6198a400c2a11fca101c43688010b361f2487c905f1e420f34435886f08b6040c2db885d0f5a3d1c3848efd24a2203a400cc9b10d60a847f2886d190e101c64588310016126c7ad88010372203c0d48c5a99370a84005801b0c421ac48808106990f0a446434c8d88e204b48844c878bc60a847f2886d080e321c4358c8b8f5a111441882a10016006c3e4810722d22cda643cf5b05263162641cec3248130ae0ac8f8d20792dfe4a68ae5016230aa5bdc42d21dd2dde0ab8ff296e3111c8704b6988ba3c825b1c4570905205608b881496bf0a0c29e4b5781360254498469d851e1a740f24b5388b2120a5a3c2311b892cde7a380ed204d2a6626691d081af15b4891405b80b6035a513c4451f7e400250dc3951f65265633388208db3119418586d50db1262678f8fe691ef006c08748ed9e3e3d1a412c54707b5208e1be8547231d202e2b480fe8e3f396c730806c8ad319ec7c98eda8a7f163c7ef42ab8b7a456a10ac0ef12fd03fe03482ab16ed01a6411882500d2289c4ca80ff153208545a3844704ea2dfc7a387091d862bdc59b861720da0ace2b4860c842b01a44ca80ff1532289c7a387091d86150c59b80ed00f903fe07f8b4700d22654513844707fe3c3459b80ed042a41847bb421591ee01a4842899481ff2dec09688f700d2265451384471e8e1c247618af7166e06cc02e825b038e1c4c32b88251046085484380cf16be02b484487290002001407f9242842b0e5447b406980d22a64090882510461c7a034c2ab16ee01a447b8e3b0e0e2fc4371821516d20dfc1598b7f23362dea1ccc21d04ad0ace1558b7711ee08545b481830a8209f630b860c842b0aac5bb8069042a2d1c220827516fe209441191ce842b01a41558b77144e08540478b36842b3d2410a828104f23aac102820306d610dc13e406985562ddc47b806916be0f743848ec30566208451342b391da2a640ac8a2680d32dc4513806910162d1a034c8ed15322dc429f8b53144e0aac5bb84471d6203f408080e308b60acc47b88251046262423d90b50e0e02345f886e300d20e645bd8b69030602c480885411e5a2dfa4c4c8f705562ddc1ca8b7a91db2dc429f8b53104a208c72e480d8e8e0f72405c2ab16ee111c29f8b531d62038c7ba880a80d33f44034480b85562ddc47b84470aea2dea381c09707ba39540b746f5815a47ca29fc8f705562ddc29f90948ab3040c1e6453f85562ddc47b870b0d9a0e441fe8409076204940d980610a7e13bc5bd453f85d63dac164870316d1121e2a18485824a46e448e44278206490a207c6f5217d0aae51384270c42064c0ca8a99000223dc4ca8b630eaa103c24282ab16a512161b68159080225fc373866116d23b0c1cd8988884f1034513862111ee121c22b871916bd103e07180ed01de2cdc5b8859b1e890c6678a86e30a8e0e0418c42ab9c920e746458b5e82a714fc476839f0cf614f40a98a1d144e28942948dbc82a70e7c054867b0a7a054c155840f101a202c8e78b60881f025c6698ccd0c3244b45bf42ab8a7a23bc47c88f50c32286a0a9c39f0cf614f40a988ef11ea45046de4153873e02a433d81530ab2326c406880b1cb9054e1cf867b081e) (ReplayFast.packedGroup 6 0x4c402f923e90b7321c3ef4855991a1f7a41ec5410a8e09f4427483b8fea0f8c25284a10aa221b43f5483989de3daa419c7f308e60f641f187eb06fa11ec386873d1e5a150462387da90630a84005801b080e116c79088311027116c87147c981da1f2441e48119ec21c22402c11701620dfc823918c8c0f111c0ac837f0162411c8ec86068fff1c2476187ef888e3b5a3f2c0e30ae61b5a3eec66f1f1d188e31187f48f3720e42a3883c8edf0dfc3b74767a0ea3dea36bc4531f1e19c43b18ee286df3fb480b836e88cb16e4232830b0dad188e2df84f68bff02c4683430581de33e2083c6b1049643e202dc3e30ece188c1bf85ff00b6002c008810700de1e6c18287a88f371d9c2ff81070c46016c005801100de0f8c1bf86638cc6017c02e87fe860b1e6c0308662820f041c30b860d020e11bc20891090ece0a8c15085ff0022002c036830509ce0f8c311837f0a821f743f287b28fbb044c1bf8c8d0fba1fac3f2c3d30ac51f761ff837f02c2462a311c1070ece17fc02d83e30c2e188c3e0c58b0c1a10ec82d478184120632311c61710221fa43d8811702c202c40be86790e7a1ba43118855082216cc43f84e723a919a60af84471e96147604a8668820f1f7408383e30ece14741bf85ff05421e043da8fe51c46165430e87af0a3e16b43d98ca909ce440a3c0c7dd020e0f8c3b3851d06fe0ffc23e870d0e7a1e043ea8e230b2a187428f85ad09ce15943e8478187c6016c2ff87670f0214741bf83ff08fa1c1c0bf87dd020e3ecc3ed84710f82165430e87ee8f83002c0088c8d082201bc3e086628fbb0f8c3b3851d06fe016c2ff8781088a09d43ee87b91f661f6a3eec51d07c617fc3b3837f0fba1e5c7d987a28fbb14741f1876706fe11c402d85ff00160044646812d1002104403787dd0f8a017c33147dd888a3e943848ec31f663e3c07788128f831ed402f88588f770f8c25284a10a8e15441d28e2c8ae3151c713451d8bfe016c1f187670f02147402d85ff0ece32343d887cf0016006c00b8011080e1044439810900de2154077805f18f20004052809518dd147602d876707c61fa4810887f085f02c42de851c820f0f8c02d85ff0ece1e04083842e8a3b0e0428e41078016006c1ec81070f760dfc2b887a50f2e289c7b987af0fca1e622b8c01b04ca129c10f8fa504ea1c2477e85711dee1f722b8c2a1144e3b8c42e85708f771ec441b87cf02be13b4333866b17e231ac8108b4f0fd21f94439442f80360994253821f00b617fc005849b0f761ec441b886b07720fec079810d0f9e057c76a8573037210ba3ddc3e300b617fc3b3837f0f7620ec3da83d921c21f523ddc3e30ece0dfc2ff82a11fca1eec3d287af08821e5c0af80f91f711eee1f1876700b60f641bf82a11fca15c47d287091d86006c13284a7043e1eec3e0815f100a48ea3ddc37f21c21eec08982568f7738d43dd45718016006c00b80110ae2438441947818f6e22141bf87810fad1fee0b091208f03057c22387fa8ecf1d9c3c087948ff73d2c8708709107a3b0c0b987c98542038c07787c910f51e061f1805b0bfe1e023f7c3b30546128424d8c5a8f031dcc3c687750c261e4c3c090770ef91e060af83ff0c2e3ad413580ef1daa3e3c2b98ec320be1c242088f4b06ee1e02217c42f1a3e089c11587fa8ecf216c3f787670bf617fc02d83e30016129400d84a10aa21ddc3ba8791025a3234238837d0a8e2004208826b02120e9c0778d4a90b7016c3c647ef8ece016c1f183d920062fc4383878d07fe11dc3b7c37d0f211d9e2ff87728c0b23fc6ec45ff84ca129c00d81251eb6095c10f90c7052208ec78c447f845e361a211c2a10016006c00b80110fce3f943b343d987b21f3c229844d10d50f662228c9a80b711ac7ad840d07c6002c00d80170022016c42183d908461f9c2b885ff032648dc0af8cab188209aa211c3e300b60f64302830b0636002c421801b021211ac1328465002e0eac224842303261ee4053877702be03bc1ba809715ea32dc333847f0daa16d427b442387b211241d583e300b60c2c20684650016006c00b80111d82203c3dc876702be16e4211867110421dda33ec7d70faa0c6c1f184a50942126c2a88537190a1f42302c40d191a1e621ecc05b0c0a103464687e280b70f8c02d83d908b20a847f285d302c205ec235826509ee16d42df867d0ede21a4301845102711dbe185816108ca11243f781390cea400c3ca467d8616058423287af0ee61edc3f7867520410f6642183d90f5e1dcc3da8797089640e21ecc00b1086006c0848621061611ac1ec8117108618840b0840d224a10ac781860d090615cc2a0836d0dd609ac398877487b30c6c24d84a50a6e005c00d817b04ca05b40b083b3195643cc21f81390f261e4413587750a5203bc6a74139822e0f6202dc3e300b604e4302c40d0942126c3108e490a0216ca09cc13902c2002c00d801700221eac4328117209a210c3e38675213e114c8c141398f06115c0bd840d08d609941d9801b002e05b442187750ee609ac8798c930f7d016e0bd840d08d609941508fe508b2016c3b9826b09ee1dd42df844d0f2a0a2c30290630ef9016e7e4836d08b20a847f285d302c205ec235826507c61194005801b002e004433e87ab213e045c1d583fb209a13dc3e386750cee16d4226857b01de))) (q (q (ReplayFast.packedGroup 6 0xaf622d82bc879332840e68dce878b117c144436f86e224da1aec1b5069e125c00281ea869b05d404a8b58869732d465c822719650c3625a90a6860f0dd424842b586960e9c15a834c845308a423f4027903a009a182c415031e405217fc3f70e5905c6333889e81ef113404980f702e10a162db916c8357111c59b411388b60f12066c37b0dcd02fe142905c81770254066406981de02ea02dc0bf035601a43dc805b0fbe17a43fa862107c6002c252801b094200443f585510a8e044c22b8e490bf21f8403787770f32210c084805f0fce03bc63e41138fd61884252849b0fc6044c3dc86210ba619ec22c82ff08c2108c3cc81570ae6201c3bb411da29646da089c537023a38ba05fc06902260c1c2f4830500d21f5c31081ab07c6002c00d801700220c342fc80bf0f2a1edc42180b10f92042467c430d88ae219c79b8794860b0c1c034830508aa1164253849b1e0603942d0430580d210340d583e3002e004431085f9090602fc421836d060a1f3430187af02b2045c1868e4910ea31c4429430d81621f340058017014e32bc430430580d21034310848306da17e42fd83e3060a1e5c3ba80b1061a1f1c1ae85470fa10d761f1830b022e01a431083070dd6055c17f867c861b1dd43cb80110356005c05f85fb00d20f8c00584a5094239242a887d10f8a01bc2a3805f18ed0c1603483050c4217e43b98f030ae61efa182c00b00d218842fc801b10860424206848306da00440d58017017e0f8c058830d014e32bc05883050f550c361f181590bf601a425284a11c92154418687b30f5231c4089c11318910c3605883fb01de1b9c67b854710ad0c1e034840d08d606ac02d83e30c421f0c0ac8307109e1e143d38843108e0fec22680ef061a13dc241877f0b6a0db409c86e71082392441f430d8f861e144218847089a1e9c0ac845908ae350442081390efd0c1e034805b0c4248843e187a710863c0c42385730af61dfa17fc46b054a0ecc22c90e880d301a402d884905fe17a444242ff80d20c1c3d881ab0fd21f3c17f85b7022e05641f1887f061a05f433a8efd0996206a186c0b10f190c1e03485fb07c61294250887f0aa2151c03481ab0fd20f8c00b80111eb602fc183878c85ff01a40d5805b1092002c00d886b11060ee43e78929060220dc08780f905fe3d6a180c61d078d0bfe30e8c4c851f0e041ad41ab901e01a40d587cf00b621242f488850f1a0f8c00584a5002e128440d80a5012a21fc2a88547052e33ca0d5c06900b63c14424411b8e72420a036c15909d901a608d806900d904763f185290fe501b623983a50022005c05f83e3023a0dfc02d806d035617a414780b10fc61fac3fa81830fe50a3e24d84a50a6e0dfc40f8d048357126c2528537108221343ef884b016214a4682406d88e60e940088017017e0f8c08e837f00b6187403685ff0fbd01b630e8473074a004400b80bf07c604741bf85e900da02c43f587bb0fe901b61bf8d0680d3046c08e83e3035601b41478069053717140b382831e1501a61bf888b10ca22242a383d3220e01a2147c06d03560f8c08e837f08e60a841518613190e3cb41d2888910ca1ed42a083ff06de0f4c2b1885909ce104417f406d87c604741bf847300b60a8400582a300220e94425835d107a20fc386841106020bfc39e84e700da321c780884e835711cc02d83e30542002c1518011074a06ac420884b06ba060c41f884f08220c04643806c83573c1423983a507c604741bf800b002e17a405381ab10c6219c14b87ba83570dfc0d587d1012e0a5c67641ab888a060c37f80970fad04763c883e30f06016c3bf811d0f26060c2f487948307110c866411d87c61e0c1b8805b0efe11cc30487950c3a1eea08dc11b023a1e4c1e483e3094a12842f4861d05061e543c885510ae1047622283c9023a1c2477e85e90f2a16dc3bd919f0f2104761f1876f08f5046e1f1837f079211cc02d829b0016005c24d801108de322c05f85e908ee02c41ec81830ee21f5c0ac86071f5611ec7dd87070226046c08e8417051e0c347ad8f070d6e1e6c40181b90c5206ac6224183879211dc2f4847307b20f8c058837f0306151c3e8847b0e26195c0668095104d11de23983c9191617a41f1837f094a12843fa87eb0aa2151c1e983d90f7211ec389865708ee0e9c6368f5a88ef158c27390ed00b2034404a87da88df0f2415283b308de20c43cb87af07ee11dc87e87b521fe3c343d2447787c60dfc41887af0e9e1c1c5f8800b003604243cb83c908e6005c00880bf0f32065c058815919ea413407c81131e0e1e92237c46f0016004403783e306fe11cc331446f88de0f2423983e30016006c4188197021211dc3dc87e701de347441d8611106511de1ff837f08e60f6423b870717e2201408b904d0a8205643e885471e5a1f5a1e4c05b07c61dfc1ae883f07921e9c1ff846f0fbe02c408b8fbd0f8511be2088c8c87930f8c02d877f10960d7441f837f107a1c1c3718bf108220f2422f846f109e466c42a446f88e60f642fd846f190e16fc807862287931f0c1bf883d0e123bf4383884d0792132c40443c99a820f2442d884e907b0a843a788471fca3f9c426435d88e6016c42583e30efe0b7c1d3885d0f4e0d74383909486bb0b2c1bf86e310d220f41ae4869882a02c442a485d85be1dfc1bf800b0022) (ReplayFast.packedGroup 6 0x2964096818b017a09ac6008b5906fe19a227ec4fd0afe3c14561457f84d60d6c6058a5923fa0564606839508f60d363848ec3069913f6135857f182213f460785b706b6302c60683951fce1c2477e87f316b113f6135835b181647f4606829110c2217c1ca847b0e1a1cf430e8e1f0752480c3b785b309ce13f42b2851f16f613a2513c05d1eed23fe38986570fe922de0d48cd48aff15fc2f48bc28aff23fc4e390f50c2e218442f88b70afd23fe1ad8c0b0c26303c2228efb0e123bf460691a116b11e062c5860d08761e023e0c6170f811a56540869486b709ac52c8c0d06b6303c5ac853d015214ac04a8ce1052233321adcc0d04d619ec4e3835b17ce017c7be8a591732042c0768c7b16250d6e33d89c7244a2b0c30f81170c26304422c840b226a2d4c52c8c0106da05641ad904c91ef049408f48ed84de0952300c28b0c0120e620080631071120e310848291c31ac419c8754911732946ed81db1c4122266718e2503e237ba3edd1fd08f108ae1158df71b9208c470042d185a237f2115c7db1b9e08ac70a436385460a941b1805a910b020c35c85190be921fe04181ea90f70a1c43d8a1688930a0c87543f988920fe20e2c509038921d61198d6690d32ccc00ccb39142e2cac7b98a888013002400c810e90cf3964839421590f6219c43a882f042a1874148828710d219ec43f896890d30a1c417887b10ea08544348287105e085443a861d05222a9c43fc28b1b5921ee43a8215105e0a1c4f7828b0c3a0a446d648758c2618741488283050e28ec43389a910a710542d7812510a63c62437c08321b521b607d8d96825703e407689ae816f02dc095486b8516494a434cf731186286c55448678c3a04c410a882f05220a1c76d86130d7a21945528bab1ee62ec2417c2911057437c0fe9088830b00cc2c08184842b0a0c1438215153a20bc4158867029e2662433c283050e0a440988a2b0c3a471c5c3886582162ba210ac283050e0a4451588fb012a08548e38b86842b056422681750cd63ce44328b8908b2187c33d869513322e0408b821490cb439c1ca8b8a879f11741e7486381f203b44ee485d90ba34ac6f5822d1bc9217642e8d2d044a379a42ec233044e34a242dc0ed24992166628885890ab215412a48598b5a16cc728912a90af0a2c12348559ca221223cacd370f2a349a426c0ed1099001e00980070149214e1218256909f05fc333435f86be213c11882331a4d213e6a182351b9d213612f8d2090973cc412b48499e62096a421c293052236da3a2c8430e8a35aa421c8431b2a072c6b04843839e074c6ad48419b2232240ee8da2907f15cc79e47bd872a1ef471c483d872a159240fc83d103e3d04121883a903f207c41ecd911b12088c11382251b5235741258d12907736446ae822f1a2520ce3b0866f02dd209e41388e507122372413c39507162c5a40fc1b91cda26f20dcc0411f5e12640dc46ab872a1aaa407ce031ba2203c118822f1c2e090c6a2480f9c0637441118df88d67057c35941919e5e10b40c841238246469a404c45b080e3c820a7c18f0242053a403c445103a0e2481148058c2e200e108858a8ffb0e3429486de8feb02547b740b5816a189c32447f3888a467a3f5c70907b91f9e20686211f151f8e229838d012e14a436f88208fc3111c7ba8e3a8fb7088c1138ddc8b0b042c2c2824e8faf114c7d847cf9cb21b2a298c5530a611f26259802b05591f1e25881db1c611f1602581cd00cd1f0e24a90d08f7701e40e681ed0d6d1a2601086888f7303ec6668d8103da358a3dbc40707e51ece02d904b0aa106ee26481ba8f63111c8fc816e8dbf107c21086df06591ebe0af901e8f5723b43b047a99a92171e1488d1c87eb171c1fa860c8f4f380c70882951b251e6e0af8453229a3e9a3ccc073058e32923cbce19211a37f2193c0ed04be0c9a050c63f01411e566e782251b911e4e1c4900710391e462b983fd2231009e72b80268f0b042c6a44783800a3f523bfc453104214a404b85268b9710343b742118c2e171c2e582108edf1dbc2d7477b8c3217e225fc4c1097e3c82241c40d09051dde2238d348eeb001c0384771888e1c420c8c19121591dbe25f85b285a308946a441559f1e0b440aa46a9821640ea347c6a90d1d1cb639184f48dff12c40e784d509e9198e0e681ae85cb0b943314609946e03bc5d641bf809606fa086c14702190f861f0911e863f031418f86088ddf135c85c917b0a911bae1c8839517d50fe61fc87fc8dcf1b9c1c68389123d1b9e48c839517d10ebe47083af1a4608c46a346b78a1242fc73f81e28cfb008406380668c1318241718e710dde430a2c2c0dd02110f4e17083d288fb44a423e402f805e1612331c02523d5188e1c58dc687a700c41e9406987ee01a2183c44f060d033620080cc877f0fec1df461188063a82304c4b324210ac625d82b08c0f186c923460383ae2d1a2ffc50d1e4917ee1fd91868b9b111c8fd45bf8c3a478a0b4c45b02d115c61c0919a8ac70e348834537871a44ba253d151229d125e1fe917c8923115489d42b180620ac223fc617082a18342a7805b09e648a223bc4df1f4511be1c591f4883b1144237841f083a45ac410446f88a2025c1968ff10dba10843af85da884705648ac43e38392096a1ecc9a901de28ea1dac5cd07690f4e25d86870359)) (q (ReplayFast.packedGroup 6 0x56413591250b6a17245a0466989b616ca13ec31b00da04d45e88a6d04fa19a43ac8ad502b230b41358c2f0bd230c42db85c916d91b5e1c0855d8a8e157213ec135063601b45e8886b1e0a0c6c0368c2d13ae29b409a8bd115aa056413e86d7175617a430e8c31185e16dc27686710ec6132c5b6427d863601b44eb8a6d10d609f418d806d10d604d45e882811b5521ae18d806d13ae29b409a8bd10522065c786810b175603b469c825f16391b5e18d806d026a150c5e841358dae115c34e86d7026a43da3fdc09519a504d636b8135032609ac22b89d915ae188420692450fce120c2d98bf518420db4273881480eb042c03a8baa8daf0c6c0368135185909f60858aed175504d613e81350aff0a4487b455d8996452c623427d863601b409a8b6d14da15fc13e8c310aba20ac56a455d8b7a05fc1458757099630bc30e8dac84fb2db4536887310e20994309861704fa30bc14485410b7214ac265906d0ebe44ac39e823d1f4215722bfc291026b15fc22b81350d3b18842fc41358afe04d487b41818516367209ac0010afe09ac34e809508ae188492287e70906338c1b6800700b61034310826b0326099478184f30ae61dbc2d985df09ce0f0c0c08255026a3df4737469d8afe43dc4af857f063601b4168826b08ae49143f38483149e298c1b6805f0ff602c4733457f863601b45b68a6d0afe1b5c4358c310c2630bc2dc845309961d84337922d0d3a2b52435d22d053221ac56a46d782be09ac55e8c310c261b5a55ec18f15aa0a2c14b8e188daf30bc2dc85c988a6132c57591588aff2db42bf8c310c26185c617858b100614ac2e48e25242614e22bfc5bd13ae29b45b6826b012a1b5c3388763099630bc30e89c7091e2c74085857f17551b5e316816f185e03b44e38baa8d9f0a2c70c4135826a038c36b8af713b506064ee8bf9184a205456d4135826a25cc4e8828b030104d657b8fa71a92383c3ab8761026604d40bf86cf159a3dac55e4af795b22fdc40a8c2280eb0b4441c80ed1a92187403a483993ae064c4b942d194da064c4fc407580ea383c6a482d1046608bc7148a991bb510d67078d4905a208cc7378e2880eb09ac3108c2f13ae29b4229815f064e2c72036c34d00da152c03a87cb0f9a473c53780750c2629c4222895f1df61c2477e91a1144101d657b807512be1f2c3e6814e80eb2bdc53985bd14de1f2c3e6847307fe04b413583951c721c1c38587130e1a3c5436686570e7a283402e87bd01a202b4046818d085a10d421c8b1314c6151c41c8561149e147c2088075056a1ca2589ce4f200a3e545274afb905618744e38291141a3d8c5194af794de29cc4fc826b0f6705fc38391ab07ae0f5457d47378c2629ca2bac4470ae9152e2a5847f0e6d11f61c7847c8e6f01b42a5841504d645543d9818f1da60c1464680350e6d1ece3d98ad714362a4a3d9cf73186a286c5b9454d8c3a214a2a5c06d02be111c1a68b1315ee3d1c3848ec30c2e09f4401858b077a152c2a684f3085610dc02d87b307de484c2d684c11e452c5e86e884896272bdc7a387091d86111c1358a27036600045b78b7300ba3dcc3de921f15252bde4ec826b1436263a513c15f22b126260f8826c80db01b4513834d14861d644fc826b024a1f2c3e6841524522834537866914e60e5453885b71fce1c1c385871317e21b8c78a86cd0cae15c4531831120b226245274a2780da0d345138847108a2bdc584d1cf17ad2bde423884515ee053c5594af797a6111c135839508f61c4c32b870b0d9a1c1c78a86e317e215c45e6831117a60e54092905904b62efc0e483fd1612444427780610c3a033c1758bd5015a16dc8024a2780da289c1a64a5986d6016a513c1251e0e095c10d891d0cd20a5c832498987fa1e0603091cc8cd3049412d81c904ae0874279845f0c3a11248888e3f2362016a166c9890ec101b60368a4308e60b34538895f0bd229cc1ff91530e123bf42db844514de467c51042cd8b8a0a0c166892880db19a452c806d17aa289c096825b15ee2f5c30b878095ef0ffc2db91530e123bf45e984cb1681289e52c806d0cd22f5455983ff088e454c3848ec316821a76211826a80db2964334806d1e1a042c513826b15f204b422385e904b62ec4076820304122c8c12f83271a7634ac69f815d0a121a72513cf0504d60ffc2238a270b6e454c3848ec31dfa176c000852b012a05bc0768bac944f0ffc2238baf164203b412f8a2680db150c3348a591e8e1c2477e8ec30bd201b45748baf0b6e2eb42658b3095d33d1c3848ec31dfa111c076807d15d101b661b8adb00da2ec2574cf5515b22a4c8cf8ad694b319a44e38a5905362b0e0858b8701da187441582911a9129664308ab31457216c5c389c78c3a1654798885e90c311cc4944669935e218433489da8fe70a5472346698cd216dc2f489dc8cd327643f987090cd23f9a3f9cefd0fe6263a430c9af088e27641ad886115f219a484e80ad08f648044e84861888e2184334847a90c325cc0ac87091d8609ac8ac898e909b456421084ca8cd30e54135457f8352213227ec09502dd0d6e30989dc869b13f45e1835b181615fc5618669031e29648fe89c704d6057c1a68f4690bf187478b85951c4616b412d841124260f0a334c669138e15fc561886110be053a334c57f158613f45e1835b1816) (ReplayFast.packedGroup 6 0xa0c036834d04d60e344fc895f227e28340ab843900ba04ac89a848a825709ac066895f00ba02ec03a811b148601b41a6838d13f2045c527812b080213bc3038a3304be1fdc722862f015a1b4208dc0bb019a1cdc06689f902c209ac03a80bb08b2187c4af81170b7a0a2c80186750cee10bc3578f3914c644d4527840100be04f47be8a32817701b41a680cd04d629c4510809902360a5c066806d04d629c41a68a21013202ea095c0cd149e01b41a6838d13f2257c03a8a630c421034438411b869a14f4054878719990336066812b04ce01d2066c0cd042625cc4ec806d069a01d409582830c3e11641ad826b071a17142fa851f0ac644d44e88583023503360958213050601d430f85c508b217d42f984c500da44fc1a6826b08d22b5c58f805d16ce308489a80cc88d304ac14180750c3e055c036834d04d6025c2e284590bea147c3098451071a158c89a846915b62b3418585470e760cb22b1c28300ea187c3cc4469822e3cdc1c68b1900ba421c32886071d862e8c0768af48427084c4b989db04d601b41a689d906e70e340ac877e842711a4109856315ae2fd403a840b02b230cc135806d069a04ac2288373186a16dc09c8621184212261ce84888ac7084c135806d069a025c03a87db04d601b4221834c88d30b7c03a821300da1884494421384d601b41a6809700ea1884036834d0a7a02a4000821319e10dce578807484271e1c2968c32819719e432980ca8257158c109812a8313064c05e8188842701d430f819300da0d3438c826a8257158c13e8213135e2acc08b807508b2187c036834d06e62f3489a826b177e025c02f8f7d02162e1c0958cbb247a31fa1b9cf3704d50b1e0bf8994842701d422c861f00da0d34228821312e627641b989d1226a09ac04b861313ba0a2c673923d058e329a1b9c46906160dcc30989dd0b7a151c30087690ed61b4c3749132842701d430f826b081a3b6c1488613131e084c7be810b1549084e036834d08a2045c0bf828b0cce30ac8318a270425263e03a8edb0522187c7be810b18ae2ec2494c34d04d6025c02f8cd3247a32522b1c0750ac621ae0c98a8124691f6e29e80a92286202a06dc0db2135158e03a806d069a158c3ed8bd515b205fc333883910151f6e03a8f030ae609f4036834d04d6025c3cd901f17a5158e03a840d0c4209f42b187db10f221dc8348c368fb701d4781857300da0d344358fa68ac701d42068845108e48a45eb427d82b2057c55940bb869a14f4054878719e101d603a8f5300ea24a405d8a6d00da0d344af83ff14de3fb4538852900ea17a453985b7225104de12f8136817709f43ed835b13ae01b41a6845113b20e2413585750e121c4c38686db0cae1cf44c7852d0ac644dc05d90830a820c24056910d13a111be04b846e8fb726847a387130cae1f6c036834d04d60e2c5154ac3a21a0e92515c07504d63c1457c8001015a02ea4d0c06d069a30b403a827d0fb609ac1c680971eae042c5d580ed213a0e940548cb690b7187433247db80ea24a413e44438a520e3420e427d80da0d34135827d13ae276c1ee87091d861f8c4ec427d80da01d413e8f0d069a09ac22187db175e03b438147db84d62be4056838b012e0f7438986570196017484e826b012e2c648fb8b1e888701d413e909d00da09ac1a68c2f183e0dd420e8529185909f613e897302b2276c036834d088627742db8af684fb01d413e87db10f221dc56c906f10b62eba3edc27d1e8e1c243ed806d069a1bd45748b308fb7150c03a46f59dfa3b0c8a344438bd201d213ecad502b230bc036834d00ea17a461885b722da2db203ac07504fa29c42218afb12bd110e03a827d14e229b4036834d0886290c4fc82750e6d09f603a8a6d12be0ffc036834d14861f6c3848efd222a288203ac27d135e01d437a8a2b1566271c56146f584fa01d40368bd50dea1f045eb834d0b6e26bc7a387091dfa49445a046f584fa26bc03a8f470e123b0c036834d156605648ae8b4084fb09f403a806d069a1144589861d16422c8c08589a110560a4421a826b1c82025c1c586f4964709f44e38b12964325cc7b9835a9627276c2dc815f00da0d3457bd16d131d09f603a806d069a3d1c3bb87091d8620e413e89c7166109f6036827d00da0d347a387091d8620e407f427d87fe09f41a64aed86d62af621484370be501d655e8bd100da0d345768ad517a220ac14889c700e92bb63098c3102fe199c41c8b6c957b30bc5e88c2d10e7057c036834d103a21ae3b0866f104209aa41cc15f22b90b462b9825284fb188c135406d84fa01b487b413581da25fa066c073194901b613e819510d604d430f82831c9209ac0c9831b00da150c168887313b229bc5fa8bad0fce03b40668c2085a3042c1688839154b315c552487384fa09ac0ca886b0c3e3924309887312be29cc52787e700be0e4c245ca630a8e122a439c27d08ae04d4435861f050617142fa8195000209ac04a8483067e338a438c515102921ae13e81350a86188420692450b5e1dbc34ec5b30b4216d624f8500826b09f422b869d026a09f45e990f7026a26bc521827d032609ac5598159022e16d430f8e49177e017c1c9861317ae31c45e6839b23a516d609a827d148626bc5ea81931566045c0ac826b08ae16d45eb92450fce120c5df8bcd06da31c22dac1931566))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac7f140a7814e15a459980a70ad22a5421680a7026220bc300861d014d107e8e3861d0d510b2e09882ca864f186c35e8784814f10b4053832716650f6e84e8ba486af038c07791af00d90c9e07f842d014e2a545bc88f308a60d5c5a1815f064e06ca1abc817103616dc3ec806d080e11c42298167025a17e412d82cf16b61c745ba432d8522479218cc45b1e350b4e02e8ca0859f0ec43a940a786ae029c5558aad1186114c310840d15521c7455092450fce2d8c54f8aa306da100402f8f030b6615cc2738f8720823daa165c06d021603bc6a4428d81de1942053c3570596234c3f687f115ce03b4310840d15c6029c9228ac9012e0e340b786670cda1b741468ad3073a0b4c2a78e9519d90a36371838d012e11442a3830b06320f6c7cf832d0b7a16ec16785230519029e5718ae701da188420681311582029c02f87e715a6151c34985b309b60f02053cac9012e04c4560865100be01b424880a718e90b2e1ab8a9b1182114c54b871d151e49143f38a8d05962a421abc6210262064c2f1886500d90b2e165839301da151c20f83df12fe197c33086e31d861f941ab441f8b6e3ff42fe841f1ec21da2349cd510d2632b23d3c3fb21fd17e610e8ef6885b10b42b485f88d6725a4300d1c70d5110b621685f9932248b454a442d81fe188435991010bf2065421681531e5e2a2454d860115251ace4cb8967130a064c2f181530c0201b20aac12504ae1e9c106815504661aca354c6a900d921de36f915c8c2b025430a48738152116c69848718b6e132a42fc42d1cc11846226845106990dde0778376831314ac0c484228a2f2e741228ba689231a4c30840a78806115428b80a70f061242427c29724a50b6e1b182da8a6312b4298431f804a0c7a423c5571dc106e611f81b88f8f008c3e347c9864a1f221dfc44d077d1e1e20487868de70c6c63942af80660aba209c31b0de50cbe227832e85e7104c1794815a2ea3f6a293c44f0a4d17062e085f086f70dec40a442388a6108a422c45312ee1c744b748339d62092479346ef86aa1bba083c68d020d200608282bc8287145c0a188e081fb03f407047f78cea1b948cb47e5883e13b2151c2a3054a29622c5c3371c490fd61fa858a8d67114c35947db9d1a1d1a3e7d00f17511f2e3e5826a8f9b15cc74247cb901a152a3ccc05b08da20022acc59b0ab11e1e08082bc8eff0ff44b6477b88f6125c1c491771355156679885588e3f0ec438f477183fa3902317c62f1cdd1db6203859b1e5110861ee8703101a0ca438480e308420a9c77e91690bb10ca604b832907b915662cd81030ab2109c75382c30b591d4e2728747876205a422d873b9cc63f2a39bcaf32312398a15cc2b907991c7604b87fd203d198e34687528973369c6448da91ada357467e8cc7004212e433147199d621f9479346d181c61b2e2b991ae8d6b3c9c28046af9d0214e21bbc44d06ed1a561c980d08cf316dc3ec424d849a093a33bc26f04ad0d9e07783668ca3025c1b3462f85ba02f47204615813624aa306c1f3198d177e07c857d0bbd181e44a88990c0316dc8f045dfa46605ba1b3c7cf02dd0576184836682b7117c81440b5883e10840ae815b0eda02d22c1c25704b6085c0e390b28ac7057c7c087308a9f457c89a424d9eba0932260c0951066132a245c1f91bdd12161c88aee88d303e41ec442f898214021e0c5af1d1e16ca1bbced10d950dce35a83c086b70494832825685db13bc17642c79a26367c1dd8da884270834109427d81c646d2109c15f004e16e4136418995d6175a0a7c0f90e39046e1bb89be81771854306854f00b613cc2ef40758eae46da036c07501761f343e5806d029e27e2036c1890236187403a8415017629bc33d8a6d050601b41a683890f961f340928f3d1f461dbc12d8477078607f470f8ec705de0e940ff8316831302ec5388a6f023609ac036834d071a02ec2f48a730b6e01d420a8529089e121c0ca8a6d08f61c243868efd0e7a17542b2813d8ae63e1208dc26b0176290c537807509ba11fc53687b314e502ee08d807501761d64036834d027a2b5c13585750e123b0c36d8a9308a2456420f9136827b01b408d834d04d60f746418708823702ec08d828300ea19ec036834d024a187442f8fa3175609ac58e809701522db462888b6823701d405d875900da0d340928f07090a06546168ad5185e0dcc13540cd9e3e0f7205dc075245a01b41a68075017609ac08d8bd315ae04f433d80cc827b2f4c04b8c330257213c316411b80da0d34135827d00ea046c095867b101a2f42095c38d0efe2f5208dc06d069a09ac13e807502361ebc56c867b101a2b5208dc0bb04fa01b41a682c704d503367b98c2c817702ec309806d069a01d413e8c35019a2fe413580970cf630c456d838907ba42d4389812501c6195c72f805901a10336135867b0c2630c43a38770817701d405d80cd244630da066c0750176033442288471611033603a806d069a09ac4398ad7186a09143bd8619184210ac8f340bb80ea01b405d826b069a09f40668bd117a60e243bf40cd812e18b476187090f5e0f7461640bb90f221dc8e78c3680eb01d4066862100ea02ec0c98694819b01d4310806d069a0334537826b071a01d405d819303120e8c6d840bb817601d422c861f019a29bc08d8a4308921184262861314e6) (ReplayFast.packedGroup 6 0x220c440809507be2b7c092827b1e32038c01a816f076e199c12b825b02fe03740288e3d03922f6c48e8e8d164a087422d81690e7606a462743df9102220c0aa42ab850a048406c80a707be129c1558900894f0f7c06c8285014e06142ae857302d23c9c092855a87bf0a1420a812107be0e6c142812101b2029c04a85b7082a48b4092915504f63c6401a8651094e121a328cf1901c648b42298ab515ba057c90784ca894f1fa42db825704b608740288e8d059e11b456786d715b90f7e3c6878b02aa233a1cdc28502420364053839b02b20f7c30a85cd02ea19c43b181f5128e24ac2db877883eb17340ac81750cda1a842538bb5182a2c940d481f50a5a30e2253c1590b6e17248b68c1287bf029c06c8121050a0e6c2538901128e0aae1ef82ab12210f7e0ac83df00da1e1c09285b708a61e343c5841501fa096c4a284cb0ec219bc0b981c701c60074758920b02a1129e14284a70bbf0a5c1ad455d81b2029c0ac806d024216dc2e483df1765129e053828501b204841cd845b094e15745da85df17b60a242f1c28b101d177e0928881110605a43c380fd04b607240e38e63052220522aec169050a029c06c8121073606142b991af1e4e05042adc41504b60f0c2d844a788121a3446682588737063c55388cf15be025422985df00da0e6c562871d15b90e6e0c788cf15be025414b8787082a049479e85731f0e1d84337816f01c60cbe75891c4850b048406c80a71142025419789c901520e6c0bd8159032e334c30e828513c10e6e053832f01520484450809512ea20ac148829719c50cbe09089a311420364053832f02f6065c1cd89e10c3a471c332806d02e226c21cdc1590b6e17244ef432f824225d44158121014e228404a89a301b20e6c4f0832f0bbe01b21cdc61d0ab50cbe22d812112ea101c05388a1012a278419789b1025a095c92a879a865f04844ba816908b60ec423880a71ebe27844ef86af0a56210c182c2971c49050e671832f1a91048606c80a70242129c33d861f060a08540a1899d013602a46714143860a085430f867b08b20564724889513360254671814300da11344d281750726199c70f8bf10dc60e6c2b8899e860b187c33d83048ab70a4430041438806050a253c1210ca205642ae89a70b6e178c310840d248a1f9c4d284a70ab51576330862101524974671856900da042c07c855c8cc3188420692450fce129c330855b114a193c4ea455b82b216dc29584cb0b921d7c44e873d0a8e156c2d9466191462794303c4e30309178e8b6899c8243048433d861f081a3b6c91b82910d65157692e80a9197504863288120883f065487b4121824201b4310855d0a7a107c6db85db8bb6279429789ca8abb491487b81930aba25a44bc897701f216dc26045db8a5614b44e6455d8c0e2292090c4550c42178c241812103260db41cd897912ee25c42db855c883f064c4bc8845111d048692e90570eaa064c1b6897912de114c297812110ed0616919842281b3029c06c818513c6107c30e85db0cb61982349c2830a9919865db806d01f2252404a8d1d065e334a32dc61d2461176e30e8bb7014e0a444a4809519c6001c35e806d20f240ea20fcc3d014e2524211866d0d4202545db8c3b0a5607d40d48b26830b06140ca862121ee107c0ca90f70c4219ec29e894f16ae24c405485ab8a5e33c2293c52f0b55107e04a8fe8865f001c83c4185935218840c289e9060b18040c4c2911db506160c489a902b2114c0c2806d10c615f40bb866b0ce231ac3b1865b2216270c92289ce8313025445341858c4210344d48455030a15cc87c8f1b0d1a08aa0c2c8a70312279a090c52f065d036605380d9176e26a4556867b032a1d6409082890c420c1487b818516ae338a06cc0a701b22b8491689e282ab063c7a640d981b201b407c84dd02a909761258dda82ab10344bd8155246e27a20aac45312f6064c91c90f706da273c04d852f0a4e1b7c83940d98c42178c880819312f5029e05381550cc2036459981591016045c78185731f0e1d5c3b08bf10cde23a48268821165e1f9c59640d981da1ba406c8b4302e21cd434940d98262036407f8283083d0366374813102b2114c2db87a709da01b433884070ec63e1c2ed85730b622dd42948b5b02d2116c8d78f271e1e3c6c28080d904b91ba6098815910161e9c276806d0ce2115420187631f0e15cc87c8f1b0d1a18841154661822e05640bd8b791672202c07687a709da01b4333866b08aa2fc479c862111f23f0c4bf8b6b226a2d52169c71f04be0b4a094cf1b02523c3a2b4c2910bc504a6094825682ab029c2b48b79166626443308b43051605540b8869381fe471c036466190362ccc0d986930cc203fa349c12504b607240e3825704361714141861d102a383c24791111bb601ac0eb8ca48cc323cc092825b0392071c12b821d102e206c0ac83df00da2dd480f828f16b62d9432fc46d0b7517f63c38eb1221d16ee3c387da85570a2c155417182b205c2155c73502fe0aac3ab822d1f0d15a62b485ba82e305fc0b845bb814e16ec2fe8651832a18842f1835a8bfb03fc310840d02b2224c2d785731f0e1d84337882113161f9c4c6828f132516ee310899722020d6a291c4df078112460808e8c84e309c412b442d82fe45e21efc57d2466227a147c28f0a8e41342b883df0dd2)) (q (ReplayFast.packedGroup 6 0x171e26490d28a671f24363872f096601d4239802b0a6201dc7138eeb1a05081e10381f121aa37bc71081f91a0601dc25b42078f921b1c39784b30056481c03c80771c4e081c6f744b78186171a244c489039e0eda244c5091d3a06b2015c02b1ce60ab21efc48b194a0a9c16f8e1f0606194c62884b70a7a16547144361891601d423983611c421f1c33f86851cee19142448d031dd607e471390bd1bdd0d86245807508e612f483e8def06c20274321851b07be429a1b0c0c1074a340c1b085328ca7031c19090a88ca307f4681460d85c20ab2300c4db1f1115a62b483891241171e17085c68b9b080468145c7864212bc854448b80f201dc245458b88e60ea470f80c7064615a6496838f123100e619183211c4a00e470d455d81322972245c48b1a05118619183251c3e0bdc70d407580ea11821dbc1fd1bc5092e1ef8dda80eb01d41db80a90ba611642e285f319c6202c2fa84c520fa37bc0f68ddb0496434c7078d49194a04cc819925c8ab70764707453383fa389c3dd8de288171a6c28d840a883b0c8c20e4207840e340a260c8bb14a2017c4b0448980ee030404e441d818e22ca205c30d07bf075c707407580ea11840c98daa870b102c2444327870a24aa06dc24302a101d61ef807501b610742068fc9098214cc7be91c71e0601b42b98e0f0b660c9c27380f3026628bc4578ca5099e0bf4516453392b225941348f7d0516255c7018225064d13064a88f7d13de471c03680f3064d129e53082a914a9107606d8a45083a27ea240c0a7036511960ff8de288c3288c52d88b90152026467143df87be036c03a867b148a10763678a7887bf01d433d89fa81b7184c03ac3df00ea27ec4fe89f501b627fa1efc07518c60edc53b8a5b148a29d4227816108ca0ef453240db8a52389420680da87b7113c8db407580ea0ede1cd853d1c490e6e1998a2514ba14bc53d433384ba202c2968a5e84bb14ac82440758666147c03a8a7714b629144fd825d14f101d661d8c1317b22b7461c844f02fe01d2199c3331c490dce0ff893e866729dc8a48a5a865b14ac2978c1a863b32c466483bb19a10b2e04a812a850b1264251853884cf03ec68b425d903a05fc3ab417781de0eac0af8453103a1d5c3b086d50cde1be40bb831d077d05e62298ebc814f11247128885242d00261968179022603c40048131014e099c08587831d5a338c04a809b04ba240447e8755066e3f92133c2cb04ce240404a8ce301523ac4142432d82f2044c078832d0011097671285f103e60972196c1310c0107d607d8da482f3187408941639b4a18346ae411381e20024053817902260b2c09881f51202025467180a9050a058c7584285920204c45c9827380be3294138c0331fa602920fac755020e376c13387831d5a338c0f981ed03ea38946f790f90a263f32133c1071bb61d5435881f519c6238405441f5812a026c0f9858b11f9044e0538009026203c40bc80ed1a92044c3c1810b1d5a338c04a861502d244c41cd8dda82271e0c0858755020e0db46ed8ead19c607cc0f684811c4a37bc118853d0666144c0898e2882f30024053862102f22edc5da85b703ea2eac077826683eb029c3108179176a2edc2db81f501c6099e48084c1176507d605380090c4205e45da8bb70b6e2ecc26587610caa114c48080950e3a2e6c7588b9300be1a520bcc00901da03c409881f5021605e20fac00901da029c0788621026205e43c18ead052e331c04a8615128a251c0b4852b2262369473e90ae82f30a5c68940f1814e03c410a80f1001204c4053828903ea01b408583fb089a03bc1498c4b189a099c5db8bb506e615cc2d68f3110963144138827304de349c69781ed03de32ec0bc8d4e84cf01b4077844d07f60a241338f030ae61efc5558373155907d614980a701e20a145db8bb503ea2a9c20385af0ae6061448041f5976a20d441b83b1051211c409681670bf207d42038f670e8d07d64808b9b0a5e10741ba83da81e3002409880ed01e218741488b4d238e03c600480f1052603b4098810b0b8d03c6149800901e20a24196825f080e16bc2b983b7164a2a0c593815903e90ede1488f0481e30a240988569021618842068f030b661dbc0788c510f290aae8b786ae850b0a4482b41f5a46613b20bcce990a7905c610a8288828738f41a78041029904867da8663069d036623b91108013048406c80a7050a07d415581590c3a002448080950d7a01b422681750cce05fc1db8b88801307d430e82ab050a048406c80a70cb601b407c80090a9a0a440b881790285002632d806d01f2187420a828318d231940a18d49012a1854004878d08be112423085331d8e04947b343b7920202541ef80a9042a04940ac85c5076e129c01d8033176601b472f844d172605d41c9866d1606194c3fa43df842a0f7a253c5c5042a1e1c1db83df99c60a5c66343b7814a020c040827e873706a447142ab83ea0a1409080a70c3a48b48e38aa7119e01b404a80f902860876148869283eb0a1409080d9014e0e6c10e861505560edc0fa8946876f056430a85b703ea24ac9288f190ec2038c3379072855704841cd8285076e0aac56f43b7824208742e680a70c2a0e6c14280d90b6e48b478c88cf158a038c92887610cde41cc3fe8adc855704947a7421d87360a1409080d9014e10541558bb5128e) (ReplayFast.packedGroup 6 0x1ec671833f0682387c70d8355006212ec15686bf0c8e070c65283e91de204944a141c380920314059404f9bb600e4015831b0386388425882f71bde013c6f181cf040e338c12e87a12149081e18d833f0682081c70f404f80720bc46528e270a1200ac18d804f067e07f401984f501490bc6015831b0f8e1a1432286c704ba123417842f79bb6070c71084b10072389c01581f91a0607dc6f181cf21721a2c34081ad214a0bc670d834119c5070e6ed82f11bde06cc0e1893e809f338c245804e838700e425e8e2700560c6c0fe83c31a060b7c752869b0d3e39c4322825d19c60d0470d803109760ab20a3c93f0365013e74f825c8073389c712804f0072051c6f781f103de338c6ed90d921a63884255807505ee1a5203ace251c4e388417b8de30386013403a42f79f463bc20a3ce25028e435486981f71c4212ac6f181f91a0601342a481c38aa6070a0a3ce251bb607cc8c88ce2814f013425a8505063642dc34580a71c360c5c19c85551c3d029e36084d703320a7401882b1092606bc1dc85790ace088477c8e288073013c7138e2500560c6c65280a7028e37bc0f88ce321b2388425686830b1600e20a3cca51c4a1414015831b03ee378c17b8e21095a154c0ea8039062e338c01081f91a06030403b814685ef07dc6f1802b06364364671802103f2340c0608077013e190c315855b2171029e652804f1c4e3894282802b0636376c25a81f303de338c6f782f71bc607340538e210aa600e418bc33903f21a4c70f40a79c4e135c0e68e25009e07bc6f781f319c6008c25a8505005607e468181af21721a2c0538e1b0672387c2aa86ee814f1b041108e2503e6338c25a81990a0a0c6c14e831f0562124c70f83b90af2159c19e8e29014e3be217bce25009e376c0f781f71bdd00e665280391c35013e7138e2500560c6c0278e210a621cac73b82f71bc615240d942f783ee37bc752865084bb00a474940758b02340a027ce25009e130c03a90d3194901d686c8ce300560c6c01082f703ee378c2ad81b2809f3894713802b0636376c12e8ca5009e338c014807505ef3aa46f740a3997a028a03acddb0056389c712825d194a013c6718029063607dc0fc8d0300ee028c321851b127e1e22027cddb096a141418d82f11bde01d46f184d7009e340c49f8e88809f12d402790ab0cc60b7c17c8e1f1c36481c01886c3055901d60fe80751a06387c7528e6b240d0bc60d981f7127d09766ed84b51c4e0bc46f7825d03fa340c2058ea485e312d40fb825d9bc60734207420787a6386a0a3d0b9228a027a04ec2fd0c0101d60288662808b008403b91ed2272027a01cd205091a1c8c32d402b840e01142e382070152338c2458ddb013a387c01c802b1c4201d40f68def03f2340c06184b71c36131c8048e271c9a0d5445a4075813a387c03a8a1d071622b2015c09d1c3e00e416f8ddb040e01140548ce3091612f4161907d1c3637bc0f6802a819b211c328402b89760c840154039808a02a46718075007229341c78a5c813b376c10380450152338c03a847306da0ea41d282f10a7a027445d88b3115a07b46f781f920fa13141b4826b0e9e1c3439e91070a822bb204ec2071bb614f4022807508e60ea417b8e1b0152338c04e81ed013237bc83e84c506d238a41a68dab0776352401a81470b090276022807508e6081c1d482f71c360bc43368e21074a0db40548ce30916147c5128a1d013a15042b080cd0e81027629e8e27013a0dac18b8429086e02ac29d409d83f212246f74045840e329404e908f19c6011470f825d07be1a0c70d4045840e0274264853d0a76143c19180450eca1a32191c207013a132403a84730a7a1f0c806802f8ba63e2462881b70d060b7c11085950082386c714802f1a910276652820700ea376c1918e1f0152338c245856905be027470d84bb0ca50c8e6528ddb0046081c0548ce30d420b7c04e8e1b09760d840f6863f1bde131425e81f91c52222c68191ed0c6e1a043018e0e84bb39e470d832105c62932103ce250152338c12e8e1f06460c941db803700ea22cc1c880c3040e340c70d9127008a156434643b781523894671825d1c3e0c8c6ed81f314390c9671280a919c6097470f841d194909760548ce31c4a01d423983b70cda388425684611bb600dc8518e1b064a282435782df0f9214cc36381f10e4e434c6f784cd03ee17c46f18a5f09aa097427846af80e2014434acde30a93074c707446180ea11cc1db866d1c4202a46718e2503e61a5416f846105ee14cc70d43b78152338c6528e250d420edc68180c111660c9470d82f51c4215242c5c1dd1c1d152606088aa876f32942c58e210a9207541db45498d420b7c712858b1c4212b403a84731dd6389c32d87210e02134c2a98505074a0d442a446a180ea1a5623983a88b1732940548ce31c4a01d40fe858b1bc60bd470d83251412156e0e88e0e89eb12c470f8d031c4e155c1aa8e430e661c942ad84d324da13d2349c6ef1a05019631c80648cdb0bf41d446638066432a2b4c5690cc30e2c375436f86de24b232dc553217519560ff8e26813b376c6718ca50042131c16f863f013a031c70f836105ea12c4710463f9bb607b483e8dee813b338c2458ddb00420274321863f0c7239dc32a8d0303fa1f146f14655a0fa37bc6ed8ce323da3a940e684651c4d))) (q (q (ReplayFast.packedGroup 6 0x42fc348863b0c96008c05982e300f6122c70d8def0e96338a0efc55b03b700b40338ce30182122c02590bf0d2218ec32591ed01660b7c1a883a6839f00b425e8f09039e393c80441cf89b614342a886130bfd019e19f80a8804700b433e806719c6008c8478dda815702ac29e41cd86de25120e0d0a1091906e6003816c800b001416240ab958606e42148437015506fe2c385c0837314ec2888ac2802b005471f80a8835b13147ff404fa15e331a016c02d03ee013a053c1f319c500b601680a71bde389402786550a0e154c2aa8e211c3e137c0fe90d91f12340c67182df05ea01ec0f88e1b03c61a5c3e440a79c4a37bc01681ad0366383c3418e1b037238840ee80a68373436438a8ce2835b38940d68dee805b37bc6ed804f0caa38940f7804f0366383c0f781d703fa329414c8d0300a241547528d490d3608bc01641ad83e2338c0cfd0d918c216b2012c025004233720ccc4c3036e01047c140e981d232220a5c4c31285000e001800d0149051e04181de821b191c31a40e9998e030467e40d5806e1d2201cc5a91f2200e2027c0d5009e338c712802b01d206cc34180950136239446e852b00ea3ba447340e981aa013c6718e251bb607cc0d940d59bc624fc2ad80a7994a434c86a84cd0b5901d62158ff4809f013c71281fb1c4e378c0418e650152077c01f803303f20c6c0748ddb1c36329468182e5039a029c710404f8152035418d8de31c4a43643418e211c3612b4172804f194a152403a40e98be2117c630893f0902376a06ace251bde376c0f78146818f0e4c373409f813e18946ef409f813e07344998dca813f325c0e58c9e813b02746ea8c9703ba372a04ec09d03ae0764651409d9c12076c64f40538c721cca026c3b10f6d011670e8dd303e6337a01cc07100e61054029402f80be2c42015c039009a143402285c70992329429c802f1c4200ac0ea8464805700e402680450992143429c802f1c42171c652802b0636423c671848b004207fc6f1804b013a0cdc70f80c705ce027c89c8066813b00ac18d8039009a01142e38ca50992143429c802f1c4207fc0518de2805f136c017404580720dcc6ed804d007200ac18d8045194a035404e8def01d2338c01481ed04ba190c28d8e31035a12c470d8e2105f23c22074c1ff1bc6376c19a82011a0603a471084d504ee47240e040e98a1a12f426d85ff07d2184c1b2855081ab013401c802b06360cdc19f8e1b19c607ec6f781ed04ba1e840d640459bb600e4026802b063601146f180d51c3e02746f780e919c607b412e86430c5606fa074c04b00460c6c1a08e1b09760b8c15686c90c7a019c06285cc81ab376c026802b06360cdc19f8e1b19c612ec04e8def03da09743d090a6809b00e40268e2101aa00ac01c8e25009a38840278ce303fe378c26a81ff1bc6080468181fb1bde141c0f88e88809f013c06ac1ff0d29013e0278ddb03f637bc283831b01aa32940ff8de309aa1a0c70d8c611c5207fc6f181fb1bde1604681807b03821a2c34c86c103ca1a8c13287970372352206ac1ff1bc603540cf8e1e81ab0c6c19c80a385ca386a027c1ff1bc6073c0ff8de309aa07ec6f781ef0a0e3a242e6404d9c4a00e401584db008a378c0268ce301aa3e24027803903f637bc0f8807900560c6c01080a281ab00ac01c80451bc601346718e250636376c0f9809d1d8a37ba04ec1fb0071013e652809d05f20d22026ce2521b20dcc86c8ddb03f637bc0f784db0402340c1f6867f061a06b46528e1b05f210ba022c1ff007300ac18d8e27007201142e38ca5009a38840278de303aa034c671848b00420b9485f8e1b0d160cdc3208e1f018e027a069c4d3194a0c6c19f83411c3e386c9028557095e1cb4246404f809a388401c80450b8e3294015831b211e1a0c6718e1b240a122c25790a901821942026c039008a171c65284c91c4e00ac18d90d919c606dc341848b0042010470d8d49009a37bc284804f1bc6012c066c0650d16156c85f4065833a0a7434c86c10c4e079435180d504ca38a47288dfc809f011401c84c9036e01046a485c7194a43646718021091600ac18d81fd0786340c16f80490296383c04f813300ca190a026c045007213240db800518a200ac840833108be3d62022c0391c4e00ac6ed804f040e38840668de3008a340c0fc8def03da338c19f834104ee387c70d86c70aae0b8439386fe808b376c1038e21019a378c0e784b1033200e4713802b0636013485c868b0c821b0413b8ce3091600a4022809f035e030c1108e1f1b560cdc70d829d0562189c1dc80d301d2352401a810c84ef12c418d833f0682387c70d80310c19033671382071c42376c258804f007200ac18d81f71bde07b4671833f0682387c70d803105c20ab435f870101990116710802b0636329444580c1008a0b9c90283371c3d081e0278ddb0072389c015831b097a081c6f182771bde07b4671833f0682387c70d82f1194a0fa47d6893f0b02340c1aa8a0a85e312ec01881cd00960b8c8e590b684ef00ac01c8ddb009e081c6f18e270636144c0fc8f251a0609dc671848b0052052c04f86430c5624fc85c414b98ca31a406080c3194a387c6d582fd1d9e01cc0a581451ecd09de015803918ca31a435c85c51d3209dc12a4207897a389c18d8c6518d207f426f83c31a060b7c0fb8def03da) (ReplayFast.packedGroup 6 0x54a03dc06500460624435840d0c4211cc0ca807b019a056441086710ec616bc2b9820101a603c2100c9c1005626fa066c451157e1c74560407b80ca008c435840d0afe18842398abb1372033403d41c583ca02a46754177907e0752098c62120ae15fc0f2823881670624435840d0afe188402f80ef01662b242b18ab1050240d4550816f1cb22d3a066cf810af5019631082911db615fc1004023881a15fc310847300ca008c066829122c63b6c00481ef0389033601180650c42103444691010cf6065412e9162804703340118177088603340bb862102620e1401185b700ca098412284dd13a50986310905700da0e148b1845305be21ac2068ad112ee07bc554857d02a642442ee830682ef1884098916300460334032886b081a15fc2398009050207bc4d6898b12de49740954131819a008c229806510d618840ca81310e3a25dc0ac82451042274c333854f1fc208245f880ad2032096a098c195004616dc066806510d615fc239896f1396056400485c9040e0002011c0cd00ca21ac2bf862105223b6c1c280230262091426e89d4826321ac3108291019a3b6c0329163081a11cc4bc81ef01e1008e82b861122c60db41c28edb05be306456489cd00460564915854701c6280c3fb40cd80ca103431080cd0ba616dc098817722c6415c1c2836d04c200ac3ab882504ba2572130c62120ae458c206896104bb0d6c0f7d0d7245505de09880cd0b6e0194435857f0c4206544a88961071a00ac2948757104a05fc4ae8959073a2d7c7154131819a0194435857f0c42256c4fa8a5d032a458c1c2836d14ae02c42a3900b0e72311c50e40cd80ca21ac2bf8621019a0a448b192351db60e141b6843f13fe29ec534830b0162151c76f86e50db644dc07f40cd92b619ec52f40658c42119c239813100ca0a448b19057070a0db4036825d019a16dc0f7802b0eae00240bb8825050224320f7c0cd04ba1884148905700da0fec032886b11a207bc0ac8f7f1205033612e82911db60334032425d80ca1884148905700da03bc098840d012e0982066c47301e221ac1408207019a01b20f7c86b11a2019414082071226030642b806c80f709dc03640658262188414891631db60e141b6807b116a22f403288ba80f70a4491a843f0c42415c036916306da0e1476d813110d609742db807b005619e43ab8bf1104a27dc5189003018101ee435862102620a4476d8385246a10fc12e85b70afe01ec5af81ee84bb27fc53d8a69061602c412e407b93fa299c03d8a4684bb1b8407f413188e60974078857f10d6188412e813120ae01b416f840d050209940a9413184ba11cc0988277840e03c2098c25d08e603c4036825d02621884435840d0afe0a04000826584ca232442b890a84cb03bc04a826182de19ac6358f810bf50976310857f116629741488edb070a295c2bf8a5f10d627d41c080b1051e402c20d8757066646da125c5b902be1b52103c59b040e166c206857f0c42115478884bf0b59081e310875521f20bd42d642018a7a07be1cd8db683cb0b0475c85ac83bf02642d541db8b6e16f452441d58136149a0e7c2a901de219c1df41c58a7a02a444985db24ba33c209cc13914d5070e09280d904b5070628a837a833716bc75a85730f7e01b20a5c45310ae0a2c036924905ad049e2d9852304a90436036859b06ad034e1408eb500da1cc43df815f155d02ce0ac8117016503364698857122903061408a40816f14ac2978ac681670fec7b680ef0d8902ae1c08ec881473b2c09290ce80f7058409c40658b6e151c5a8802a80a70ec4155404b824e02da020c041115d012660d8ac702fe2f1a020cb4f04d500b62a38381188d00ae29483da804b0e048ff4023980e0e7c5f94021809607f4652802d1a0602ac681802d009607dc6f7807b194a01240d18c6318ce00ac05980211c4e0a8c28480231c3e0d540e281c302be192432686bb108e388426f84bd078639348338937127624d48498f730b7a111c31888cb0daa47bc3838f471139008e65280230b163882011c04b194a31a4632802d097a0f0c17d82ef0496137c0cc8299032e04b40a54021994a012c68180b31c4e009471080490042387c173884700a6008a010cca50096340c0598e27004a3884016806719c600840514025809200b425e83c305be07dc6f7807b004a387c1aa8023021a070a012c07b05be00b425e804900ce0bd46718e1b004a47b431a86371cee00ac2848ea503da026c6ed8065036e01046a440b383fe012a055c0c50182387c0338ce2814732946818049005a02ac18d83371c3648140e0404b9bc6329401680cd1c4207540598e270096340c0fc8def0146338c06980a881470754015848b0f761adc6ed809b0d06028a025c1d5009642e40ed86911c3e18ec06282e7004502ce1008ca503aa012c68180b31c3e03141739261004502ce016806719c6122c65280c103aa012c016819b0d121a4416f92050c960cdc0598351074103366528de3009600b425e81cf03f237bc1008e270a12077c70f81e519c6122c01087bb1bb606dc34180411c36352419080cc83cb00b4847902f0152376c01f831b05e2386a0efc02d03f237bc25e806719c61eec6ed8c51036e08840208d491c1e074409990bf0d1e09820e7c02d097a378c6528d03039e389c0ef8e1f0ab60d54062804b005a)) (q (ReplayFast.packedGroup 6 0xd5c3ab802b16b504e6024813882cb008c09c899110ae2a5209cc5b7004621c40af87610b9245b433788a112563e3c1718356811b0e2489740498146012202ac27513fd0126024805514f6111c4f2828117be03fc7a387091d86289c4a54055809203fc1408207105e015407f8281011a292455c89b5088e3bec0ac87091d8645741728bc8811b03fc046896313fe485409c408d888e057c7b9897905c63d1c3848ec3107205cc1ab8ac880ab29fc4f48be3088e0b8c1ff903102be20e40b9835718390126051808d055a16dc1408049148e26cc5a28f4707fe1c2412e8ec30dea15cc5e3891305022d1404a835702dd012604682ad0092111413a85b71d6a01b41fb825d0ae616bc2d6841109ce01544fe8977026303bc158405580da38ec3858f390d9a1c2476185b707ee09742228055000204c40f78a510982121445d413192c2289c4514049888a0ab413a8281011a16dc103829500aa0aac4fe897702be0ffc7a382e322da0ac4383835700910156222812d1db22a040c5816504b6055c1018055058201b471d87091d863bf48db80fb144a3db44c9408d811a028e05182951e7a08f475f408d811a0ab42db84450502061c098895914320ffc14e41318b6e111409882771e8e1c2477e802b10e22cf41728a8a84ef11144c38265099601b43b0859b1e3e1dea098c12d1db22a040c5816504b6055c02a82c100da099471d87ff130d0236046907f014601b414a83f704ed028e20a80a2811b0ab42db844504ea023415a8951026227b215ac2e700da0fdc13091190ae60ad2173c15f0b360ad472b807b22da1d844b7866f22e246ba15ac96707fe1e4c1588357151d023615685b7025a096c0c38a810316059404680ad00aa0b0403682611c761c1c05e88ad004a287a0c3c2951d6a0004132806c811b04b412d90fb088a008c540818b030e059402a8439058201b41fb82611c761e4c158870901de3b0c77e87a3131618b48db8583017a023428f82b4858343ec3cc876c855b0ab41038a7d05022f8416089e720fe48b461a8ae5024a0ba2160c207055a29f41408be105822df213bc2771e790ab610382ad05020b9a156c207055a41fc036826120fe01b4916812514522a6c174c1031fba3b742b982951e790ab610382ad1cae1d8478f866f05de454c17483ff01c6259403e897a85df0ab409690cf05d3395c3b08f1f088a09848a9847b00da0ffc1c49243139d0ab651482ad132d0b9e5258be11692025c48b42e582b23bec3848ec31eda01f407192430a950b8e2b9859b21ca01b2162c3570fb90b060af85b907fe45b488c82b118360ae62b98356856347c48a942ad82be11141ff807b1e8e1e4c88c870916c215cc761835702e50aae5128f73152d0aa67a38e5310e10a7629591b3236d0a3655b88c5012e2ae213bc57322310996220852b234638ea103c4f30c2e081c2cc8b1684c33bb472b425d888a3b32125c52b01360e2420c42498e9e37b462342458b363b9211cc1ef0a95081e1fa83bd00b507be0af87ee81a7034c72b41e5880e0ba440441d5853e0eb412541cf8756112c369419b8dea1faa081c0e3020601f4088806c812f114c04b4189888a1aac72b4177820a054e20282b88273008c53b9025092e38ec52f8a53106601b2098ce57088a034e7298efa819b03ec6db40b396861ebc5ba40978aea1c247618efd109901ee8eb8f4680cb13cc8364023817601ec310829120ae01b48b1836d00ca008c0c4886b016603340e78097129e23e40bb88a6812f1884032829120ae01b403d80b305520b7c04b8130819b23545738a9b051a075441f897a816701ec2bf80650c420a4482b806d004624c405984dd139d01ee032847301e20a440a982810c42415c03683ab0afe0194308916306da008c0c4886b16ae01ec06688d5129e249448b81590a5e0e142dc86d912750336148815300f601942bf8023031214f4209832d0a5a30fa03dc6210522458c1b68065004621ac2bf8acb12622fbc1c2864f1811019601188bf0c420a4482b806d0046062453f8065147615f42bf8a6100f629541fc86f70dba129c8b1836d065628a203dc86b0046280431088bf05220e1453580b10afe2984185818914fe29f422786e114510196310829120ae01b401181890afe01940f284a714fe2984514852f117e02a404c853d19d10196435802314020a045258161031229fc2dc86210522458c2bf8a61089e10340f78385117e04e44b2402388e6019407880cd00f6019401181890afe188410381e500da034c40c819a839f05641bb419b82a6026c29e80a90b56248a069c20700da18842bf802303ca0a04066807b00ca21ac20681950152000404d80d302b2066c15481cf19ca071614588968337066c44c40d3918e0d9c44740cd80ca11cc0788065019a01ec206857f0c42066c26e889a819b01ec435857f119101ee03d80cd00ca025c01186210522415c03682a90afe18840e240cd80ca03340ac807b0c420a4482b806d016615fc0c480d309ba08062db89cb0b92262a069c4dd13990336032818910d615fc3108ac9158e14f40548a8f206a14ac678407b80ca008c0c4840d0c4201ec82b806d01a603340ac88210ce216bc3b185730af6080478c824906b5033606980650046062443580cc81a701ec0328023031221ac2bf8beb15762fb40ac85b70b92) (ReplayFast.packedGroup 6 0x9c203812d04ae0c64583409383aa01e4013809302cd02d602e87bc8127075403c8f470e26195c3858f390e123b0c1ff802702f6111c06482b1171620b44148afd072a01743de80d10232024c05a8172819301e47a387091dfa0ffc01380e301de01b40648afd0c463e9c3658afe819304b47a387091dfa0ffc02e80c91656188c7d386cb1659075603c8f470e123bf401381d50eee06ac3d389130ae601b40968257080e3c6c48b802b08b6242a0eacf470e123bf41ff88fb12060ac47d3881d0ae60d5c47e41bd922a1ddc48241679e8e1c2477e83ff171e2ef431182b11f4e0ae45d0410d85622ef203cc07902ce04347578f050fe62be2086c10d053601e2086c07902ce11c40968af9015a17e4279825b021a06f40ea87b5053a101c02682cf059227341ee87070dc60d64136429d821a06f40ea89e500da043403c81bd03aa27a457c80ad104609b684e89d483ab053c036847100f217e40968799080e13cc0b3825b059e413c7f387091dfa07544f389cb1f0e1c0c14e832883ab01e47f387091d861c1c096847104b6101c2fc879909e6059c1678af9015a1f8c4e791ff213a27120dec10d00f204b412d84f30bf2059c23888a5114e1dcc2db82ff00da101c167889b1146413c0cec2cd0055043603c812d04b613cc2fc8af9015a059c01384710f4a2254086806d080e0b3c237899c821b043403c419b8ae60972086c02715f202b484e819a80f301e4013880480f301e415689b7025a225c0138407238e095c4da85b71366111c2ba84430e1226b477e845b24aa176203cc2ad238e0a7c0af810d101a0ab42038027025a1e64279825704b60674106815f101a101c0138447143615d403c870913d2273c77e845b24aa3b8a0cec9e51396116c38c8f1b0f2226fa03cc5bd037a11c402680570592057c40684070762111c2ba87070e121ab47618efd04da3c740ba807901c606744e68eb1057a0b7405e8728833b0674223846303aa46dc7c385250a4243242b985770d3616c438b84e70b4a151437e410d853e009c448824d112604340d4829710b2376a156c29f00da03e41fb802702160ab44db8115136a187468e82910d510ab614f82ab81f21f8214fc12d004e0a7c03683b11332057c44a8471080e471c12b825b134e20344ce845b0e3218bc78d429f804e201401389a9004e26940138895025a0fdc223847913321c247618a2704ae0834012429d854e1d6a08dc29d06fa046a14ec9d3071e26ea0c3c29d0712061a14ec9cb06fa271211ecf470e123b0c3bb84ed17bd066e4d289a91046267a07bce3721160582064c7130cae1c24761809501ee2ddc06440af8ae602ba0b0c38b210d04e607180ae804f1f0401340af841a0942013c9c7015e08f401381611e1a3d1c3848ec3053a2f7c5a28095033604e214ec3ff088e289c07f86231f1e0d5c5ae423d815e009c4e3894b02c20ffc8a987091d863c344898f8f014608f4071806d0d061972013c9c7004d02d622380b4837302040dc4199a1aa06620b8c04902e103c602480f08263167409842898c3a3dc2143c0491de90a0602483c484a3012412842538092094a127c049049d0936024828884770124863423988da1cda10bc0230de5080687d858283df088421a41e3809209320a9c41b0dbd0436110881e81ef114c8ac40279e1a009c0578161072a3d1c389865707fe04b42798257042e096c0e3921d01ee01ec50d809522262c2a07bc12d0e26195c38586cd08e206cc000805d0f3201341228407210e42cc16484e71002041417581531695009e0578027129e03dc786891681ef3d1c3848efd1d86111c051881d1f1e3b8c03686d11261009e0578f0d004d039e2e79052804f3d1c3848efd1d861c1c35684470092039c47580ff02be16f47c78ee3004e038c2b9911b04d9039e7a387091d86111c03d891502be20e411c8173249224ba057c0af11463c344d9815f101a272c0738fb31325039e1c8837f137e157c4e940af938e08ec2a18049053202bc1ca82011f66265c3cf81ee815f229444b889304c20432012c5750e0e118c22385bd02be0eac36a829f0e123b0c07b86ad101a09b40ba8173033a01e428580e703c61a6c34f86290cb202bc012423d80920ac488c80e305a108ee096825b052e4872100c9b5012e261a0f7c12d02be286c07f80010f461ebc2038583100208020c3c37113a505be02480e301de094c2cd806c82cb0e541c7890882c315cc2cd806900d904e60b78357178d01ee7a387091dfa01ec04b8871122d04c615f83ce80930a1c024410d9d6a01b2051c3f7026101260118049021a028c1408bda8147008c024810d0272028c4f04139804601240868a77040e30f44178adf0516215c036884f1d69043602482070046043409c828117b904e605180490046081c08689e314f22de461d82e302be16e4265916d0ec20b1460b410d80460434024882f0272028c4ef4139804629d4229828117b22b740b0828b16ea215c4be82d700da19d40718ec324864574609410d81460a0441785b70092008c09c89b1148a2d0c55a845310e205643b0916d0cde2f147b6810d02e504e64178049004604e4511852b02ca1d5c01591a10bae296c225857300da101c7958169106608ec12283c304a90596011817f13f504e6417804902ca01b42cd81390046264454a873502fe)))) (q (q (q (ReplayFast.packedGroup 6 0x20044188169048a0f0c12a825b043204bc3a88087093a1742043c31500c23c9c037823b004e059c23981970092116c1d88e33087a021c0744037806e040e03080efa4962012070d1190f9a0ac2055c407025101e61ff82b10572446201bc037122e00dc47c8061006e253c38c894d088e395c3b08f1f08ea249201bc03701563dcc475806100f20384047ceb1011e3c9a070cf7301de038448940ef9ee62452070cf73088e21c43b08f1f02ca11ea03ccf7302b2111c06780791d62038c0b98ec30ce21c243b18efb10e226d2067c9b3047a2e2a03ccf7302b2111c03c80cf08ea1c247618efd00fa21c407689b4819f26ac5e080bf90223d1a03ccb8d133201e45c040ab804e231401388c100c2009c22388d111a621c438c876122ca231a047c2431d7d00de03084270b363c9c92180e3006e3dcc18d844705ca26d44d985b704ed00de013808f004e111c9278ec30ce21c243b18f47006e25dc72b8966811f2ae455b8a8b12d62abc03cc5b70a560ffc23e400f801e1dd2030c01900da018407c823100f101ee1ca8ac680c3006403082830b8a187403d806d00f245d405f81bf1e7a049412d88f700d615cc1f181fd03fe3bfc07184fb0546112427583951c7e2e72035c415024a3e8c07081c304b6054409182fd03fe01ac1b1881480f30064030802710c101860368061011e0064036807b0c3a018403c85731e7a01b4030801901f2088430e820480f303e41fb80270e7e13ec1ca8ab680c303bc0ac811100da0fdc22384790e26195c3848ec301de033c03084150032184c30e807b004e111c23981251f461dbc12d815110d201e40fe83c300b202ac0b08a2722e503be06780190c2601ec0138473153a2aa450d8868819f006430e83c700c30064309861d00da009c239819700c2033c10980ef07b23dcc4cc40cf804e11cc4b480ef0425018630e802580920a6200cc06d088e00641fb807b08f21c240a78ec304da03fa00cc10d003200942ef8486804b0434779801980f6009c223802500322e345558f73177a08443e7860e8033043423f802500c201ec03683f7088e11e43848ec30846009c00c4061804a01b41fb844708f21c2477e810d02060ac40d38fa6804b018401280ff00f6056403683f7088e147423c4061804a0434036807b08fe080c09283f7088e11e43848ec30846056438986570e161b343838f150dc62fc42318b4516920e542b885b7167e073c18481b3019e01640308ea71676038c82c80eb1679033e06880cf147e02b482c90051f2a2cea101c06d07ee3f7415881a78ae6038c79e82971e310096223806d07ee01ec23c87091d86009c012829f15710096223806d07ee11e438484f9021a069c77e8027004a43c42b98fa70fbe473a012c10d024a111c03683f700f611e43848ec30406095c1068027152e2a6c0128a8a821b01b41fb807b043638ec14d810d0a86269c3848ec308462612086c21b00f601b41fb8e3b05360a744cc880502190a76024806d07ee01ec10d8e3b05361c24761870708e6009c0cb8447053a26d414fca2701fd0a76211898702fe3b9c4cb429b8e163ce43848ec30e0e2fc40ac80ef022e3f0c777923a8437086c013807b00da0fdc22384790e123b0c2a1896901de13f4544421b80da0fdc223807b08f21c247618203004e2a2c3b389668407009c2238a270519045622f85f680f70a6c08a820300f601b4013808f0c3a0a0c2e284730efa19940cb84150462049475f80e304b6086c0a88051102a01ac0e1429b80da0454047806d1c761c2477e807b0bd2080c4838905120621c4474411580da080c01388c301f201ec2f488d507ee0454469861d053a0812118c61d053908160138473042500de5718475158100d601b803504a5080e223806d07ee38ec38484f9034e01ec0f1cf49050e07241028673040607a415183ee834f069c0d081e28427042c0cb8d1c821b0fdc7b982ab08d20432081c027153a053c55c407b8206201403d410380f611fc30b8049004e11cc48740a38462342203dc06d00f6028c08182130536023c5c7429b80da0fdc14d861d11f603e414ed1b51e790a6e03688fb022a2452109c0a3004e2312081c0a300f601b408581031c761c24761808f230a2662081c0271c761c2427c896b153a03bc5a78ab90c3a1ea2051c07b00da028c7b982ab120d028e03d806d004e0aac461407b80da01ec20a80a3122e244c71d87091dfa418c48a887111d5028e03d830100f601b401380a3129e23544a68fdd1c76040c2b987070e1209443568ec31dfa084a051c06d004e3dcc2de88d311a20994460407b938e01b40518897122a244c03d88ea8147009c05188a511a6253c1458f428147009c051888f1d6e229a136c0f909f9077603082ec83ab111c21041bd87063ea2088c0e30221059e0d381a1049d0446223817302221f2a09bc447072223fc38840939b86363a034cc7519b607746774027a45a009c402806880f32e2c5138b3480d301e4049812d0c3a471c415825b00da0a4403485730be216b42d781ad023310441e140c997c630fc1ca8b7081273d4c03c8027012606f47a3870b1e7203240768777026e2c2a064cbb9088e2e34096815f1e8e1c247618257160a017405a80f7015a05cc5cf8e411cde0d5a049c0791e8e1c2c79c81d5012603b43bb81ab0f4e04dc381857300da) (ReplayFast.packedGroup 6 0x71c1f187991d7e13cc203816500f203242dd846d02c2299c45d8a7d23520dfc1664161a2ae1d8478f81031fcd03268ca80c8827711140b38e5302c101e606984f3011a04943cc83e304b6071c08e85730b1205942cb84a91f6a04ec3b08f1f00f222ec1ee8a5c80f302a42e9853d01a614ac03c81e91086335a03cc53d049a0c1403c416182c222ba0b2c8ad144a28a41ca87b31fce2864383870917e21b8c77e85710276197c50f411d811a04941f18407088a16c4273816902ca27d44f689fd140214bc1c4811d225d0596046812507c6096c20385b102d206642738f3d038e13cc06985d302ca021c121852b0a5e29720b4c1690d69090e29e82931bad021e51b88af0a560e54043883c82cb04943cc8407076222b45128a2903660e543d981651fce0ed4383870d17e21b8c39e85710aca287c294846d0b762872046c08d0ae6090c4aa8961111a05de8ab8e5302ed090e2b984451df61c2477e8243088a3bec3848efd0ae646a45144243a2ae08f68d48a7c82cf28dc51d8a170a563f0209dc4450276442c8d48a60827728945148a1d0b6e381a046c0d30156116c20385af0b6211142398197011a036e0bb8efb11190236386873d09ce314404682931e81023651b8a17011a28ba069c0d3011f101c646812d0b36059c2c18105011d034e2e98543006e41fc92580db088a070c4f6895101a627c206dc5d30a8600dc2cd907f2496101c22284730436053c04780db027508c613a8a28837b15cc2be81bc843725644a8827512c908664b28b4f147504be0368441006e2924097827514fd06c652589650f3a28ea063c0c70ad2247c1938944823318742d688490b5e06c408c4209a38e09ac309861d032e0f1c1048061088222a44588275117d080e10189488413002445c420590b61532101c8d5004e22fa063c661018e2fec1c38c1281b7038c02e80da83cb378464e81d71b7d077623986190225073e12980dd049d070e53e89fd04ea291a020c041111906f6759806c834f116c05540c1885a03020cec1cb1931060e14b8ca082ef3f9c8a9839507fe25820b2ca4713e20e547f387070e162fc437186cd0ae229042368f9707e628f416483fd23b505861ca8fe6829f22c445488bd1172430445f413b941e284c5038a15218227aa09acd751ad2072c6cd412f95be01844ff412987fe01743198e3880f70e2c03d41238c260022088c0610011043616a82d9074500be01788e682070df41ca88b4811f094c047825081b70ffc08b8f3b1df5023e11f902a806f01840778036810f37b47f34037804e021c0478ab902b200dc5e48061080e111c5ef838908f61c243898ec30cae036c4da8125122a2bd4071901302c1036e0478087004e2ae406d8b8d022e04ec58540db810e00dc0478bc900c241fc1228bdf136a139c7a3870d0e7a245429b80fe819f3c7c0de40c9848639bc0078150811f032401b8087011e018420380cf1796075448b40cf80c2101c01b80cf01b615a47f387091dfa00ac0ea891281b704940ac806107623e5c06d837103060c2c7f38913082e1c1a06dc1d51219033e5e3890b012e2cf2064c0c9006e021c0478159019e26dc05f8b8e819f00dc043808f02b2032406d80cf01d70e240ce40db970602fc4d640c9806e021c030907f048a139c0648bcb17c226dc1c4852922063d1a064c061048a139c0438037011e056422385b7019245b406d8b45167614a488240db806e021c04780610b6e056483f80c922da166c12284ff02ee261c0db83ff02de03ac47540c980c241fc5e389ad1e8e1c2477e88711679023e0308407004e2ac40ea88c4810f00dc043808f1ee630740af880d129d023e043815f006e009c564880d11a5021e01b8087011e057c4068f731836025c5b0408f810e00dc7b98931100e2532043c037010e057c4068027158e025c5474087806e009c4688027100e232203cc125080e40b43fc83b107c63afc1218faf0b621264161850105e6109412c4037810e201401b404d82b2111c2db91a902f209743ab876107ae2fc478f91ad02f900de0648079006e0184223808f17be2f8c1ca847b0e0e1c2c5f886e30d9a3ce42b88bcf08da01347588f272326393c121820904a901360648087171a01e401b806117820ff406d89b50f0e049475f811104b6013412181c700e2407206dc1170269023e0308103011e040c09280610f0e05a42038ebf07c6096c0e3850100e2036c2d8410380f205640818037017e0324043806108b6111c06789b70aea16dc05584d90e11040e064807902b2021c01b806108b62e3c5c585b7051e0e542ba8b850e0e1c2c38983111e2a1b3432b8103024a41645c083fd0f022bf2081c99901560ffc0cd40e19ab208946ad40c981c201e404380370192201403087871ee6101c2238c3f0aea1c247618f1d01c6049419740c980f23dcc0708087006e040c5de80c913d1038603c8087006e01842038eb70e32038408683fd0e1215d44028bfe80f3009c03c828d15150446092804d0592079203cc079004e2b8c0138079006e018422383950aea1c243858ec30d9a3c7407188131d620a9c56083fd03ba2a1a03cc03700f2018420480270e3203841fe810d0e1215d455f410d9d863bf47c786d11f4d01e60308719004e101c03c877f01c1021e030842700c2492c01b80610b363c9c9218167080e)) (q (ReplayFast.packedGroup 6 0x3bfc8b78850804b0a44204812507621fe4816810105263e8c79e8c590071006601585d3003200940168041049a289403b8a291e6a00047734077805a174c0158019004a22b4096806d072a1d3c383922d0002062c81f907080833c143ac8000805b00943e085d300560064036802d013611cc012922d008209341fb80770fa2291c88c8573025a096c90e8201006a01ee14b802080ef38ec386873d0e26195c2958261072a311c2b28a4b12b2281c2a0854709de017403e4041836238ec7298090805b174c012922d005601b400c8f0d1c761c2438684f91dfa1cf40208219012e28dc016909d14610096015806d0ba6006403b8e3b0e1213e4043800112aa2d3c50b8543004a01ea043c5d30056006403b89ed010e11fc5144087805601b471d87091dfa174c00c844504ea28647798a170afa46a203bc47300ee021c0cb80a1004b185c01240a18ba611cc2228087005601b403b8e3b0a86006410d814f0e1a1cf43898657038614ac13083951496281c124802d00ba47042a0807d9482034403e8a3c810f11fc043409b917609844584087805601b471d870d0e7a1c2477e807707ee174c00c844508e61054779814f038614ac0c4883d1496139c2db8e690b6101de015806d0ba6006471d87091dfa201404b8a37010e28142778a2d082201da04bc57d237e08f203bc077027a021a048c5b7235209942be8a3680f711142e9807a811b0a4c027407da32628fa03dc037143208c44f6407983f607e41514077827628da02bce25014e376a026cd691b6e07cc669402b880e174c06988050056009c916804d144a258451b8a7d07fe16dc0cd85b10b5e02ac628845b14ba14bc121404d8056009c069804d142e48b40138955025a096c238840707620fcc02b84f3191a22b40d9805d04be02d405690890e52063442f8182809b14ac015922d004e05ec069880508e601dc2b9804d0b6e05dc1014077880e48b42d780ab052e2a02026c4450ae617543b08f1f088a036a015c5d301a6201403c84070762111404681251d7e0f8c106804d00562b945548a97150a06a403b8573037a16c462881690a7a02dc5638dd718ba46dc14a82f30ec2033c55f4077888a3e1c3b0875d1e3e1a9411b80e308f23f9c46883fd00f63ac455f402b81a6201403c808d009a04941f1840700ee2a6c03e87091dfa00ac8d48a8f0ae605a42d8407d8aea230203bc0d3100a01e4046804d0ba604941f18407012e14ac03b8f3d0b6231440b48243118501de04b85d3006e20142b9859722ae1d8478f812504b6071c3cc84f31fce01f41c4837d00ee2b2a03ec12504b6071c3cc84f31fce03ac1be88c900ef101c1d8878708b63a3411c88ca809b04941f180d3100a101c03b807d16fa01342b985b102d22d740ea88f4809b013447a407d80ee056409283e3080e024479e85b118a205a404d807d22ba03245ce409b82b2049422286671d8619c45f88f150e121d8c8ef8fe7013646dc1eb83d507fa14bc0be8fe317d60d547488c048123174c01b812507320f8c3cc84f30ae6165c25485030122026c3848ec30846253204dc12523be3f9c1fe8bff1d22470c4a6409182b2111423185b7030a05e48d4916d04ba02443ab876107a20f541fe8f151e3e1b547f18fe706a60c3c376839680ef049412d81c707c6101c04d8077167202842d8816901d62cb2050c573009a23a203bc12507c6096c0e3809b080e01dc79e85b118a205a4064807d1d8619c43848763014200ac05f40c981c623c414a87f8817f15d447740778ba600dc092839907c61e6427984070ae6165c254850300ee02843848efd0fae175c071852902a217f45b040a18aea23e203bc159088a118c2db817901d601348d4825d0eae1d841eb83d107aa2fc478a8f1f0cde05f436a8fe31fce01f403b8353061e03d4050409b82b2101c22285d30a56092c04d9157236e15cc2d88c5102d214f44218dd71741026e0ac824b012e174c01b812507321e64279844508c61d5c3b08bf11e3e19bc8ef84751fce01f40ba83d707a20f541b6837d01c605f4056809b08da05742dd8b568137246c7588926811b034c4028079011a026c4bb8aa9152e3d1c0d587090ae61bd4055845b158d026e402809b15122a6c4b381ab01d615cc0d38a8e8137026c2b980bf22ae1eac4b4409b8a562014055845b01922b2c125809b0712054a064c8710ec23c7c7a380eb12dd02fe04b85730356223a046c0d3100a01e40ac808d0192264c05f8b34819305640698805088a03247a380bf0e122eec7618efd0dea05cc7c382b9173903260ac80d3100a279c2db916d1396116c0558573030a228a046c0d3100a01e40ac844508c6023404b824b019202fc08e80ab0ae6455c3ab876117e23c7c33791df1fce05cc1eb83d107aa0db4071817d015a046c453815d9e2a16dc7f186d50a82057208dc1871d62046a08ec09708b6226a064c159049614ac40284450192116c05585730bae1d8478f866f1e8e11d40b99037133503265d082a9133902360ac8805011a02fc4cb80eb1316116c0558573009a224a046c805130a2ce47a387091dfa459c4c28f470e1a1cf42e984070b6202ac273845b165a3edc1c4856480f311140468125023a15cc03c89ed13fa28044f588a90a56455c8e0875f13e61cf4748802d13ed01e6069808d023a16242b9812504b6) (ReplayFast.packedGroup 6 0x210a037c0650152005a035c14d055e2602032c53d0bd618743e185ad035a3d942d74063a4c602542ae405d80c60174032837506fe304a032c1cd00c7424c031837d070224aa031d093124e0e54601405d984e0dbc1c58c0480b7008c78940559b0a35a40f68cd280a301540288a3680ab015455480191766064c82b801917660154554819300b6269400c8bb30046042c3048d1280b701545548019176628dc028819080ab00645d98a3700a2240c02d845500aa2e5489a8e490a2d015602d8019176628dc028875506da100c000815900aa26944818095022e0b7c200805f00ba2e9c7c582171739017605880cb2241016e51b8055134a240c00c8bb30b462eb202ac051000200645d9867b032a235c5dc853d173a14bc209890280a300645d9861f03b9006e18d80990a5e14f40548ce0802f000414982910099004690c829710a1002e00580110036005c02890db00aa427402d4051894a126c028805500ba14e430e92250016004402d853b0abe01bc0318055094a126c02e853900b614ec2af861d017a12840c583e7078101760058017014a000424d805c80ab002c00b80a50002126c03c805d00f2002c00b80a50002014415084a50036126c29c853b1fca015422f806d0212065c0db885b00b611b415082a50766006c00b816d09ee17b42f090af063901760db805d05221ee202ec079006d015602d82a1054a0d1a028c05b08da3d6a020c33f16c500de66b8000804f0f8c274400180820174013801900a203c45bc800900aa03fc01b8a950002166c3398b430e6a04e4134400180ba0064020802700a203c4004805501fe00dc54a8b7900da00045a188571322017400c8041004e0144078800900aa03fc01b8a9508a601dc5bc40558c3a0a248e39099004100de00c805d00a2010400480371e1a015201bc01900ba01440208009004e48b44c880370d0605ba01bc04100320174916899102be114c0288009004e0a9c0b9866b18d60efc047806c800301b402e801900a22de47868ef300020192013c041004e17a402880611fca00da028c61700ba206c0288804804f0104013806100120174020802700c22de4036844d00d600040c78a9500ef1054020805d1de6418c5a180ff02fe1cd43ab80e304d202bc771406b80820174013806116f201b4415806580ca271c07f406580ba2a5402080650a860152032c05d00820a2c39a824701c63c644c8402780ba101c7f2802700322de4032859b079a3c84071810501fe0174020806b152a1cd4072805480d7017440b881b0095009e7f280ff00ba0104035907f0b36065c404802716b623cc78680b280d73f9400c80658226010202ec0410c420174405847300ca3ad42e9811280cb03bc02ecdfb00b9018e148802080ab174c01b8b428083010402a805d8046188414c4055915a0104235819512aa000422a84030c423ad40d982d3142d010600c8a22807b11742ce84bf0576134201ccc4318bd00ae0518d10803300ac4158019005604b401282910c3a271c12b81bf04b61dc410f402b8082049401e802b00720064309802508e618748e38415040a0f1c7d18f3d00da082424784e70ae6110471d871b0e261c3407186570e7a054402c81c3072a20f406881f31bb5010601c801908e6065c917403d805627b40128a190032184c51482750882471c5104039803200ac01c887b0092184c012861d238e01b42208473043603cc1094039843a0062015c061238e00660208019004a00dc1268a13005601b401c803d0faa185c028c2b300c9010623980390056009400c812f025a00dc53f8257006e076c53d806d006e258c71d870d0e7a1c4c32b87070d5a284c45e805d01fe08345248441072a02d406880ad031606340ab8297131220f48e084e70e0a294a01ec9631472042c12f87ac807311fc00c8025006e29fc015806d088200640128037149248b402a402b804a00dc00c8a49005622f400c8a7b0fa61f546a98a7f0f66023c4ff402b9426292412680ff147206a4015896304be372c341835d1c7a0d3c0da907b1c0a37a464f803d0956078402e806319b2382c854402b949228e43ea87d3049a10240aa812113fe20142f18a7e804b150c01584730072065c57c80250b8a0a0c7af870e8073216c012402d8c3a123a015c02b004a0a5c2e282830b7e0464035827d00d900ae10280258032009453d8a39117a284c015896304be02d409480ad022e2be44ff402b804a0064509802d01fe28e401c82970056006488b80fe807304940a18039090d00b60128019147222f407f8a13035200b44b1805d04be47948dd8e3d030500b600c80ff1472284c0d482930522050c6b4402b9f6a3cf2012c061003200948e380fe804b01848e3802d004a00640138473032e01842038121008235740d4802a8083009c48289a717722aac5828095026e0e5402e80f7216a2e5c81b8b9e8073101c8ba879907c6047c77f885122de13a4731843110e6013a016c0190506009c2398025032e018414991e501fe00ac016812120f60f9c33b80cc805b35a409a81d70352071c64a89051f321fea015c8e716522c144c18095072a03b43d8402580c2471c00c80ff024a0e64279806108121e6412d802500560a5c3b784771cc612a403580e7038e1242015c4f301fa102409287f9205a040471e8051003a3a340f383e309d2))) (q (q (ReplayFast.packedGroup 6 0x36446b681d31b45024e49e8d908123365c6b881d1191d021e6b881d31b6500fe00f8297052600fc1108e751f6a26f201fc031052e0a4c00081f523ca35b40fd81f904c6369c67e90c50d4d00f60fd81f919fd007e14b82930002058c043831b007a07e40fd8031052e0a4c0418e65027e3ab400f803f01220b7c41d809f1b4a024c25a8d6d1b4e06bc67e4093990235946aa8d5f217e12cc8e54091807a0a5c043862103f207ec1498da1011b0e9c80d83f1023d021e14b829301220002018c03103ee0a5c14981f5000100f614b829310a20002018c29703ee00c41498001007a171c027403d806207dc14b8293000200f46f8801d009d00f61498297006207f407481f703460004844884f011a3644644801d20f6132492d82851a26053409985430156223c0e288a68063423c0fe81ff052e0a4c62a8d911b4e314c6ae8cfd01260c6c1a1833f068236848d28d9f06aa00c46d1861d0b4e3c947a0850f1bea0abc1298087160100c601881d90079024e30e853c808b0e8c5f28044812302a40b140879b2221046448c5103ae357201ec5570079009e279802680fb186c79f407b809612e203bd12b024d01ae01183af0c0a042c06e8f68801f393400782da80d3002450240638096024c6cd405f8ade174202dc33b1d45012e00c80490046000410a8a35009617a4089404b82e20002021ca790a8e299201ec4af05c2134c8cc40358032006a015c61b0eaa115401183cb0b263f9402d85f10086170c19b82b72085006e016802b006a006c0c98a7b1176000431090f70095006e26e8a7d006a006c4fe8a7b11760004310840d1d6a3c0c2d9806d0ae6139c01e92450097297429e80a903bd00f6206862112c222ec2608a510382133c53387e714b9006e4fe8a7b0b6e22ec000802300a2006c52e841f12c21f6453784030c4216cc3f3924509ce299c1bd8a50806b19ec30f89611efa0144000801d142206a412f921a805700b403e80350056150c028402b80a200ac7be894a805701440008023012a00f4015804b0c42017a025c0230cf606540c08c3e8057000404a804b005601a2025c001012a008c031861f15c627940c98cc7110e012c01989411651018e00080950046017e67180a91c9209c46528f7d13ca017c5fe403d80a23df45ef4035800201f4028802d006a00f42a1806b122500f601e89130f1e078a01ec001007a21ac30380230002174c00d809512ee2b1c310924519c609cc55f403d93ce2f8401e8f0d15c900f601180010ba6006c60d817b0846199c5f88fc30fce2dfa01ac001005a00d401e8063012a138c3cd40639146253406088d0807b00040168195007a43dc031806880d7025401e80698046338c030c8d7015100d6435802d94ea0184034824d00d60024016812d17b2000461c887d128a02543cd8573014e096c01a807b243901ae1038804805b00b44028207005b29d40348bd902be00040308c390b7200b48b68c1315ba277c61d814b001101a653a887d0bd2078c004402d88fe30ec0308c39000200b45ec894514ea48b404a812b15b900b677980510bd200b2030c9c7024629d201ec02b0c42185c30e803d0002006453a8c3b128a2f641658c38807b188430b8ef300a20064016c07d14e900ae310922d00322b7200ec01d0b2a3ed200ec9c7002e0004247907b1d0e00741ae829724b100761a78e75036a04c424c8495002e123c30f8e870d06068400085c5015a01b400c8297003a0c7430a8a34803b005c110802c802f00ac01e801d0002187410a8017045500ae148861d0506214c030856d094600f400e829100020a0c10a804900561e0c0f5808680c300f400e82910506000410a8049043e3ebc06f802b0bd6047c3dc403d803a0a0c02481b5069e4604034401d80923a1c148828300020854003801d007600ac7378060803b0124279800700060074042882f050606e403282811d0e0a440008215007a17942f5834107c22da4087802a807b0124279800700060074141886f00ca0a0474382910002187410a803d0f0621b407d8d63045e099a01ece8709e601ac4c09079039207fc204803d013217bc189858d012101a614880010c3a0a0c10a80490d06495c1ae907b18a238f473a8143079e217403b806d03e20d2c07c80f300d2254a013c0a104b5002e0058026815b002c08a40ab80163cca053c00b0b05012e005804a802b002c00a40a58016056a051c00b0b21028600587508137002c3a1409980163de204bc00b1c7d024600584a8803b002c00e408f803201f200bc5eb002d022600c8a0e80fb0884004402b805601f4117887480fb366411a8d5a80c3018411480e080c3343c68882231a1100ae0158d1a8073006451a4025809241ec1428049007246f4149802506be0d6c0854053897600c40ec82e10d0e3f1a012c04900720a4c0118053049a009451a405380920184401811280730194024845b00fa00e488e88130a721a342898086807301f4032845b052600040dd8089080e45bc02985390a2600e2044c1bb00fa0224043c293052200046698d6903da49a203ec0650682116c1d88293052206b4871820f18b2116c6fa407983ca0f240e8819c80df058c000406580de012403281f711da0d72032c291000203ec032407780ee01e46f9822d1c2501e603b8233044a37fa03bcd4d1a66089c69e406580ca) (ReplayFast.packedGroup 6 0x8fc2d68f310122001c000801100063d7c7eb802703f21d340094029801e38f400540038006243a013c00301cd00860019174803f000c13f401b800609e200ac00319490046001803e801b004c0004007801e003400380010022067c009c00311110046001800d000e022c0fc81fb028e1a0c00f802b0042389c70f90d51586388403a85530c1600d2006c003000e000490c805701060122003c00f0006001c0108011066200340098dab20aa07ba008c003000e31946348021044200f4027813f0b8e0d0c01680811c663a04108856b00be1bea003c007001e0044001803d063600846348c65009e04fc2e38341067e0d0c0408ddb1c36006c7408e0f00a63c9471040118006003c00380010a261ae40fd874d1e4a38840148e26800f003c00e8003007a14d4000800703ee069435c8331007e00540088027011201e4904814507c5009e0018001003224fc671809511c50056001893f00c6338a008c00308be0264008858f0be500460018099012e3ba2003c003007e000c0008007001e3702003c45f005a003c7ac8011005a14fc00a80070476009c0184015825a0f8c00a4007805a14fc0088007068214d411d845f086610ec2f081cf09e6094c052803b00723fbc79083e7205e06340cb403982820524272825a800f0cd422f867b0b3e187c0c98041000e06e41f08fef0bc2094a016c0030022011c2f0800f005a184c002800108be37040228039076238cc024c13f0041011e001800f00023704001800f157a00b40088613067e006c1a0833f000a117c01c8b0d1e4e2da401d805107ca40bc1b24039800a044401c402d801e000c3098011006a14d400284f30002370419f83350036011c0108c6918ca04fc2c0802d010246941b284e10135011e309808e8023000c0088000808b000c634403780063702019c0031c4d00be7be80048057003c0018e24804f000c632401b8006387a00bc0a901760184724847300360014000819f1efa10340208033000601640138017013a0f0c04f402780064672012c00300ad008e0019218802f00bc4c1400b8042000e14880030016003c0248001019a41ec02a4003800601240038e9705220004005800f0096012406686f11fed002e049800b01260a441379257002d002e137800f10950016011800521ee002c054803d00dd0016012802b000900960008005020e00cc011800f004e00940028001020e003c0268027800a0654003808d0151001601981b50009002e01981b4800b000405d8195004600cc310800500d611cc005802701523924138803703ee01e403440378002008c01986210016009c05484572432021c241402780ae009602e8538801701f4002c0050152115c00580670905002e002800b0c4200040548457004617d422485c300d9002e31080a91c9200cc2d0849f081a0f02002c6210002008c0028e49007a015a002c621006600042798023000a00f401b8045001611647e485f5013201fc0fd810d0171002e206862100661a72002c0330046188422b840d0b660f0c2418195021613cc2358073004a168400283370bc2011c03b80d7004e002a031c8d9012a2812002c0370bea01fc002807480b700f4310840d008101360118056806718842e54025893216d2001c00105223c64001827a802f003c03140038092016c0328017004a000c06a801705220094007804c800701240078033000e000c09f8071010a41e4913834480b7003c79e400b80b60fac005405180f6014200fc36d0692007a049c0170499024675390d504a5023674b88e0810f0cfc29e407f8b8a1462036c87f243100a66718dc11bb607e40fb80290962340c7068de280bb144c6e0403f801e0a6201ec53d007a0004054803f0522003c00e8dc0809f003c00080210b8e3702013c16b004d00fe289853b001e06b201ec00f00ca0a62018c1b91d3100b601f81030702299200fc36d00ba3934063400f8c42003c00c802c801f1874310801f06da0a5c00080310aaa14ac07d803d014e06940fd81f9018603141c08395199e32446148033001d00c6310801f00620a5c046809107020e541c9804f161e46c458d404f80020a5c018801f0c4202341b68293010e024c8d880ab0bfe3c942d38513041601b40278f4100fe2e947568252812700c414b82930125024614b8031003e188414980910142021c049c0930e8a171c42040a18142236a048c2970062007c310808d2362024446f837d11c5024614b8031003e0db4043809101571d1434185c7060502460008031052e0a4c2ff8f250a26082c048806d8d06423c0364091809e160404f408d811a14f4043cd971ae2021c04881cb21aa358a053c94707120df41c7892f127246c449140a1871e0e4c471408d904e00b458a838d11c501ee03d8379071e2e9203dcb9306fa2e4201fc1031171007e00f8031052e0a4c050803f011a024c17a82fd00da07ec0fc8513014e3c942f38f4100f501b6049829705260004027801d24b614f4758806d0b4e0b1a046c01f00020a5c0508293011a013c00e803f0a7a0cec92d829705260004027801d0d0600c4871806d058e2a6412a408d8c3a007c289803f1f9a425c29e81f903f6188404640a7803a4202050c293052e007c0338da081273b3c30e8df0807f0a5c1498da0803f00fc00f8031052e0a4c04990d50141021e0438d968143)) (q (ReplayFast.packedGroup 3 0x240038001006e144c0054007805e001a004c05b000f000400180070012003c0088f5f003207e457c81968033009c00f85c50046002e0d685388013000c000800f11ee00dc47b80070002003c2f48003003200242c0800a803302a420a8669003215448d883c080331434011400991ee001c05485e9006a0084007820b01b2028c00c91b10012010c0194015827e002a006c00100060092002c0a90049000e007800303ee215400181f71e920012001c0030c420052001c01d033e000c006801d1be200f420692450781000e0038003003500360cf800c802b001c1438005800a00a2009c0730029000e00780290482) (ReplayFast.packedGroup 1 0x3c0018001000e008c002800700060004012808300290016003800900060014000400991ae392400480170025002600680078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29401 : (runProg 6 (evenMask 217) (s29401,get4 s29401 0) p29401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h87 h88 h91 h92 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29401 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4288 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5072 u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2251 43),Z5817,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3235 u64 64),(R Z7732 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z4702,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1546 96),(R (R Z5193 u84 84) u86 86),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2481,(R Z6764 u16 16),Z2481,Z2481⟩,Z3489⟩,⟨⟨Z500,(R Z4833 u72 72),Z500,Z500⟩,⟨Z1885,(R Z5345 u84 84),Z1885,Z1885⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7066 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3739⟩,⟨⟨(R Z748 u16 16),(R Z4946 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2059,Z5599,Z2059,Z2059⟩,⟨(R Z2970 u60 60),(R Z7328 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4361 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R (R Z5096 u78 78) u86 86),Z1307,Z1307⟩,⟨(R u45 Z2311 45),(R Z5839 u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R (R Z7790 u30 30) u64 64),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨Z270,(R Z4746 u72 72),Z270,Z270⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5239,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3531⟩,⟨⟨(R u107 Z545 107),(R (R Z4872 u72 72) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1956,(R Z5406 u84 84),Z1956,Z1956⟩,⟨Z2736,(R Z7192 u92 92),Z2736,Z2736⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2096 u120 120),Z5631,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2997,(R (R Z7364 u16 16) u30 30),Z2997,Z2997⟩,(R Z4063 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,(R Z5141 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2330 45),(R Z6037 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨Z354,(R (R Z4769 u72 72) u86 86),Z354,Z354⟩,⟨Z1778,Z5283,Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R Z6919 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩,⟨⟨Z592,(R Z4892 u72 72),Z592,Z592⟩,⟨Z1988,(R Z5458 u86 86),Z1988,Z1988⟩,⟨Z2787,(R Z7255 u92 92),Z2787,Z2787⟩,Z3831⟩,⟨⟨(R Z959 u23 23),Z5027,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2178,Z5723,Z2178,Z2178⟩,⟨(R u109 Z3137 109),(R Z7414 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z160,Z4628,Z160,Z160⟩,⟨(R (R Z1434 u27 27) u32 32),(R Z5171 u78 78),(R (R Z1434 u27 27) u32 32),(R (R Z1434 u27 27) u32 32)⟩,⟨Z2382,(R Z6448 u64 64),Z2382,Z2382⟩,Z3433⟩,⟨⟨Z455,(R (R Z4793 u72 72) u84 84),Z455,Z455⟩,⟨Z1849,Z5306,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z7005 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3679⟩,⟨⟨(R u45 Z634 45),(R (R Z4917 u78 78) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2032,(R Z5487 u86 86),Z2032,Z2032⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7302 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3878⟩,⟨⟨Z1050,Z5049,Z1050,Z1050⟩,⟨(R u107 Z2226 107),(R Z5749 u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3189,(R (R Z7530 u64 64) u92 92),Z3189,Z3189⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4328 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1193 87),(R (R Z5080 u78 78) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2272 107),Z5822,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3260 u95 95) u123 123),(R (R Z7736 u30 30) u92 92),(R (R Z3260 u95 95) u123 123),(R (R Z3260 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4716 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z5209 u86 86),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨Z2486,(R (R Z6770 u16 16) u30 30),Z2486,Z2486⟩,Z3498⟩,⟨⟨(R Z507 u78 78),(R Z4850 u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1890,(R Z5367 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7173 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩,⟨⟨(R Z774 u95 95),(R Z4957 u86 86),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z2063,Z5603,Z2063,Z2063⟩,⟨(R u124 Z2975 124),(R (R Z7344 u16 16) u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4425,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1315,(R (R Z5101 u78 78) u86 86),Z1315,Z1315⟩,⟨(R u109 Z2315 109),Z5845,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R (R Z7796 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4751 u72 72) u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1742,(R Z5243 u120 120),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6873 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3585⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4877 u72 72),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1965,(R (R Z5413 u84 84) u120 120),Z1965,Z1965⟩,⟨Z2748,Z7216,Z2748,Z2748⟩,Z3800⟩,⟨⟨Z894,Z4990,Z894,Z894⟩,⟨(R (R Z2101 u72 72) u120 120),Z5636,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u124 Z3092 124),(R (R Z7368 u16 16) u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,(R Z5146 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2334 45),(R Z6200 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3384⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4776 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1784,Z5290,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z6925 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨Z604,(R Z4897 u72 72),Z604,Z604⟩,⟨Z1992,(R Z5463 u86 86),Z1992,Z1992⟩,⟨(R Z2810 u23 23),(R (R Z7264 u30 30) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3845⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5031,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2203,Z5730,Z2203,Z2203⟩,⟨(R u109 Z3145 109),(R Z7443 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z176,Z4652,Z176,Z176⟩,⟨(R Z1489 u30 30),(R Z5176 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6600 u30 30) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3452⟩,⟨⟨Z469,(R (R Z4800 u72 72) u86 86),Z469,Z469⟩,⟨Z1858,(R (R Z5314 u84 84) u86 86),Z1858,Z1858⟩,⟨Z2634,Z7018,Z2634,Z2634⟩,Z3684⟩,⟨⟨(R u109 Z663 109),Z4924,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2047,(R Z5492 u86 86),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3882⟩,⟨⟨(R u87 Z1083 87),Z5056,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z2232 107),Z5791,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3197,(R (R Z7588 u30 30) u92 92),Z3197,Z3197⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4346 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1276 u27 27),(R (R (R Z5084 u78 78) u84 84) u120 120),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5827,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3291 124),(R (R (R Z7747 u64 64) u92 92) u95 95),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z255,(R (R Z4735 u72 72) u84 84),Z255,Z255⟩,⟨(R u96 (R u88 Z1665 88) 96),(R Z5215 u86 86),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u49 Z2503 49),(R Z6776 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3505⟩,⟨⟨(R Z511 u78 78),(R Z4854 u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u109 Z1918 109),(R Z5388 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨Z810,(R Z4961 u86 86),Z810,Z810⟩,⟨Z2067,Z5618,Z2067,Z2067⟩,⟨(R u124 Z2983 124),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4444,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R Z5120 u78 78),Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩,⟨⟨Z309,(R (R Z4757 u72 72) u78 78),Z309,Z309⟩,⟨Z1756,Z5260,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6901 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩,⟨⟨Z565,(R Z4882 u72 72),Z565,Z565⟩,⟨Z1969,(R Z5437 u86 86),Z1969,Z1969⟩,⟨Z2757,(R Z7238 u92 92),Z2757,Z2757⟩,Z3818⟩,⟨⟨Z908,Z5007,Z908,Z908⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5642,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z7387 u16 16) u64 64),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1356 u92 92),(R (R Z5161 u78 78) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2338 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3393⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4780 u72 72) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u43 Z1804 43),(R Z5294 u120 120),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2574,(R Z6930 u16 16),Z2574,Z2574⟩,Z3660⟩,⟨⟨(R Z615 u92 92),(R Z4904 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1996,(R (R Z5477 u86 86) u120 120),Z1996,Z1996⟩,⟨(R Z2834 u120 120),(R Z7291 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3861⟩,⟨⟨Z997,Z5036,Z997,Z997⟩,⟨(R u43 Z2210 43),Z5738,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3153,(R (R Z7453 u30 30) u95 95),Z3153,Z3153⟩,(R (R Z4176 u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4674,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1498,(R Z5181 u78 78),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3458⟩,⟨⟨Z474,(R (R Z4807 u72 72) u86 86),Z474,Z474⟩,⟨Z1870,(R (R Z5320 u84 84) u86 86),Z1870,Z1870⟩,⟨(R Z2649 u60 60),(R Z7033 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3707⟩,⟨⟨(R Z693 u16 16),Z4930,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2051,(R Z5497 u86 86),Z2051,Z2051⟩,⟨(R Z2942 u123 123),(R Z7316 u16 16),(R Z2942 u123 123),(R Z2942 u123 123)⟩,Z3970⟩,⟨⟨Z1105,(R Z5062 u78 78),Z1105,Z1105⟩,⟨(R u107 Z2239 107),(R Z5798 u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3206,(R (R Z7688 u30 30) u92 92),Z3206,Z3206⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4351 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1284 91),(R (R Z5091 u78 78) u86 86),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 Z2300 45),(R Z5833 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u96 Z3300 96),(R (R (R Z7775 u30 30) u64 64) u95 95),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z263,(R Z4742 u72 72),Z263,Z263⟩,⟨(R u96 (R (R Z1674 u92 92) u95 95) 96),(R Z5220 u86 86),(R u96 (R (R Z1674 u92 92) u95 95) 96),(R u96 (R (R Z1674 u92 92) u95 95) 96)⟩,⟨(R u113 Z2508 113),(R Z6792 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩,⟨⟨(R u43 Z521 43),(R Z4868 u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u109 Z1931 109),(R Z5397 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7185 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2076,Z5626,Z2076,Z2076⟩,⟨(R u124 Z2987 124),(R (R Z7360 u16 16) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4456 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1338,(R Z5125 u78 78),Z1338,Z1338⟩,⟨(R u109 Z2326 109),(R Z5864 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩,⟨⟨(R u87 Z342 87),(R (R Z4763 u72 72) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1772,Z5266,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6915,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3610⟩,⟨⟨(R Z587 u16 16),(R Z4887 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1982,(R Z5442 u86 86),Z1982,Z1982⟩,⟨(R (R Z2782 u86 86) u120 120),(R (R Z7248 u30 30) u92 92),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3826⟩,⟨⟨(R Z933 u84 84),Z5021,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2155,(R Z5648 u120 120),Z2155,Z2155⟩,⟨(R u45 Z3115 45),(R Z7395 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z141,Z4616,Z141,Z141⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5166 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 Z2358 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3403⟩,⟨⟨(R u65 Z434 65),(R (R Z4786 u72 72) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u107 Z1827 107),Z5301,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2600,(R (R Z6992 u30 30) u92 92),Z2600,Z2600⟩,Z3671⟩,⟨⟨(R u45 Z622 45),(R Z4910 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2018,(R Z5482 u86 86),Z2018,Z2018⟩,⟨Z2852,(R Z7296 u16 16),Z2852,Z2852⟩,Z3874⟩,⟨⟨Z1004,(R Z5043 u120 120),Z1004,Z1004⟩,⟨(R u43 Z2216 43),(R Z5743 u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7459 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1513 u95 95),(R Z5186 u78 78),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6748 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3464⟩,⟨⟨Z478,(R (R Z4812 u72 72) u86 86),Z478,Z478⟩,⟨Z1879,(R (R Z5325 u84 84) u86 86),Z1879,Z1879⟩,⟨(R Z2653 u60 60),(R Z7052 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3713⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4935,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2055,(R Z5502 u86 86),Z2055,Z2055⟩,⟨Z2956,(R (R Z7322 u16 16) u92 92),Z2956,Z2956⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z5067 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2244 43),Z5806,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3210,(R (R Z7697 u30 30) u95 95),Z3210,Z3210⟩,(R (R Z4254 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4312 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1186 87),(R (R (R Z5073 u78 78) u84 84) u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2269 107),Z5818,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3236 u64 64),(R (R (R Z7733 u30 30) u92 92) u95 95),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1549 96),(R Z5203 u84 84),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2482,(R Z6766 u16 16),Z2482,Z2482⟩,Z3491⟩,⟨⟨Z501,(R (R Z4834 u72 72) u120 120),Z501,Z501⟩,⟨Z1886,(R Z5347 u84 84),Z1886,Z1886⟩,⟨Z2681,(R (R Z7144 u30 30) u64 64),Z2681,Z2681⟩,Z3741⟩,⟨⟨(R Z749 u16 16),(R Z4950 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2060,Z5600,Z2060,Z2060⟩,⟨Z2971,(R Z7330 u16 16),Z2971,Z2971⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4362 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1309,(R (R Z5097 u78 78) u86 86),Z1309,Z1309⟩,⟨(R u45 Z2312 45),Z5841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7792 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z272,(R (R Z4747 u72 72) u120 120),Z272,Z272⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5240,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6851 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩,⟨⟨(R u107 Z547 107),(R Z4874 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1959,(R Z5407 u84 84),Z1959,Z1959⟩,⟨Z2737,(R Z7193 u30 30),Z2737,Z2737⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2098 u72 72) u120 120),Z5632,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u43 Z3011 43),(R (R Z7365 u16 16) u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R Z5142 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨Z357,(R Z4771 u72 72),Z357,Z357⟩,⟨Z1780,Z5286,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z6921 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩,⟨⟨Z593,(R Z4893 u72 72),Z593,Z593⟩,⟨Z1989,(R Z5459 u86 86),Z1989,Z1989⟩,⟨Z2789,(R (R Z7256 u64 64) u92 92),Z2789,Z2789⟩,Z3832⟩,⟨⟨(R Z960 u27 27),Z5028,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2180,Z5726,Z2180,Z2180⟩,⟨(R u109 Z3139 109),(R Z7434 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4636 u120 120),Z161,Z161⟩,⟨(R (R (R Z1435 u27 27) u32 32) u60 60),(R Z5172 u78 78),(R (R (R Z1435 u27 27) u32 32) u60 60),(R (R (R Z1435 u27 27) u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6597 u30 30) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩,⟨⟨Z459,(R (R Z4794 u72 72) u84 84),Z459,Z459⟩,⟨Z1850,(R Z5308 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩,⟨⟨(R u109 Z657 109),(R Z4919 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2043,(R Z5488 u86 86),Z2043,Z2043⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7303 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3879⟩,⟨⟨(R Z1065 u23 23),Z5050,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2227 107),Z5752,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3191,(R (R Z7538 u30 30) u64 64),Z3191,Z3191⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4338 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5081 u78 78) u84 84),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u107 Z2273 107),Z5823,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3261 u95 95),(R (R Z7737 u30 30) u92 92),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1588,(R Z5211 u86 86),Z1588,Z1588⟩,⟨(R u49 Z2490 49),(R Z6773 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩,⟨⟨(R Z508 u78 78),(R Z4851 u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u45 Z1892 45),(R Z5371 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),(R Z7174 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3760⟩,⟨⟨(R Z775 u95 95),(R Z4958 u86 86),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z2064,(R Z5604 u120 120),Z2064,Z2064⟩,⟨(R u124 Z2976 124),(R Z7348 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1316,(R Z5116 u78 78),Z1316,Z1316⟩,⟨(R u109 Z2316 109),(R Z5849 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,(R Z7839 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z4752 u72 72) u78 78) u84 84),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1752,Z5245,Z1752,Z1752⟩,⟨Z2522,(R Z6880 u64 64),Z2522,Z2522⟩,Z3586⟩,⟨⟨(R u107 Z556 107),(R Z4878 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1966,(R Z5432 u86 86),Z1966,Z1966⟩,⟨Z2749,(R Z7217 u92 92),Z2749,Z2749⟩,Z3810⟩,⟨⟨Z897,Z5003,Z897,Z897⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5638,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4540 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R Z5147 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2335 45),(R Z6230 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3388⟩,⟨⟨(R Z375 u16 16),(R Z4777 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u43 Z1789 43),Z5291,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6927 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3653⟩,⟨⟨Z609,(R (R Z4899 u72 72) u120 120),Z609,Z609⟩,⟨Z1993,(R Z5473 u86 86),Z1993,Z1993⟩,⟨(R u87 Z2828 87),Z7280,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3847⟩,⟨⟨Z991,(R Z5032 u120 120),Z991,Z991⟩,⟨Z2204,Z5731,Z2204,Z2204⟩,⟨(R u109 Z3147 109),(R (R Z7444 u30 30) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z182,Z4656,Z182,Z182⟩,⟨(R Z1490 u30 30),(R Z5177 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6628 u64 64) u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3454⟩,⟨⟨Z470,(R (R Z4802 u72 72) u86 86),Z470,Z470⟩,⟨Z1862,(R (R Z5316 u84 84) u86 86),Z1862,Z1862⟩,⟨Z2635,(R Z7021 u64 64),Z2635,Z2635⟩,Z3688⟩,⟨⟨(R u109 Z664 109),Z4926,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2048,(R Z5493 u86 86),Z2048,Z2048⟩,⟨(R u113 Z2924 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3884⟩,⟨⟨(R Z1093 u86 86),(R (R Z5057 u78 78) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z2234 107),(R Z5792 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3202,(R Z7595 u92 92),Z3202,Z3202⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4348 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1278 u27 27),(R (R Z5086 u78 78) u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2277 107),(R Z5828 u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u96 Z3294 96),(R Z7764 u92 92),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z258,(R (R Z4736 u72 72) u86 86),Z258,Z258⟩,⟨(R u96 (R u88 Z1666 88) 96),(R Z5216 u86 86),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u49 Z2505 49),(R Z6777 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩,⟨⟨Z512,(R (R Z4855 u72 72) u120 120),Z512,Z512⟩,⟨(R u109 Z1924 109),(R Z5391 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨(R u96 Z813 96),(R (R Z4962 u86 86) u120 120),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z2068,Z5620,Z2068,Z2068⟩,⟨(R u124 Z2984 124),(R (R (R Z7354 u16 16) u92 92) u95 95),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,(R Z5121 u78 78),Z1323,Z1323⟩,⟨(R u109 Z2323 109),(R Z5858 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R Z323 u23 23),(R (R Z4760 u72 72) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1768,Z5262,Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z6906,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩,⟨⟨Z579,(R Z4883 u72 72),Z579,Z579⟩,⟨Z1972,(R Z5438 u86 86),Z1972,Z1972⟩,⟨Z2768,Z7244,Z2768,Z2768⟩,Z3821⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5008 u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5643 u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),(R Z7388 u16 16),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1359 u92 92),(R Z5163 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3395⟩,⟨⟨Z406,(R Z4782 u72 72),Z406,Z406⟩,⟨(R u107 Z1815 107),Z5296,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3661⟩,⟨⟨(R Z616 u92 92),(R (R Z4905 u78 78) u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1999,(R Z5479 u86 86),Z1999,Z1999⟩,⟨Z2841,(R Z7292 u64 64),Z2841,Z2841⟩,Z3866⟩,⟨⟨Z998,(R Z5038 u120 120),Z998,Z998⟩,⟨(R u43 Z2212 43),(R Z5739 u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3158,(R Z7455 u30 30),Z3158,Z3158⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4676,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1499,(R Z5182 u78 78),Z1499,Z1499⟩,⟨Z2435,(R Z6722 u30 30),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z475,(R (R Z4808 u72 72) u86 86),Z475,Z475⟩,⟨Z1873,(R (R Z5321 u84 84) u86 86),Z1873,Z1873⟩,⟨(R Z2650 u60 60),(R Z7035 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3708⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4931,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2052,(R Z5498 u86 86),Z2052,Z2052⟩,⟨Z2946,(R Z7318 u16 16),Z2946,Z2946⟩,(R Z3976 u72 72)⟩,⟨⟨Z1114,(R Z5064 u78 78),Z1114,Z1114⟩,⟨(R (R u107 Z2241 107) u123 123),Z5800,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3207,(R Z7693 u92 92),Z3207,Z3207⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4352 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1292 91),(R (R Z5093 u78 78) u86 86),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2301 45),(R Z5834 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3302 124),(R (R Z7781 u30 30) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z267,(R Z4743 u72 72),Z267,Z267⟩,⟨Z1678,(R Z5221 u86 86),Z1678,Z1678⟩,⟨(R u113 Z2509 113),(R Z6797 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩,⟨⟨(R u43 Z525 43),(R Z4869 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1943,(R Z5398 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7186 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3784⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4982,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2077,Z5627,Z2077,Z2077⟩,⟨(R u124 Z2988 124),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1339,(R Z5126 u78 78),Z1339,Z1339⟩,⟨(R u109 Z2327 109),(R Z5865 u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4764 u72 72) u78 78) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1774,Z5277,Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6916 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩,⟨⟨(R Z588 u16 16),(R Z4888 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1983,(R Z5455 u86 86),Z1983,Z1983⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7249 u92 92) u95 95),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3827⟩,⟨⟨(R Z934 u86 86),Z5022,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2175,(R Z5649 u120 120),Z2175,Z2175⟩,⟨(R u45 Z3117 45),(R (R Z7396 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨Z146,Z4620,Z146,Z146⟩,⟨(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123),(R Z5167 u78 78),(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2360 109),(R Z6316 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨(R u65 Z437 65),(R (R Z4790 u72 72) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1828 107),Z5302,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R Z7000 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨(R u45 Z625 45),(R Z4913 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z2020,(R Z5483 u86 86),Z2020,Z2020⟩,⟨(R Z2861 u64 64),(R (R Z7297 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3875⟩,⟨⟨Z1005,Z5045,Z1005,Z1005⟩,⟨(R u43 Z2222 43),Z5745,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7460 u30 30) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4692,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1514 u95 95),(R (R Z5188 u78 78) u120 120),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6754 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z483,(R Z4827 u72 72),Z483,Z483⟩,⟨Z1880,(R (R Z5326 u84 84) u86 86),Z1880,Z1880⟩,⟨(R Z2654 u60 60),(R Z7053 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3715⟩,⟨⟨Z724,Z4936,Z724,Z724⟩,⟨Z2056,(R (R Z5504 u86 86) u120 120),Z2056,Z2056⟩,⟨Z2963,(R (R Z7323 u16 16) u30 30),Z2963,Z2963⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z5068 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2246 43),(R Z5807 u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7703 u30 30),Z3211,Z3211⟩,(R (R Z4255 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4320 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1187 87),(R (R Z5075 u78 78) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2270 107),(R Z5819 u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R (R Z7734 u30 30) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z227 65),Z4708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1552,(R (R Z5204 u84 84) u120 120),Z1552,Z1552⟩,⟨Z2483,(R Z6768 u16 16),Z2483,Z2483⟩,Z3495⟩,⟨⟨Z505,(R Z4836 u72 72),Z505,Z505⟩,⟨Z1887,(R Z5350 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z7159,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩,⟨⟨Z772,(R Z4953 u86 86),Z772,Z772⟩,⟨Z2061,Z5601,Z2061,Z2061⟩,⟨(R Z2972 u60 60),(R (R Z7331 u16 16) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4364 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1310,(R (R (R Z5098 u78 78) u86 86) u120 120),Z1310,Z1310⟩,⟨(R u109 Z2313 109),Z5842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7793 u30 30) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4749 u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5241,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4875 u72 72),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1962,(R Z5410 u84 84),Z1962,Z1962⟩,⟨Z2745,Z7200,Z2745,Z2745⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4987 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5633,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u43 Z3016 43),(R (R Z7366 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1350,(R Z5143 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2332 45),Z6112,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3378⟩,⟨⟨Z360,(R Z4773 u72 72),Z360,Z360⟩,⟨Z1781,Z5287,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩,⟨⟨Z596,(R (R Z4894 u72 72) u120 120),Z596,Z596⟩,⟨Z1990,(R (R Z5460 u86 86) u120 120),Z1990,Z1990⟩,⟨Z2792,(R (R Z7257 u30 30) u95 95),Z2792,Z2792⟩,Z3842⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5029,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2201,Z5727,Z2201,Z2201⟩,⟨(R u109 Z3141 109),(R Z7435 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z163,Z4644,Z163,Z163⟩,⟨Z1466,(R Z5173 u78 78),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6598 u30 30) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩,⟨⟨Z463,(R (R (R Z4795 u72 72) u84 84) u120 120),Z463,Z463⟩,⟨Z1853,(R Z5309 u120 120),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7009 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3682⟩,⟨⟨(R u109 Z659 109),(R Z4920 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2044,(R Z5489 u86 86),Z2044,Z2044⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7304 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3880⟩,⟨⟨(R Z1068 u23 23),(R Z5052 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z2228 107),Z5789,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3193,(R Z7578 u92 92),Z3193,Z3193⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4340 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z5082 u78 78) u84 84),Z1254,Z1254⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5824 u120 120),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z3262 u95 95) u123 123),(R (R Z7739 u30 30) u92 92),(R (R Z3262 u95 95) u123 123),(R (R Z3262 u95 95) u123 123)⟩⟩,⟨⟨Z247,(R (R Z4733 u72 72) u78 78),Z247,Z247⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),(R Z5213 u86 86),(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,⟨(R u49 Z2495 49),(R Z6774 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩,⟨⟨Z509,(R Z4852 u72 72),Z509,Z509⟩,⟨(R u45 Z1905 45),(R Z5384 u84 84),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2708 113),(R Z7175 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩,⟨⟨(R Z776 u95 95),(R Z4959 u86 86),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2065,Z5606,Z2065,Z2065⟩,⟨Z2978,(R Z7351 u16 16),Z2978,Z2978⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1317,(R Z5118 u78 78),Z1317,Z1317⟩,⟨(R u109 Z2317 109),(R Z5853 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z7841 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z300,(R (R (R Z4753 u72 72) u78 78) u86 86),Z300,Z300⟩,⟨Z1754,Z5246,Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6882 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4879 u72 72) u120 120),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1967,(R Z5435 u86 86),Z1967,Z1967⟩,⟨Z2750,Z7225,Z2750,Z2750⟩,Z3813⟩,⟨⟨Z906,Z5004,Z906,Z906⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5639 u120 120),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4548,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1354 u92 92),(R Z5157 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6232 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3390⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4778 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u43 Z1793 43),Z5292,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R Z6928 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩,⟨⟨(R Z612 u92 92),(R (R Z4900 u72 72) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1994,(R Z5475 u86 86),Z1994,Z1994⟩,⟨(R u87 Z2831 87),Z7288,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3848⟩,⟨⟨Z992,Z5034,Z992,Z992⟩,⟨Z2205,Z5732,Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7451 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4668,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1491 u30 30),(R Z5178 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6664,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3455⟩,⟨⟨Z471,(R (R Z4804 u72 72) u86 86),Z471,Z471⟩,⟨Z1863,(R (R Z5318 u84 84) u86 86),Z1863,Z1863⟩,⟨Z2640,(R Z7026 u64 64),Z2640,Z2640⟩,Z3689⟩,⟨⟨(R Z665 u78 78),Z4928,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2049,(R Z5494 u86 86),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3885⟩,⟨⟨Z1101,(R (R Z5058 u78 78) u86 86),Z1101,Z1101⟩,⟨(R u107 Z2235 107),Z5794,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3204,(R Z7601 u30 30),Z3204,Z3204⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4349 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1281 91),(R (R Z5087 u78 78) u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5830,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3296 124),(R (R Z7768 u64 64) u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z261,(R Z4738 u72 72),Z261,Z261⟩,⟨(R u96 Z1667 96),(R Z5217 u86 86),(R u96 Z1667 96),(R u96 Z1667 96)⟩,⟨(R u113 Z2506 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩,⟨⟨(R u43 Z516 43),(R Z4857 u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u109 Z1925 109),(R Z5392 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7183 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3767⟩,⟨⟨(R u96 Z822 96),(R Z4964 u86 86),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z2069,(R Z5621 u120 120),Z2069,Z2069⟩,⟨(R u124 Z2985 124),(R (R Z7357 u16 16) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,(R Z5122 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2324 109),(R Z5859 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨(R Z326 u23 23),(R (R Z4761 u72 72) u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1770,Z5263,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z6907 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3608⟩,⟨⟨Z581,(R Z4884 u72 72),Z581,Z581⟩,⟨Z1979,(R (R Z5439 u86 86) u120 120),Z1979,Z1979⟩,⟨Z2777,Z7246,Z2777,Z2777⟩,Z3823⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5010,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5645,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3105,(R Z7390 u16 16),Z3105,Z3105⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4604,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123),(R Z5164 u78 78),(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2356 109),(R (R Z6260 u16 16) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3397⟩,⟨⟨(R u1 Z414 1),(R Z4783 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1818 107),Z5298,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6937 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3663⟩,⟨⟨(R Z617 u92 92),(R (R Z4906 u78 78) u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z2006,(R Z5480 u86 86),Z2006,Z2006⟩,⟨Z2843,(R Z7293 u16 16),Z2843,Z2843⟩,Z3868⟩,⟨⟨Z999,Z5040,Z999,Z999⟩,⟨(R u43 Z2213 43),Z5741,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3179 u64 64),(R Z7456 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4680 u120 120),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1500,(R (R Z5183 u78 78) u120 120),Z1500,Z1500⟩,⟨(R Z2456 u64 64),(R Z6730 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3462⟩,⟨⟨Z476,(R (R (R Z4809 u72 72) u86 86) u120 120),Z476,Z476⟩,⟨Z1875,(R (R Z5322 u84 84) u86 86),Z1875,Z1875⟩,⟨Z2651,(R Z7037 u16 16),Z2651,Z2651⟩,Z3710⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4932,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2053,(R (R Z5499 u86 86) u120 120),Z2053,Z2053⟩,⟨Z2952,(R (R Z7319 u16 16) u64 64),Z2952,Z2952⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R Z5065 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2242,(R Z5803 u120 120),Z2242,Z2242⟩,⟨Z3208,(R Z7695 u92 92),Z3208,Z3208⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4354 u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1293 91),(R (R Z5094 u78 78) u86 86),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2309 45),Z5837,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7783 u30 30),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z268,(R Z4744 u72 72),Z268,Z268⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5236,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6805 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3522⟩,⟨⟨(R u43 Z530 43),(R Z4870 u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1950,(R Z5403 u84 84),Z1950,Z1950⟩,⟨Z2731,(R (R Z7187 u16 16) u64 64),Z2731,Z2731⟩,Z3789⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4983,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2080,(R Z5628 u120 120),Z2080,Z2080⟩,⟨Z2989,(R (R (R Z7362 u16 16) u30 30) u95 95),Z2989,Z2989⟩,(R Z4061 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1340,(R Z5139 u78 78),Z1340,Z1340⟩,⟨(R u109 Z2328 109),Z5868,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R u87 Z346 87),(R (R Z4766 u72 72) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1775,Z5279,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z6917 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨(R Z590 u16 16),(R Z4889 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1984,(R Z5456 u86 86),Z1984,Z1984⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7253 u92 92),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3829⟩,⟨⟨Z936,Z5023,Z936,Z936⟩,⟨Z2176,Z5652,Z2176,Z2176⟩,⟨(R u45 Z3121 45),(R Z7402 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R (R Z4129 u78 78) u86 86)⟩⟩,⟨⟨⟨Z158,Z4624,Z158,Z158⟩,⟨(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R Z5168 u78 78) u120 120),(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R (R u91 Z1412 91) u95 95) u123 123)⟩,⟨(R u109 Z2361 109),Z6336,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3418⟩,⟨⟨(R u65 Z440 65),(R (R Z4791 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1833,(R Z5303 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z7002 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨(R u45 Z627 45),(R Z4914 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z2021,(R (R Z5484 u86 86) u120 120),Z2021,Z2021⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7298 u16 16) u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3876⟩,⟨⟨Z1009,Z5046,Z1009,Z1009⟩,⟨(R u43 Z2223 43),Z5746,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3183 u30 30),(R Z7488 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4694 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1515 u95 95),(R (R Z5189 u78 78) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6761,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z489,(R Z4830 u72 72),Z489,Z489⟩,⟨Z1882,(R Z5341 u84 84),Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R (R Z7059 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3733⟩,⟨⟨(R Z746 u16 16),(R (R Z4937 u84 84) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2057,(R (R Z5505 u86 86) u120 120),Z2057,Z2057⟩,⟨Z2965,(R Z7325 u16 16),Z2965,Z2965⟩,(R Z4000 u72 72)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5069 u78 78) u120 120),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2247 43),(R Z5812 u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R (R Z7704 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4256 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4325 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1190 87),(R (R Z5077 u78 78) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5821,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3258 u123 123),(R (R Z7735 u30 30) u92 92),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4714 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1558 96),(R Z5206 u84 84),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2484,(R (R Z6769 u16 16) u92 92),Z2484,Z2484⟩,Z3496⟩,⟨⟨(R Z506 u78 78),(R Z4837 u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1889,(R Z5365 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z7162 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3758⟩,⟨⟨(R Z773 u95 95),(R Z4955 u86 86),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z2062,Z5602,Z2062,Z2062⟩,⟨(R u124 Z2973 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4368 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1311,(R (R Z5100 u78 78) u86 86),Z1311,Z1311⟩,⟨(R u109 Z2314 109),(R Z5843 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R Z7795 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4750 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1731,Z5242,Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R Z6862 u64 64) u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3581⟩,⟨⟨(R u107 Z551 107),(R Z4876 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1964,(R Z5411 u84 84),Z1964,Z1964⟩,⟨Z2746,(R Z7201 u64 64),Z2746,Z2746⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4989,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5634 u120 120),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u124 Z3089 124),(R (R Z7367 u16 16) u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4080⟩⟩,⟨⟨⟨Z87,Z4532,Z87,Z87⟩,⟨Z1351,(R (R Z5144 u78 78) u120 120),Z1351,Z1351⟩,⟨(R u45 Z2333 45),Z6160,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3382⟩,⟨⟨Z366,(R Z4775 u72 72),Z366,Z366⟩,⟨Z1782,(R Z5288 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨Z602,(R Z4896 u72 72),Z602,Z602⟩,⟨Z1991,(R Z5462 u86 86),Z1991,Z1991⟩,⟨Z2795,(R Z7263 u30 30),Z2795,Z2795⟩,Z3843⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5030,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2202,(R Z5728 u120 120),Z2202,Z2202⟩,⟨(R u109 Z3143 109),Z7442,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z164,Z4648,Z164,Z164⟩,⟨Z1477,(R (R Z5174 u78 78) u120 120),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6599 u30 30) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3451⟩,⟨⟨Z466,(R (R Z4797 u72 72) u84 84),Z466,Z466⟩,⟨Z1856,Z5312,Z1856,Z1856⟩,⟨Z2628,(R (R Z7015 u64 64) u95 95),Z2628,Z2628⟩,Z3683⟩,⟨⟨(R u109 Z660 109),(R Z4922 u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2046,(R (R Z5490 u86 86) u120 120),Z2046,Z2046⟩,⟨Z2893,(R Z7305 u16 16),Z2893,Z2893⟩,Z3881⟩,⟨⟨(R u87 Z1082 87),(R Z5053 u120 120),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z2230 107),Z5790,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3195,Z7586,Z3195,Z3195⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4344 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1275 u27 27),(R (R Z5083 u78 78) u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2275 107),Z5826,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3263 u95 95) u123 123),(R (R (R Z7740 u30 30) u64 64) u92 92),(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩⟩,⟨⟨Z249,(R Z4734 u72 72),Z249,Z249⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R Z5214 u86 86),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u49 Z2496 49),(R Z6775 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3503⟩,⟨⟨(R Z510 u78 78),(R Z4853 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1913,(R Z5385 u84 84),Z1913,Z1913⟩,⟨(R u113 Z2712 113),(R Z7177 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩,⟨⟨(R u96 Z809 96),(R Z4960 u86 86),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z2066,Z5607,Z2066,Z2066⟩,⟨Z2979,(R (R Z7352 u16 16) u64 64),Z2979,Z2979⟩,(R (R Z4034 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4428,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R Z5119 u78 78),Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,(R Z7850 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z307,(R (R Z4755 u72 72) u78 78),Z307,Z307⟩,⟨Z1755,Z5259,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6900 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4881 u72 72),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1968,(R Z5436 u86 86),Z1968,Z1968⟩,⟨Z2754,(R Z7226 u64 64),Z2754,Z2754⟩,Z3816⟩,⟨⟨Z907,Z5006,Z907,Z907⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5641,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R (R Z7382 u16 16) u64 64),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4552,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1355 u92 92),(R Z5159 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6236 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3392⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4779 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u43 Z1801 43),Z5293,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R Z6929 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3658⟩,⟨⟨(R Z614 u92 92),(R Z4903 u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1995,(R Z5476 u86 86),Z1995,Z1995⟩,⟨(R u87 Z2833 87),(R Z7289 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3854⟩,⟨⟨Z993,Z5035,Z993,Z993⟩,⟨Z2206,Z5736,Z2206,Z2206⟩,⟨(R u109 Z3151 109),(R (R Z7452 u64 64) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4672,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1497,(R (R Z5179 u78 78) u120 120),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6714,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3456⟩,⟨⟨Z472,(R (R Z4805 u72 72) u86 86),Z472,Z472⟩,⟨Z1869,(R (R Z5319 u84 84) u86 86),Z1869,Z1869⟩,⟨Z2647,(R Z7030 u64 64),Z2647,Z2647⟩,Z3691⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4929,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2050,(R (R Z5495 u86 86) u120 120),Z2050,Z2050⟩,⟨(R u113 Z2937 113),(R Z7315 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3886⟩,⟨⟨Z1102,(R Z5060 u78 78),Z1102,Z1102⟩,⟨(R u107 Z2237 107),Z5795,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3205,(R (R Z7604 u30 30) u64 64),Z3205,Z3205⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4350 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1283 91),(R (R Z5089 u78 78) u86 86),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 Z2299 45),Z5831,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7774 u30 30) u95 95),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z262,(R Z4740 u72 72),Z262,Z262⟩,⟨(R u96 (R u88 Z1671 88) 96),(R (R Z5218 u86 86) u120 120),(R u96 (R u88 Z1671 88) 96),(R u96 (R u88 Z1671 88) 96)⟩,⟨(R u113 Z2507 113),(R Z6784 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨(R u43 Z519 43),(R Z4858 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u109 Z1930 109),(R (R Z5393 u84 84) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7184 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4965 u86 86),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z2072,Z5623,Z2072,Z2072⟩,⟨(R u124 Z2986 124),(R (R Z7358 u16 16) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1332 u30 30),(R (R Z5123 u78 78) u120 120),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2325 109),Z5862,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R u87 Z340 87),(R (R Z4762 u72 72) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1771,(R Z5264 u120 120),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6911,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3609⟩,⟨⟨(R Z586 u16 16),(R (R Z4885 u72 72) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1981,(R Z5441 u86 86),Z1981,Z1981⟩,⟨(R Z2781 u120 120),(R Z7247 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3825⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5011,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5646,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3108 45),(R (R Z7394 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123),(R Z5165 u78 78),(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2357 109),(R Z6288 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3399⟩,⟨⟨Z429,(R (R (R Z4784 u72 72) u84 84) u86 86),Z429,Z429⟩,⟨(R u107 Z1819 107),(R Z5299 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6962 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3668⟩,⟨⟨Z618,(R Z4908 u78 78),Z618,Z618⟩,⟨Z2017,(R Z5481 u86 86),Z2017,Z2017⟩,⟨Z2846,(R Z7294 u16 16),Z2846,Z2846⟩,Z3873⟩,⟨⟨Z1003,Z5042,Z1003,Z1003⟩,⟨(R u43 Z2214 43),Z5742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7457 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1509,(R Z5185 u78 78),Z1509,Z1509⟩,⟨(R Z2457 u16 16),Z6745,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3463⟩,⟨⟨Z477,(R (R Z4811 u72 72) u86 86),Z477,Z477⟩,⟨Z1876,(R (R (R Z5323 u84 84) u86 86) u120 120),Z1876,Z1876⟩,⟨(R Z2652 u60 60),Z7050,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3712⟩,⟨⟨(R Z696 u30 30),(R Z4933 u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2054,(R Z5501 u86 86),Z2054,Z2054⟩,⟨Z2953,(R Z7321 u16 16),Z2953,Z2953⟩,(R Z3984 u72 72)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z5066 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u43 Z2243 43),Z5805,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3209,(R (R Z7696 u64 64) u92 92),Z3209,Z3209⟩,(R (R Z4253 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4356 u86 86) u120 120),Z35,Z35⟩,⟨Z1305,(R (R Z5095 u78 78) u86 86),Z1305,Z1305⟩,⟨(R u45 Z2310 45),Z5838,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u96 Z3306 96),(R (R Z7786 u30 30) u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z269,(R Z4745 u72 72),Z269,Z269⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5238,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3524⟩,⟨⟨(R u107 Z542 107),(R Z4871 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1955,(R (R Z5404 u84 84) u120 120),Z1955,Z1955⟩,⟨Z2734,Z7191,Z2734,Z2734⟩,Z3792⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4984,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2086,Z5630,Z2086,Z2086⟩,⟨Z2991,(R (R Z7363 u16 16) u30 30),Z2991,Z2991⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4520,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5140 u78 78),Z1341,Z1341⟩,⟨Z2329,(R Z5871 u120 120),Z2329,Z2329⟩,Z3372⟩,⟨⟨(R Z348 u72 72),(R (R Z4767 u72 72) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1777,(R Z5281 u120 120),Z1777,Z1777⟩,⟨(R u113 Z2550 113),(R Z6918 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩,⟨⟨(R Z591 u16 16),(R (R Z4890 u72 72) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1985,(R Z5457 u86 86),Z1985,Z1985⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7254 u92 92),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3830⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5025 u120 120),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2177,Z5719,Z2177,Z2177⟩,⟨(R u109 Z3134 109),(R Z7410 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R (R Z4131 u78 78) u86 86)⟩⟩,⟨⟨⟨Z159,Z4626,Z159,Z159⟩,⟨Z1427,(R Z5170 u78 78),Z1427,Z1427⟩,⟨(R u109 Z2363 109),(R Z6348 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3432⟩,⟨⟨(R u65 Z446 65),(R (R Z4792 u72 72) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7003 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩,⟨⟨(R u45 Z628 45),(R Z4915 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2022,(R Z5486 u86 86),Z2022,Z2022⟩,⟨(R Z2863 u24 24),(R Z7300 u16 16),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3877⟩,⟨⟨(R Z1012 u24 24),(R Z5047 u120 120),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u43 Z2224 43),(R Z5748 u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7522 u30 30) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4696 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1516 u95 95),(R Z5192 u78 78),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨Z2476,(R Z6763 u64 64),Z2476,Z2476⟩,Z3488⟩,⟨⟨Z495,(R Z4832 u72 72),Z495,Z495⟩,⟨Z1884,(R Z5344 u84 84),Z1884,Z1884⟩,⟨(R u124 Z2668 124),(R Z7065 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3735⟩,⟨⟨(R Z747 u16 16),(R Z4939 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2058,(R Z5508 u86 86),Z2058,Z2058⟩,⟨(R Z2968 u60 60),(R Z7327 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z5071 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2249 43),(R Z5813 u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),Z7728,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4280 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29401 ok29401)
