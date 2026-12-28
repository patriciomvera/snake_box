import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32153 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197931) (lf 3589) (lf 3589)) (node (lf 31587130027) (lf 26885001246) (lf 31587130027) (lf 31587130027)) (node (lf 52792967) (lf 12250336224264) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 16241447172144) (lf 61197991) (lf 61197991))) (node (node (lf 13766483841668) (lf 209251) (lf 13766483841668) (lf 13766483841668)) (node (lf 16378903745702) (lf 30110433326) (lf 16378903745702) (lf 16378903745702)) (node (lf 58038981) (lf 19075201038) (lf 58038981) (lf 58038981)) (node (lf 17074789935) (lf 34393324604) (lf 17074789935) (lf 17074789935))) (node (node (lf 48049811) (lf 34132786206) (lf 48049811) (lf 48049811)) (node (lf 10844766130430996) (lf 32271032416) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 8600134121530564) (lf 6486041118662692) (lf 8600134121530564) (lf 8600134121530564)) (lf 32407659185)) (node (node (lf 24607806119) (lf 8947708622027800) (lf 24607806119) (lf 24607806119)) (node (lf 8740697647) (lf 31193878588) (lf 8740697647) (lf 8740697647)) (node (lf 59095757) (lf 14315952306214) (lf 59095757) (lf 59095757)) (lf 6886012574028586078))) (node (node (node (lf 18098693) (lf 220471) (lf 18098693) (lf 18098693)) (node (lf 14645746219) (lf 7049403930012712) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877872708) (lf 14311925775368) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407669417) (lf 8601365677923376) (lf 32407669417) (lf 32407669417))) (node (node (lf 105093) (lf 209263) (lf 105093) (lf 105093)) (node (lf 10703754299202600) (lf 8458842287417398) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 32132404879) (lf 9018489146722324) (lf 32132404879) (lf 32132404879)) (node (lf 34288291535) (lf 16386939738172) (lf 34288291535) (lf 34288291535))) (node (node (lf 29173822089) (lf 88108) (lf 29173822089) (lf 29173822089)) (node (lf 33199842983) (lf 17622152314888) (lf 33199842983) (lf 33199842983)) (node (lf 126675) (lf 7331015810904100) (lf 126675) (lf 126675)) (lf 125557)) (node (node (lf 14103629349) (lf 27420301336) (lf 14103629349) (lf 14103629349)) (node (lf 17062194735) (lf 17623916806252) (lf 17062194735) (lf 17062194735)) (node (lf 9022690991124688) (lf 8174891796815914) (lf 9022690991124688) (lf 9022690991124688)) (lf 17347428929))) (node (node (node (lf 18616839) (lf 209221) (lf 18616839) (lf 18616839)) (node (lf 89647) (lf 27692932136) (lf 89647) (lf 89647)) (node (lf 31327621769) (lf 9023435338471432) (lf 31327621769) (lf 31327621769)) (node (lf 62248651) (lf 8601228507404338) (lf 62248651) (lf 62248651))) (node (node (lf 11978432910470) (lf 201607) (lf 11978432910470) (lf 11978432910470)) (node (lf 16518490708136) (lf 8952248670928954) (lf 16518490708136) (lf 16518490708136)) (node (lf 15192072777) (lf 8316176089247764) (lf 15192072777) (lf 15192072777)) (node (lf 17343766097) (lf 8601235755161704) (lf 17343766097) (lf 17343766097))) (node (node (lf 79509) (lf 26892341306) (lf 79509) (lf 79509)) (node (lf 17068585) (lf 16247770109988) (lf 17068585) (lf 17068585)) (node (lf 45641) (lf 17614231338020) (lf 45641) (lf 45641)) (lf 33353271)) (node (node (lf 14107824649) (lf 8455815409192990) (lf 14107824649) (lf 14107824649)) (node (lf 17070649) (lf 5851894024521736) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 14316489177130) (lf 117349) (lf 117349)) (lf 201987))) (node (node (node (lf 9291426234108932) (lf 221525) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14910510607) (lf 6556823522405422) (lf 14910510607) (lf 14910510607)) (node (lf 16108059989642) (lf 6485625849009166) (lf 16108059989642) (lf 16108059989642)) (node (lf 32408721101) (lf 8177092699136056) (lf 32408721101) (lf 32408721101))) (node (node (lf 40184467) (lf 27688737816) (lf 40184467) (lf 40184467)) (node (lf 16016933) (lf 34141699136) (lf 16016933) (lf 16016933)) (node (lf 16522794081480) (lf 11429461117988) (lf 16522794081480) (lf 16522794081480)) (lf 34557255405)) (node (node (lf 84517) (lf 27702369356) (lf 84517) (lf 84517)) (node (lf 8471209515) (lf 29976721456) (lf 8471209515) (lf 8471209515)) (node (lf 128733) (lf 11704606938150) (lf 128733) (lf 128733)) (lf 13237448400220216)) (node (node (lf 31317117577) (lf 7893827524258846) (lf 31317117577) (lf 31317117577)) (node (lf 11406618723912196) (lf 8174200038640648) (lf 11406618723912196) (lf 11406618723912196)) (node (lf 62245541) (lf 8601227433662506) (lf 62245541) (lf 62245541)) (lf 211225)))) (node (node (node (node (lf 69253) (lf 208171) (lf 69253) (lf 69253)) (node (lf 31590276779) (lf 8951420279105566) (lf 31590276779) (lf 31590276779)) (node (lf 15833181032070) (lf 7331012052807688) (lf 15833181032070) (lf 15833181032070)) (node (lf 60657319) (lf 13492657617968) (lf 60657319) (lf 60657319))) (node (node (lf 73355) (lf 207209) (lf 73355) (lf 73355)) (node (lf 16378768215182) (lf 6768205708162102) (lf 16378768215182) (lf 16378768215182)) (node (lf 106063) (lf 16374323247118) (lf 106063) (lf 106063)) (node (lf 6597710796860988462) (lf 16381571008572) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 6414433838244998) (lf 26887622696) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470687271) (lf 15346490689544) (lf 8470687271) (lf 8470687271)) (node (lf 8600133718083732) (lf 8174890991509540) (lf 8600133718083732) (lf 8600133718083732)) (lf 8495820645179568)) (node (node (lf 24607805063) (lf 7259545943953432) (lf 24607805063) (lf 24607805063)) (node (lf 8740695583) (lf 31703744060) (lf 8740695583) (lf 8740695583)) (node (lf 113357) (lf 17614499772454) (lf 113357) (lf 113357)) (lf 34560931575))) (node (node (node (lf 43324037) (lf 197951) (lf 43324037) (lf 43324037)) (node (lf 14645746213) (lf 6768203829113896) (lf 14645746213) (lf 14645746213)) (node (lf 28104298181) (lf 8316999112361992) (lf 28104298181) (lf 28104298181)) (node (lf 16524007557288) (lf 23907039282) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 10615537167) (lf 218023) (lf 10615537167) (lf 10615537167)) (node (lf 32392961709) (lf 32260022326) (lf 32392961709) (lf 32392961709)) (node (lf 8389164252630158) (lf 11702191019028) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324476590) (lf 17624163474492) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14868143221896) (lf 27694505006) (lf 14868143221896) (lf 14868143221896)) (node (lf 16929735396502) (lf 28357195790) (lf 16929735396502) (lf 16929735396502)) (node (lf 114327) (lf 8597653215539236) (lf 114327) (lf 114327)) (lf 59989)) (node (node (lf 7661178377) (lf 28494047256) (lf 7661178377) (lf 7661178377)) (node (lf 5733016363415923758) (lf 5991119685426184) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 17622443339984) (lf 12254899627050) (lf 17622443339984) (lf 17622443339984)) (lf 17343758913))) (node (node (node (lf 37556871) (lf 216393) (lf 37556871) (lf 37556871)) (node (lf 14911036971) (lf 32256352296) (lf 14911036971) (lf 14911036971)) (node (lf 8177095005538440) (lf 6203738553337870) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 14318368225336) (lf 62772907) (lf 62772907))) (node (node (lf 14179607584390) (lf 213375) (lf 14179607584390) (lf 14179607584390)) (node (lf 25146779283) (lf 26893914176) (lf 25146779283) (lf 25146779283)) (node (lf 30253883085) (lf 14313536387092) (lf 30253883085) (lf 30253883085)) (lf 15195230801)) (node (node (lf 16530967) (lf 27430787136) (lf 16530967) (lf 16530967)) (node (lf 24878338713) (lf 15348109172774) (lf 24878338713) (lf 24878338713)) (node (lf 56994457) (lf 9021514951204900) (lf 56994457) (lf 56994457)) (lf 66973367)) (node (node (lf 31317118629) (lf 23126890526) (lf 31317118629) (lf 31317118629)) (node (lf 33849913) (lf 11288263542792) (lf 33849913) (lf 33849913)) (node (lf 30726757) (lf 16790399776810) (lf 30726757) (lf 30726757)) (lf 198921))) (node (node (node (lf 9293627408781830) (lf 217431) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 14914706959) (lf 6768204634420270) (lf 14914706959) (lf 14914706959)) (node (lf 11688643994620996) (lf 8315213211259918) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 16524545476812) (lf 8600954434801720) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 28628560517) (lf 22590017566) (lf 28628560517) (lf 28628560517)) (node (lf 30696997) (lf 28506630216) (lf 30696997) (lf 30696997)) (node (lf 109267) (lf 8385310030842916) (lf 109267) (lf 109267)) (lf 32409244337)) (node (node (lf 23129574020) (lf 34144844876) (lf 23129574020) (lf 23129574020)) (node (lf 33737762475) (lf 16246162642992) (lf 33737762475) (lf 33737762475)) (node (lf 108235) (lf 7330466323521574) (lf 108235) (lf 108235)) (lf 33355379)) (node (node (lf 31321313929) (lf 6768202486936606) (lf 31321313929) (lf 31321313929)) (node (lf 30789702341) (lf 11700580406280) (lf 30789702341) (lf 30789702341)) (node (lf 8601235784829092) (lf 8315767530480688) (lf 8601235784829092) (lf 8601235784829092)) (lf 205089)))) (node (node (node (node (lf 75399) (lf 203057) (lf 75399) (lf 75399)) (node (lf 16105367230090) (lf 34132786206) (lf 16105367230090) (lf 16105367230090)) (node (lf 14114132551) (lf 18269894664) (lf 14114132551) (lf 14114132551)) (node (lf 29676073) (lf 8177091625394224) (lf 29676073) (lf 29676073))) (node (node (lf 40705675) (lf 203117) (lf 40705675) (lf 40705675)) (node (lf 8737020457) (lf 8949636793922614) (lf 8737020457) (lf 8737020457)) (node (lf 6020685853485732878) (lf 8317824551395342) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409245359) (lf 16245742149692) (lf 32409245359) (lf 32409245359))) (node (node (lf 7656974857) (lf 32256352296) (lf 7656974857) (lf 7656974857)) (node (lf 15988452903) (lf 29966235656) (lf 15988452903) (lf 15988452903)) (node (lf 60999) (lf 9019315927932964) (lf 60999) (lf 60999)) (lf 124531)) (node (node (lf 15829952975015) (lf 23393754136) (lf 15829952975015) (lf 15829952975015)) (node (lf 17062723103) (lf 34393335356) (lf 17062723103) (lf 17062723103)) (node (lf 48671) (lf 8319477040074790) (lf 48671) (lf 48671)) (lf 17626477227230))) (node (node (node (lf 100997) (lf 209815) (lf 100997) (lf 100997)) (node (lf 45438629) (lf 25813876776) (lf 45438629) (lf 45438629)) (node (lf 31325523593) (lf 8599298724896776) (lf 31325523593) (lf 31325523593)) (node (lf 16524007018664) (lf 16241715607602) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 9505146765057542) (lf 211321) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 25950509737) (lf 25818595386) (lf 25950509737) (lf 25950509737)) (node (lf 13040393805) (lf 12114508406804) (lf 13040393805) (lf 13040393805)) (node (lf 123505) (lf 16248963387454) (lf 123505) (lf 123505))) (node (node (lf 79507) (lf 34136980526) (lf 79507) (lf 79507)) (node (lf 14970393) (lf 14523474927652) (lf 14970393) (lf 14970393)) (node (lf 8670640303869078) (lf 14315683870756) (lf 8670640303869078) (lf 8670640303869078)) (lf 32946899156)) (node (node (lf 6587435529) (lf 6133646834028574) (lf 6587435529) (lf 6587435529)) (node (lf 17071677) (lf 7328125834763272) (lf 17071677) (lf 17071677)) (node (lf 24342023425124) (lf 6908804147998762) (lf 24342023425124) (lf 24342023425124)) (lf 34557248193))) (node (node (node (lf 39657095) (lf 210255) (lf 39657095) (lf 39657095)) (node (lf 8468585999) (lf 7189592200469548) (lf 8468585999) (lf 8468585999)) (node (lf 20748875) (lf 8174063404992526) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 16792278825016) (lf 121453) (lf 121453))) (node (node (lf 47000211) (lf 221567) (lf 47000211) (lf 47000211)) (node (lf 32529542323) (lf 27699223616) (lf 32529542323) (lf 32529542323)) (node (lf 32405562063) (lf 16787446986772) (lf 32405562063) (lf 32405562063)) (lf 17343763025)) (node (node (lf 29838095502) (lf 98368) (lf 29838095502) (lf 29838095502)) (node (lf 25818393752) (lf 17622160179238) (lf 25818393752) (lf 25818393752)) (node (lf 48733) (lf 9023164218658852) (lf 48733) (lf 48733)) (lf 31248953)) (node (node (lf 24874667657) (lf 6767377853209630) (lf 24874667657) (lf 24874667657)) (node (lf 50688176) (lf 8314800089090056) (lf 50688176) (lf 50688176)) (node (lf 30722597) (lf 15965762911274) (lf 30722597) (lf 30722597)) (lf 206089))) (node (node (node (lf 27022135943) (lf 211297) (lf 27022135943) (lf 27022135943)) (node (lf 23802498703) (lf 7050091930091566) (lf 23802498703) (lf 23802498703)) (node (lf 31863445189) (lf 12113702576142) (lf 31863445189) (lf 31863445189)) (node (lf 16317982808236) (lf 9023441780922424) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 8139287) (lf 25811255326) (lf 8139287) (lf 8139287)) (node (lf 30702137) (lf 30118297676) (lf 30702137) (lf 30702137)) (node (lf 15725791765) (lf 11704338502692) (lf 15725791765) (lf 15725791765)) (lf 34557254377)) (node (node (lf 30646815364) (lf 108628) (lf 30646815364) (lf 30646815364)) (node (lf 33603540122) (lf 16791473536562) (lf 33603540122) (lf 33603540122)) (node (lf 104091) (lf 12666679619622) (lf 104091) (lf 104091)) (lf 66975419)) (node (node (lf 8175441434724488) (lf 8949633572697118) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 14595962014340) (lf 8315212405953544) (lf 14595962014340) (lf 14595962014340)) (node (lf 27577927) (lf 7331017421516848) (lf 27577927) (lf 27577927)) (lf 207141)))) (node (node (node (node (lf 5509637) (lf 210231) (lf 5509637) (lf 5509637)) (node (lf 8200149547) (lf 23397948456) (lf 8200149547) (lf 8200149547)) (node (lf 14116229701) (lf 16236078462984) (lf 14116229701) (lf 14116229701)) (node (lf 32407670473) (lf 8600953361059888) (lf 32407670473) (lf 32407670473))) (node (node (lf 53302923) (lf 201071) (lf 53302923) (lf 53302923)) (node (lf 10700453750265896) (lf 26891292726) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 32132931271) (lf 6274108103346196) (lf 32132931271) (lf 32132931271)) (node (lf 34288819919) (lf 16248963387452) (lf 34288819919) (lf 34288819919))) (node (node (lf 24870465173) (lf 26888671276) (lf 24870465173) (lf 24870465173)) (node (lf 24878343831) (lf 15972884860936) (lf 24878343831) (lf 24878343831)) (node (lf 111303) (lf 8597240898675748) (lf 111303) (lf 111303)) (lf 64349875)) (node (node (lf 86569) (lf 7050088977301528) (lf 86569) (lf 86569)) (node (lf 8471207455) (lf 16795923703876) (lf 8471207455) (lf 8471207455)) (node (lf 114335) (lf 8601226896791590) (lf 114335) (lf 114335)) (lf 131713))) (node (node (node (lf 69127) (lf 198981) (lf 69127) (lf 69127)) (node (lf 31856089765) (lf 8950596987555880) (lf 31856089765) (lf 31856089765)) (node (lf 29178038921) (lf 8600947992350728) (lf 29178038921) (lf 29178038921)) (node (lf 29152811) (lf 15966836653106) (lf 29152811) (lf 29152811))) (node (node (lf 27829018251) (lf 217465) (lf 27829018251) (lf 27829018251)) (node (lf 13217941772456) (lf 27429214266) (lf 13217941772456) (lf 13217941772456)) (node (lf 15192072783) (lf 12251946837012) (lf 15192072783) (lf 15192072783)) (node (lf 15195757105) (lf 8601230923323460) (lf 15195757105) (lf 15195757105))) (node (node (lf 41760395) (lf 32260022326) (lf 41760395) (lf 41760395)) (node (lf 14970393) (lf 29973576740) (lf 14970393) (lf 14970393)) (node (lf 45653) (lf 16789594470436) (lf 45653) (lf 45653)) (lf 65143)) (node (node (lf 14103628297) (lf 7189178004557854) (lf 14103628297) (lf 14103628297)) (node (lf 17331158585) (lf 5991532002289672) (lf 17331158585) (lf 17331158585)) (node (lf 120551) (lf 8386547786739754) (lf 120551) (lf 120551)) (lf 17695059853504))) (node (node (node (lf 52252295) (lf 206161) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 26888671276) (lf 6319525391) (lf 6319525391)) (node (lf 61709003) (lf 6203875992292366) (lf 61709003) (lf 61709003)) (node (lf 12814822679300140) (lf 16792278826040) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 76309) (lf 25004373016) (lf 76309) (lf 76309)) (node (lf 16020019) (lf 30115151936) (lf 16020019) (lf 16020019)) (node (lf 32405562057) (lf 5992772710976548) (lf 32405562057) (lf 32405562057)) (lf 6633810031209914416)) (node (node (lf 25443865) (lf 30117249096) (lf 25443865) (lf 25443865)) (node (lf 95803) (lf 29975148586) (lf 95803) (lf 95803)) (node (lf 63051) (lf 9023576535522340) (lf 63051) (lf 63051)) (lf 33870393)) (node (node (lf 23800924809) (lf 8948808938970142) (lf 23800924809) (lf 23800924809)) (node (lf 34410426544) (lf 6203875186985992) (lf 34410426544) (lf 34410426544)) (node (lf 61196997) (lf 8319477576945706) (lf 61196997) (lf 61196997)) (lf 203023))) (node (node (node (lf 11565309168772) (lf 220075) (lf 11565309168772) (lf 11565309168772)) (node (lf 32123999911) (lf 8950597792862254) (lf 32123999911) (lf 32123999911)) (node (lf 54893253) (lf 12663458394126) (lf 54893253) (lf 54893253)) (node (lf 17075330607) (lf 31165807676) (lf 17075330607) (lf 17075330607))) (node (node (lf 41759383) (lf 28495620126) (lf 41759383) (lf 41759383)) (node (lf 16009749) (lf 30120394836) (lf 16009749) (lf 16009749)) (node (lf 6128982939130169364) (lf 8315216164049956) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 34557254321)) (node (node (lf 10351222040580135) (lf 122992) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 16021037) (lf 58489916) (lf 16021037) (lf 16021037)) (node (lf 25475669) (lf 8316178505166886) (lf 25475669) (lf 25475669)) (lf 130687)) (node (node (lf 10492234943715371) (lf 8950045889560606) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 101959) (lf 12112897269768) (lf 101959) (lf 101959)) (node (lf 27037223) (lf 23638603824) (lf 27037223) (lf 27037223)) (lf 202023))))) (node (node (node (node (node (lf 5637) (lf 199979) (lf 5637) (lf 5637)) (node (lf 25144153739) (lf 8950595645378590) (lf 25144153739) (lf 25144153739)) (node (lf 60661447) (lf 7330599735944200) (lf 60661447) (lf 60661447)) (node (lf 62770887) (lf 16378886649904) (lf 62770887) (lf 62770887))) (node (node (lf 71179) (lf 199017) (lf 71179) (lf 71179)) (node (lf 8385998717799566) (lf 8952247060316206) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 62233285) (lf 13488094214158) (lf 62233285) (lf 62233285)) (node (lf 6597710796861000782) (lf 14319978842172) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 41758343) (lf 23129511976) (lf 41758343) (lf 41758343)) (node (lf 10844765591980052) (lf 8953353282838624) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 7755433910044820) (lf 12116655366180) (lf 7755433910044820) (lf 7755433910044820)) (lf 34557239985)) (node (node (lf 23532490375) (lf 6415121007530008) (lf 23532490375) (lf 23532490375)) (node (lf 8740697631) (lf 31197024316) (lf 8740697631) (lf 8740697631)) (node (lf 115421) (lf 15965226039334) (lf 115421) (lf 115421)) (lf 6886012574028577854))) (node (node (node (lf 18106885) (lf 212283) (lf 18106885) (lf 18106885)) (node (lf 8200149541) (lf 7260510164118568) (lf 8200149541) (lf 8200149541)) (node (lf 5911824443228325896) (lf 16236078464008) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31332864681) (lf 12668290232370) (lf 31332864681) (lf 31332864681))) (node (node (lf 105133) (lf 211313) (lf 105133) (lf 105133)) (node (lf 10703754299201576) (lf 28501911606) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 8389164252632262) (lf 11427313110036) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291503) (lf 16799258171452) (lf 34288291503) (lf 34288291503))) (node (node (lf 12664958429320) (lf 24473267246) (lf 12664958429320) (lf 12664958429320)) (node (lf 12668992310422) (lf 14519711049742) (lf 12668992310422) (lf 12668992310422)) (node (lf 108183) (lf 8175440747327524) (lf 108183) (lf 108183)) (lf 30729813)) (node (node (lf 7663276583) (lf 8950869717981208) (lf 7663276583) (lf 7663276583)) (node (lf 17062194719) (lf 17623919951980) (lf 17062194719) (lf 17062194719)) (node (lf 15491736383696) (lf 8315629286219818) (lf 15491736383696) (lf 15491736383696)) (lf 33874529))) (node (node (node (lf 10231303) (lf 211273) (lf 10231303) (lf 10231303)) (node (lf 6589011495) (lf 8951009304419368) (lf 6589011495) (lf 6589011495)) (node (lf 31329718921) (lf 6202639041701902) (lf 31329718921) (lf 31329718921)) (node (lf 62248619) (lf 9023990731434034) (lf 62248619) (lf 62248619))) (node (node (lf 14177456166022) (lf 213919) (lf 14177456166022) (lf 14177456166022)) (node (lf 15494707) (lf 32261070906) (lf 15494707) (lf 15494707)) (node (lf 11829656495364168) (lf 8597651068055572) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 17343766065) (lf 9023448223373416) (lf 17343766065) (lf 17343766065))) (node (node (lf 113301) (lf 95290) (lf 113301) (lf 113301)) (node (lf 14963225) (lf 16795915315236) (lf 14963225) (lf 14963225)) (node (lf 45593) (lf 9020690317477924) (lf 45593) (lf 45593)) (lf 66973427)) (node (node (lf 23800925861) (lf 22590017566) (lf 23800925861) (lf 23800925861)) (node (lf 17070641) (lf 5992631513925640) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 15965762910250) (lf 28627557) (lf 28627557)) (lf 203659))) (node (node (node (lf 9293625257364484) (lf 210263) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8468057615) (lf 6767929756511278) (lf 8468057615) (lf 8468057615)) (node (lf 105037) (lf 11701385712654) (lf 105037) (lf 105037)) (node (lf 32408721069) (lf 8317830188539960) (lf 32408721069) (lf 32408721069))) (node (node (lf 55913107) (lf 30104666136) (lf 55913107) (lf 55913107)) (node (lf 16016917) (lf 8458294947518536) (lf 16016917) (lf 16016917)) (node (lf 16522794080456) (lf 7329778860313636) (lf 16522794080456) (lf 16522794080456)) (lf 32409246417)) (node (node (lf 11817509) (lf 30118297676) (lf 11817509) (lf 11817509)) (node (lf 5660817894048293914) (lf 29976722480) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113307) (lf 8596691411293222) (lf 113307) (lf 113307)) (lf 13238135863423032)) (node (node (lf 24876765833) (lf 8456777481874462) (lf 24876765833) (lf 24876765833)) (node (lf 11406619797654020) (lf 8314937528044552) (lf 11406619797654020) (lf 11406619797654020)) (node (lf 64342725) (lf 9023439901874218) (lf 64342725) (lf 64342725)) (lf 218393)))) (node (node (node (node (lf 71301) (lf 212269) (lf 71301) (lf 71301)) (node (lf 12805221734026) (lf 30106239006) (lf 12805221734026) (lf 12805221734026)) (node (lf 102985) (lf 8175436989231112) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 15966568217648) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 79499) (lf 209257) (lf 79499) (lf 79499)) (node (lf 90673) (lf 7471893155181622) (lf 90673) (lf 90673)) (node (lf 14919441935) (lf 17611278546958) (lf 14919441935) (lf 14919441935)) (node (lf 6597710796859939886) (lf 16793889441852) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 78361) (lf 27424495656) (lf 78361) (lf 78361)) (node (lf 7664848407) (lf 15346759126024) (lf 7664848407) (lf 7664848407)) (node (lf 48729) (lf 8315628480913444) (lf 48729) (lf 48729)) (lf 9023792654426288)) (node (node (lf 31052357287) (lf 22588444696) (lf 31052357287) (lf 31052357287)) (node (lf 17062723127) (lf 31733897276) (lf 17062723127) (lf 17062723127)) (node (lf 49759) (lf 16789862906918) (lf 49759) (lf 49759)) (lf 34560931567))) (node (node (node (lf 51712645) (lf 201023) (lf 51712645) (lf 51712645)) (node (lf 10562741395806762) (lf 8949634914874408) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 31325523653) (lf 8177086256685064) (lf 31325523653) (lf 31325523653)) (node (lf 8460291869348008) (lf 13492926052402) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 9502945590383622) (lf 219505) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 25950510761) (lf 8953347645694006) (lf 25950510761) (lf 25950510761)) (node (lf 8389164117101710) (lf 6907839122527252) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8460704723606702) (lf 17624968783932) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14868143220872) (lf 30110433326) (lf 14868143220872) (lf 14868143220872)) (node (lf 16929599868054) (lf 15346766466084) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 9019865683750948) (lf 126663) (lf 126663)) (lf 32946899156)) (node (node (lf 14107824679) (lf 30104666136) (lf 14107824679) (lf 14107824679)) (node (lf 5733016363415919646) (lf 6202225919532040) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 52837) (lf 8315766725174314) (lf 52837) (lf 52837)) (lf 34560926433))) (node (node (node (lf 39654023) (lf 218441) (lf 39654023) (lf 39654023)) (node (lf 8468586023) (lf 8953345766645800) (lf 8468586023) (lf 8468586023)) (node (lf 8177644761352328) (lf 6485213532145678) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 15967641958456) (lf 65918635) (lf 65918635))) (node (node (lf 75283) (lf 215423) (lf 75283) (lf 75283)) (node (lf 32664022707) (lf 8950600208781376) (lf 32664022707) (lf 32664022707)) (node (lf 32401366733) (lf 15962810120212) (lf 32401366733) (lf 32401366733)) (lf 15195230769)) (node (node (lf 16530959) (lf 27699223616) (lf 16530959) (lf 16530959)) (node (lf 25952604825) (lf 28363487270) (lf 25952604825) (lf 25952604825)) (node (lf 59093705) (lf 8319476771639332) (lf 59093705) (lf 59093705)) (lf 64868023)) (node (node (lf 24876765863) (lf 8948671500015646) (lf 24876765863) (lf 24876765863)) (node (lf 33849905) (lf 11288264067080) (lf 33849905) (lf 33849905)) (node (lf 28625477) (lf 17615036643370) (lf 28625477) (lf 28625477)) (lf 200969))) (node (node (node (lf 9293627408781828) (lf 218455) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 23802500775) (lf 7894104549651502) (lf 23802500775) (lf 23802500775)) (node (lf 11688645606021706) (lf 8385581955961870) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 16524545476780) (lf 9023166903013432) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 55913093) (lf 23395327006) (lf 55913093) (lf 55913093)) (node (lf 30696981) (lf 32264740936) (lf 30696981) (lf 30696981)) (node (lf 124627) (lf 9018628733160484) (lf 124627) (lf 124627)) (lf 34557255377)) (node (node (lf 30646816933) (lf 30118821966) (lf 30646816933) (lf 30646816933)) (node (lf 25145463962) (lf 16247773255728) (lf 25145463962) (lf 25145463962)) (node (lf 128723) (lf 8174891259944998) (lf 128723) (lf 128723)) (lf 33355323)) (node (node (lf 6486041818646664) (lf 7894102402167838) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 30791799493) (lf 11700580930568) (lf 30791799493) (lf 30791799493)) (node (lf 118375) (lf 8597242509288496) (lf 118375) (lf 118375)) (lf 198949)))) (node (node (node (node (lf 75403) (lf 207153) (lf 75403) (lf 75403)) (node (lf 16105367754378) (lf 6415535471877160) (lf 16105367754378) (lf 16105367754378)) (node (lf 14112034313) (lf 13487288907784) (lf 14112034313) (lf 14112034313)) (node (lf 15194165801) (lf 8317829114798128) (lf 15194165801) (lf 15194165801))) (node (node (lf 44899979) (lf 207213) (lf 44899979) (lf 44899979)) (node (lf 15179471401) (lf 25817546806) (lf 15179471401) (lf 15179471401)) (node (lf 28105873095) (lf 8600948797657102) (lf 28105873095) (lf 28105873095)) (node (lf 34288819943) (lf 16383181627452) (lf 34288819943) (lf 34288819943))) (node (node (lf 14955017) (lf 86056) (lf 14955017) (lf 14955017)) (node (lf 5588619561984091158) (lf 13487292844040) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 6486178557617188) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6669628066400871474)) (node (node (lf 15828877659782) (lf 24467500056) (lf 15828877659782) (lf 15828877659782)) (node (lf 8471211567) (lf 34415116348) (lf 8471211567) (lf 8471211567)) (node (lf 115423) (lf 8389845784776742) (lf 115423) (lf 115423)) (lf 17626477223134))) (node (node (node (lf 43330181) (lf 215361) (lf 43330181) (lf 43330181)) (node (lf 31855040165) (lf 8950047231737896) (lf 31855040165) (lf 31855040165)) (node (lf 31327621829) (lf 9021511193108488) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 16379155085362) (lf 120427) (lf 120427))) (node (node (lf 4866635143709463558) (lf 213369) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 32392960681) (lf 8950049647657018) (lf 32392960681) (lf 32392960681)) (node (lf 15187877453) (lf 8174888844025876) (lf 15187877453) (lf 15187877453)) (node (lf 15195757161) (lf 16798721298494) (lf 15195757161) (lf 15195757161))) (node (node (lf 79499) (lf 25012237366) (lf 79499) (lf 79499)) (node (lf 29239) (lf 15348108648484) (lf 29239) (lf 29239)) (node (lf 111193) (lf 15964957603876) (lf 111193) (lf 111193)) (lf 32946899156)) (node (node (lf 14105727525) (lf 6555859302240286) (lf 14105727525) (lf 14105727525)) (node (lf 17331158589) (lf 8313288260590600) (lf 17331158589) (lf 17331158589)) (node (lf 118501) (lf 7331016616210474) (lf 118501) (lf 118501)) (lf 34560663776))) (node (node (node (lf 43851399) (lf 215375) (lf 43851399) (lf 43851399)) (node (lf 14914708015) (lf 7471067179277356) (lf 14914708015) (lf 14914708015)) (node (lf 20223499) (lf 8314800894396430) (lf 20223499) (lf 20223499)) (node (lf 14657821229) (lf 17616915691576) (lf 14657821229) (lf 14657821229))) (node (node (lf 47001235) (lf 21246262296) (lf 47001235) (lf 47001235)) (node (lf 32528492178) (lf 8951012525644864) (lf 32528492178) (lf 32528492178)) (node (lf 30253882057) (lf 17612083853332) (lf 30253882057) (lf 30253882057)) (lf 17343762993)) (node (node (lf 29838093454) (lf 34141699136) (lf 29838093454) (lf 29838093454)) (node (lf 24878076056) (lf 15348110221354) (lf 24878076056) (lf 24878076056)) (node (lf 47691) (lf 8390120394250276) (lf 47691) (lf 47691)) (lf 33876585)) (node (node (lf 31321313959) (lf 7048852832017438) (lf 31321313959) (lf 31321313959)) (node (lf 34410426544) (lf 8385168833792008) (lf 34410426544) (lf 34410426544)) (node (lf 26511909) (lf 16240641866794) (lf 26511909) (lf 26511909)) (lf 208137))) (node (node (node (lf 22722974341) (lf 213345) (lf 22722974341) (lf 22722974341)) (node (lf 32124526247) (lf 8457466824130606) (lf 32124526247) (lf 32124526247)) (node (lf 53843653) (lf 12113703100430) (lf 53843653) (lf 53843653)) (node (lf 16524543891628) (lf 9023991536740408) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14430743) (lf 26885001246) (lf 14430743) (lf 14430743)) (node (lf 14961173) (lf 34144844876) (lf 14961173) (lf 14961173)) (node (lf 6128983214411523140) (lf 11704339026980) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32408720081)) (node (node (lf 85543) (lf 34146942036) (lf 85543) (lf 85543)) (node (lf 17205014647962) (lf 15971286831160) (lf 17205014647962) (lf 17205014647962)) (node (lf 128667) (lf 12666680143910) (lf 128667) (lf 128667)) (lf 65922747)) (node (node (lf 8175442375035016) (lf 7050089782607902) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 15695473642116) (lf 8385581150655496) (lf 15695473642116) (lf 15695473642116)) (node (lf 27577895) (lf 8316179847344176) (lf 27577895) (lf 27577895)) (lf 208165)))) (node (node (node (node (lf 9703941) (lf 213303) (lf 9703941) (lf 9703941)) (node (lf 14642600491) (lf 8948810281147432) (lf 14642600491) (lf 14642600491)) (node (lf 11964549641) (lf 16373517940744) (lf 11964549641) (lf 11964549641)) (node (lf 32407670441) (lf 8390122004863024) (lf 32407670441) (lf 32407670441))) (node (node (lf 88715) (lf 203119) (lf 88715) (lf 88715)) (node (lf 5480322201191733288) (lf 7895342573983798) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32132931215) (lf 6485214337452052) (lf 32132931215) (lf 32132931215)) (node (lf 34288819887) (lf 16386402865212) (lf 34288819887) (lf 34288819887))) (node (node (lf 24870465161) (lf 27425544236) (lf 24870465161) (lf 24870465161)) (node (lf 33200369331) (lf 16236078474760) (lf 33200369331) (lf 33200369331)) (node (lf 126681) (lf 9019453366887460) (lf 126681) (lf 126681)) (lf 64874163)) (node (node (lf 6587436581) (lf 7191376222523416) (lf 6587436581) (lf 6587436581)) (node (lf 17062196783) (lf 16386429344872) (lf 17062196783) (lf 17062196783)) (node (lf 115297) (lf 9023439365003302) (lf 115297) (lf 115297)) (lf 33881713))) (node (node (node (lf 3936775) (lf 200005) (lf 3936775) (lf 3936775)) (node (lf 62218925) (lf 7895340694935592) (lf 62218925) (lf 62218925)) (node (lf 31325522569) (lf 9023160460562440) (lf 31325522569) (lf 31325522569)) (node (lf 28087851) (lf 16241715608626) (lf 28087851) (lf 28087851))) (node (node (lf 23529856647) (lf 219513) (lf 23529856647) (lf 23529856647)) (node (lf 16516476655784) (lf 7895892866672698) (lf 16516476655784) (lf 16516476655784)) (node (lf 13040392777) (lf 8597238751192084) (lf 13040392777) (lf 13040392777)) (node (lf 17343766121) (lf 9023443391535172) (lf 17343766121) (lf 17343766121))) (node (node (lf 49102491) (lf 93238) (lf 49102491) (lf 49102491)) (node (lf 33337) (lf 15352403632164) (lf 33337) (lf 33337)) (node (lf 23374361) (lf 17614231336996) (lf 23374361) (lf 23374361)) (lf 60983)) (node (node (lf 7663276553) (lf 7259546749259806) (lf 7663276553) (lf 7663276553)) (node (lf 17071665) (lf 10188751906824) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 9019866489057322) (lf 124647) (lf 124647)) (lf 34556985536))) (node (node (node (lf 6977933276680327) (lf 211285) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14910510631) (lf 27693980716) (lf 14910510631) (lf 14910510631)) (node (lf 53843595) (lf 11426507803662) (lf 53843595) (lf 53843595)) (node (lf 6561189211801688108) (lf 8176268065409080) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 22293011) (lf 25809682456) (lf 22293011) (lf 22293011)) (node (lf 14968357) (lf 8952249476235328) (lf 14968357) (lf 14968357)) (node (lf 15421268400328) (lf 6203878945082404) (lf 15421268400328) (lf 15421268400328)) (lf 6633810031208865840)) (node (node (lf 25461279) (lf 32264740936) (lf 25461279) (lf 25461279)) (node (lf 8471737907) (lf 16246161070122) (lf 8471737907) (lf 8471737907)) (node (lf 6237280849675981850) (lf 9023988852385828) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 13238135866576984)) (node (node (lf 31319216805) (lf 6556821374921758) (lf 31319216805) (lf 31319216805)) (node (lf 34410426544) (lf 11425702497288) (lf 34410426544) (lf 34410426544)) (node (lf 61196965) (lf 8600952555753514) (lf 61196965) (lf 61196965)) (lf 204047))) (node (node (node (lf 13764332424324) (lf 197987) (lf 13764332424324) (lf 13764332424324)) (node (lf 32123999887) (lf 7895341500241966) (lf 32123999887) (lf 32123999887)) (node (lf 58041037) (lf 8175437794537486) (lf 58041037) (lf 58041037)) (node (lf 15195741743) (lf 31703727164) (lf 15195741743) (lf 15195741743))) (node (node (lf 40185479) (lf 30106239006) (lf 40185479) (lf 40185479)) (node (lf 30702117) (lf 32267886676) (lf 30702117) (lf 30702117)) (node (lf 32940337813) (lf 8385584908751908) (lf 32940337813) (lf 32940337813)) (lf 32408707761)) (node (node (lf 10351220965264902) (lf 130174) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 17070637) (lf 28371355708) (lf 17070637) (lf 17070637)) (node (lf 25475661) (lf 9019865952186406) (lf 25475661) (lf 25475661)) (lf 17347436095)) (node (node (lf 10492233332577802) (lf 7472852006637598) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 20746823) (lf 7330462296989704) (lf 20746823) (lf 20746823)) (node (lf 62771943) (lf 13492657616944) (lf 62771943) (lf 62771943)) (lf 204071))))) (node (node (node (node (node (lf 5639) (lf 203051) (lf 5639) (lf 5639)) (node (lf 31590275755) (lf 27421874206) (lf 31590275755) (lf 31590275755)) (node (lf 54365831) (lf 12662653087752) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 16791205083184) (lf 62770855) (lf 62770855))) (node (node (lf 11279883) (lf 201065) (lf 11279883) (lf 11279883)) (node (lf 16378903745678) (lf 32257925166) (lf 16378903745678) (lf 16378903745678)) (node (lf 62241485) (lf 15962004813838) (lf 62241485) (lf 62241485)) (node (lf 6597710796861000750) (lf 15969252575292) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 48053911) (lf 23397948456) (lf 48053911) (lf 48053911)) (node (lf 93751) (lf 34150087776) (lf 93751) (lf 93751)) (node (lf 8600134121530516) (lf 12116655890468) (lf 8600134121530516) (lf 8600134121530516)) (lf 9023792654438608)) (node (node (lf 31052354215) (lf 6766964731039768) (lf 31052354215) (lf 31052354215)) (node (lf 17062723131) (lf 31703737916) (lf 17062723131) (lf 17062723131)) (node (lf 58043085) (lf 16240104994854) (lf 58043085) (lf 58043085)) (lf 6886012573489609790))) (node (node (node (lf 70277) (lf 198973) (lf 70277) (lf 70277)) (node (lf 14642600485) (lf 24471694376) (lf 14642600485) (lf 14642600485)) (node (lf 5912387943877872648) (lf 16373517941768) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407655081) (lf 8386548860481586) (lf 32407655081) (lf 32407655081))) (node (node (lf 27425576068) (lf 215409) (lf 27425576068) (lf 27425576068)) (node (lf 23802501801) (lf 30112530486) (lf 23802501801) (lf 23802501801)) (node (lf 7825252091006094) (lf 6204151675507732) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288279215) (lf 17623895038012) (lf 34288279215) (lf 34288279215))) (node (node (lf 14863981684872) (lf 25010140206) (lf 14863981684872) (lf 14863981684872)) (node (lf 16929735402662) (lf 14521858541582) (lf 16929735402662) (lf 16929735402662)) (node (lf 114375) (lf 8316178236731428) (lf 114375) (lf 114375)) (lf 30729813)) (node (node (lf 6587436553) (lf 27688737816) (lf 6587436553) (lf 6587436553)) (node (lf 17062190623) (lf 16799551514734) (lf 17062190623) (lf 17062190623)) (node (lf 17622443342040) (lf 8385998030921770) (lf 17622443342040) (lf 17622443342040)) (lf 33874497))) (node (node (node (lf 10235399) (lf 213321) (lf 10235399) (lf 10235399)) (node (lf 8468586027) (lf 30108860456) (lf 8468586027) (lf 8468586027)) (node (lf 8177645701663940) (lf 5851894829828110) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 24712345656) (lf 65920747) (lf 65920747))) (node (node (lf 14179603649670) (lf 210303) (lf 14179603649670) (lf 14179603649670)) (node (lf 30174771) (lf 8953348182564922) (lf 30174771) (lf 30174771)) (node (lf 11829658509417548) (lf 19880507412) (lf 11829658509417548) (lf 11829658509417548)) (node (lf 15195742769) (lf 9023586199198828) (lf 15195742769) (lf 15195742769))) (node (node (lf 57750676) (lf 34140126266) (lf 57750676) (lf 57750676)) (node (lf 25952612009) (lf 17620549042212) (lf 25952612009) (lf 25952612009)) (node (lf 59093717) (lf 8177090014781476) (lf 59093717) (lf 59093717)) (lf 64874167)) (node (node (lf 24874667685) (lf 8948396622106654) (lf 24874667685) (lf 24874667685)) (node (lf 17068593) (lf 6203737748031496) (lf 17068593) (lf 17068593)) (node (lf 27576901) (lf 16240641865770) (lf 27576901) (lf 27576901)) (lf 209815))) (node (node (node (lf 9293627404848132) (lf 213335) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14914706983) (lf 7893829671742510) (lf 14914706983) (lf 14914706983)) (node (lf 14651005509) (lf 7330050785432590) (lf 14651005509) (lf 14651005509)) (node (lf 32408718029) (lf 9021517635559480) (lf 32408718029) (lf 32408718029))) (node (node (lf 40184453) (lf 32252157976) (lf 40184453) (lf 40184453)) (node (lf 30702131) (lf 27432884296) (lf 30702131) (lf 30702131)) (node (lf 43603) (lf 8174203796737060) (lf 43603) (lf 43603)) (lf 32409246385)) (node (node (lf 10280714513697284) (lf 32265789516) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 5660817893911712794) (lf 15352406777904) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 128735) (lf 12116923801638) (lf 128735) (lf 128735)) (lf 13238135594987576)) (node (node (lf 31321318057) (lf 24469072926) (lf 31321318057) (lf 31321318057)) (node (lf 11406619798702596) (lf 8385306272746504) (lf 11406619798702596) (lf 11406619798702596)) (node (lf 64342693) (lf 9023989657692202) (lf 64342693) (lf 64342693)) (lf 220441)))) (node (node (node (node (lf 75397) (lf 198961) (lf 75397) (lf 75397)) (node (lf 16105367754923) (lf 32253730846) (lf 16105367754923) (lf 16105367754923)) (node (lf 14112034373) (lf 8316174478635016) (lf 14112034373) (lf 14112034373)) (node (lf 119401) (lf 16241447173168) (lf 119401) (lf 119401))) (node (node (lf 87691) (lf 199021) (lf 87691) (lf 87691)) (node (lf 15179472425) (lf 7894105623393334) (lf 15179472425) (lf 15179472425)) (node (lf 6020685853485732934) (lf 16374323248142) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819947) (lf 17618526308412) (lf 34288819947) (lf 34288819947))) (node (node (lf 6564361) (lf 27692932136) (lf 6564361) (lf 6564361)) (node (lf 8470160935) (lf 15348101308424) (lf 8470160935) (lf 8470160935)) (node (lf 45639) (lf 8385997225615396) (lf 45639) (lf 45639)) (lf 9023792653377712)) (node (node (lf 31052353159) (lf 6133920906631192) (lf 31052353159) (lf 31052353159)) (node (lf 8740691487) (lf 31999188028) (lf 8740691487) (lf 8740691487)) (node (lf 48719) (lf 8317003138893862) (lf 48719) (lf 48719)) (lf 34560929519))) (node (node (node (lf 76421) (lf 203071) (lf 76421) (lf 76421)) (node (lf 23801976485) (lf 7894516061208616) (lf 23801976485) (lf 23801976485)) (node (lf 31327621831) (lf 8317823746088968) (lf 31327621831) (lf 31327621831)) (node (lf 16042568028328) (lf 14317562918962) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9505146761122822) (lf 212339) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32392961705) (lf 34139077686) (lf 32392961705) (lf 32392961705)) (node (lf 107089) (lf 9018901463585812) (lf 107089) (lf 107089)) (node (lf 8953355324464302) (lf 16244131530814) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 15482395) (lf 32257925166) (lf 15482395) (lf 15482395)) (node (lf 94777) (lf 14522669618212) (lf 94777) (lf 94777)) (node (lf 102039) (lf 22027991076) (lf 102039) (lf 102039)) (lf 64349412)) (node (node (lf 14103629321) (lf 32252157976) (lf 14103629321) (lf 14103629321)) (node (lf 98881) (lf 9776435043336) (lf 98881) (lf 98881)) (node (lf 54885) (lf 12667216490538) (lf 54885) (lf 54885)) (lf 34560926401))) (node (node (node (lf 43848327) (lf 212301) (lf 43848327) (lf 43848327)) (node (lf 6589009423) (lf 34135407656) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663880) (lf 11289068849166) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 16242520913976) (lf 61707947) (lf 61707947))) (node (node (lf 13380115) (lf 217471) (lf 13380115) (lf 13380115)) (node (lf 32662972051) (lf 27430787136) (lf 32662972051) (lf 32662972051)) (node (lf 30253883081) (lf 16237689075732) (lf 30253883081) (lf 30253883081)) (lf 17343765041)) (node (node (lf 5155429569463331854) (lf 30115151936) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 13219017609368) (lf 29974100006) (lf 13219017609368) (lf 13219017609368)) (node (lf 59093657) (lf 8389845516341284) (lf 59093657) (lf 59093657)) (lf 17487962426550)) (node (node (lf 23800925833) (lf 6415534129699870) (lf 23800925833) (lf 23800925833)) (node (lf 5769115597764849712) (lf 7329637663262728) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 28625445) (lf 13491852311594) (lf 28625445) (lf 28625445)) (lf 201993))) (node (node (node (lf 22722974343) (lf 212315) (lf 22722974343) (lf 22722974343)) (node (lf 23802500751) (lf 25010140206) (lf 23802500751) (lf 23802500751)) (node (lf 11688645606021700) (lf 6274931931766798) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 8460567284127916) (lf 8390123078604856) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 14588969297028) (lf 24469072926) (lf 14588969297028) (lf 14588969297028)) (node (lf 16020005) (lf 8953350061613128) (lf 16020005) (lf 16020005)) (node (lf 108179) (lf 6204153822991396) (lf 108179) (lf 108179)) (lf 34557255345)) (node (node (lf 15691170269828) (lf 32266313806) (lf 15691170269828) (lf 15691170269828)) (node (lf 33603544234) (lf 16795918460976) (lf 33603544234) (lf 33603544234)) (node (lf 108187) (lf 8315628749348902) (lf 108187) (lf 108187)) (lf 66975475)) (node (node (lf 8175442375036068) (lf 8457052359783454) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28641168005) (lf 7330049980126216) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 12668021796912) (lf 29151847) (lf 29151847)) (lf 199973)))) (node (node (node (node (lf 19632032900) (lf 208177) (lf 19632032900) (lf 19632032900)) (node (lf 88621) (lf 6556272961281064) (lf 88621) (lf 88621)) (node (lf 14114132549) (lf 14311925774344) (lf 14114132549) (lf 14114132549)) (node (lf 27562537) (lf 8319478382252080) (lf 27562537) (lf 27562537))) (node (node (lf 53288587) (lf 209261) (lf 53288587) (lf 53288587)) (node (lf 15183667757) (lf 8950049110786102) (lf 15183667757) (lf 15183667757)) (node (lf 32132931275) (lf 8390117441460238) (lf 32132931275) (lf 32132931275)) (node (lf 32409243343) (lf 16795500060732) (lf 32409243343) (lf 32409243343))) (node (node (lf 5047131659050690568) (lf 34135407656) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984085014) (lf 14527762571272) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111315) (lf 12254094320676) (lf 111315) (lf 111315)) (lf 64875251)) (node (node (lf 15829951401606) (lf 7894101596861464) (lf 15829951401606) (lf 15829951401606)) (node (lf 8471211551) (lf 34393341500) (lf 8471211551) (lf 8471211551)) (node (lf 114383) (lf 8600952018882598) (lf 114383) (lf 114383)) (lf 17626476174558))) (node (node (node (lf 51718789) (lf 220481) (lf 51718789) (lf 51718789)) (node (lf 62216875) (lf 7191378370007080) (lf 62216875) (lf 62216875)) (node (lf 28104297097) (lf 8319473013542920) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 16791473518642) (lf 29153899) (lf 29153899))) (node (node (lf 23529856651) (lf 214393) (lf 23529856651) (lf 23529856651)) (node (lf 32397157037) (lf 8458018190561338) (lf 32397157037) (lf 32397157037)) (node (lf 13040393801) (lf 8597101312237588) (lf 13040393801) (lf 13040393801)) (node (lf 17343766125) (lf 16799258171454) (lf 17343766125) (lf 17343766125))) (node (node (lf 95899) (lf 28501911606) (lf 95899) (lf 95899)) (node (lf 17068599) (lf 28362962980) (lf 17068599) (lf 17068599)) (node (lf 25473621) (lf 16239836559396) (lf 25473621) (lf 25473621)) (lf 64342228)) (node (node (lf 7661177353) (lf 6766965536346142) (lf 7661177353) (lf 7661177353)) (node (lf 8740696625) (lf 8383657005292552) (lf 8740696625) (lf 8740696625)) (node (lf 120549) (lf 8175441552633898) (lf 120549) (lf 120549)) (lf 34560663744))) (node (node (node (lf 52240007) (lf 216399) (lf 52240007) (lf 52240007)) (node (lf 14911036943) (lf 7893279647489068) (lf 14911036943) (lf 14911036943)) (node (lf 28089931) (lf 8385169639098382) (lf 28089931) (lf 28089931)) (node (lf 15195216429) (lf 15967641959480) (lf 15195216429) (lf 15195216429))) (node (node (lf 47003283) (lf 22588444696) (lf 47003283) (lf 47003283)) (node (lf 32529540754) (lf 28504533056) (lf 32529540754) (lf 32529540754)) (node (lf 32401365705) (lf 15962810121236) (lf 32401365705) (lf 32401365705)) (lf 15194169905)) (node (node (lf 15277104901262) (lf 27432884296) (lf 15277104901262) (lf 15277104901262)) (node (lf 13219017609368) (lf 14523744937002) (lf 13219017609368) (lf 13219017609368)) (node (lf 63069) (lf 8601226628356132) (lf 63069) (lf 63069)) (lf 33876537)) (node (node (lf 31317118601) (lf 7893277768440862) (lf 31317118601) (lf 31317118601)) (node (lf 67207864) (lf 9018487536109576) (lf 67207864) (lf 67207864)) (node (lf 62247653) (lf 8598478654572586) (lf 62247653) (lf 62247653)) (lf 197903))) (node (node (node (lf 27017941637) (lf 217441) (lf 27017941637) (lf 27017941637)) (node (lf 32124526223) (lf 25815449646) (lf 32124526223) (lf 32124526223)) (node (lf 62233291) (lf 8385994272825358) (lf 62233291) (lf 62233291)) (node (lf 122479) (lf 26324532284) (lf 122479) (lf 122479))) (node (node (lf 14433815) (lf 27421874206) (lf 14433815) (lf 14433815)) (node (lf 30700069) (lf 32266313806) (lf 30700069) (lf 30700069)) (node (lf 6128138514200037396) (lf 7330053738222628) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32408720049)) (node (node (lf 7394316839) (lf 32271032416) (lf 7394316839) (lf 7394316839)) (node (lf 17070651) (lf 16246164740152) (lf 17070651) (lf 17070651)) (node (lf 8811378329097370) (lf 7331016079339558) (lf 8811378329097370) (lf 8811378329097370)) (lf 65918651)) (node (node (lf 7931189803) (lf 8457464676646942) (lf 7931189803) (lf 7931189803)) (node (lf 15696547383940) (lf 8596687384761352) (lf 15696547383940) (lf 15696547383940)) (node (lf 29150759) (lf 8597654826151984) (lf 29150759) (lf 29150759)) (lf 197927)))) (node (node (node (node (lf 18092549) (lf 214327) (lf 18092549) (lf 18092549)) (node (lf 8199099941) (lf 6556822717099048) (lf 8199099941) (lf 8199099941)) (node (lf 14112033289) (lf 16785836374024) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 8601228238968880) (lf 31333388969) (lf 31333388969))) (node (node (lf 105099) (lf 205711) (lf 105099) (lf 105099)) (node (lf 10703752285149224) (lf 27428165686) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 32132404935) (lf 11289874155540) (lf 32132404935) (lf 32132404935)) (node (lf 32409231023) (lf 16798721298492) (lf 32409231023) (lf 32409231023))) (node (node (lf 24870464137) (lf 27693980716) (lf 24870464137) (lf 24870464137)) (node (lf 24878337687) (lf 16236078480904) (lf 24878337687) (lf 24878337687)) (node (lf 111255) (lf 12666411184164) (lf 111255) (lf 111255)) (lf 65922739)) (node (node (lf 7661178405) (lf 7472851201331224) (lf 7661178405) (lf 7661178405)) (node (lf 17062196767) (lf 16798746208360) (lf 17062196767) (lf 17062196767)) (node (lf 33866321) (lf 12117460672554) (lf 33866321) (lf 33866321)) (lf 33881697))) (node (node (node (lf 6033927) (lf 202053) (lf 6033927) (lf 6033927)) (node (lf 62216869) (lf 8458290652551208) (lf 62216869) (lf 62216869)) (node (lf 31329723081) (lf 8390116636153864) (lf 31329723081) (lf 31329723081)) (node (lf 62773995) (lf 16791473519666) (lf 62773995) (lf 62773995))) (node (node (lf 27829018247) (lf 221561) (lf 27829018247) (lf 27829018247)) (node (lf 16518490709164) (lf 28502960186) (lf 16518490709164) (lf 16518490709164)) (node (lf 15187876425) (lf 9019451219403796) (lf 15187876425) (lf 15187876425)) (node (lf 15195755089) (lf 9023445002147920) (lf 15195755089) (lf 15195755089))) (node (node (lf 49100435) (lf 34139077686) (lf 49100435) (lf 49100435)) (node (lf 29225) (lf 15972892200996) (lf 29225) (lf 29225)) (node (lf 25473609) (lf 15964957604900) (lf 25473609) (lf 25473609)) (lf 33353331)) (node (node (lf 14107828777) (lf 7470652983365662) (lf 14107828777) (lf 14107828777)) (node (lf 17331158577) (lf 7328538151626760) (lf 17331158577) (lf 17331158577)) (node (lf 124651) (lf 22833297450) (lf 124651) (lf 124651)) (lf 199555))) (node (node (node (lf 70153) (lf 212309) (lf 70153) (lf 70153)) (node (lf 8468059663) (lf 32257400876) (lf 8468059663) (lf 8468059663)) (node (lf 61710027) (lf 8314938333350926) (lf 61710027) (lf 61710027)) (node (lf 12814616116631596) (lf 8317005554812984) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 22295061) (lf 26883428376) (lf 22295061) (lf 22295061)) (node (lf 14968341) (lf 32262643776) (lf 14968341) (lf 14968341)) (node (lf 16520780028104) (lf 6485353923890212) (lf 16520780028104) (lf 16520780028104)) (lf 6633810030940430384)) (node (node (lf 25461273) (lf 102472) (lf 25461273) (lf 25461273)) (node (lf 8471737899) (lf 16795916888106) (lf 8471737899) (lf 8471737899)) (node (lf 113363) (lf 6204154091426854) (lf 113363) (lf 113363)) (lf 13238135866576952)) (node (node (lf 24874666633) (lf 6767927609027614) (lf 24874666633) (lf 24874666633)) (node (lf 100933) (lf 11425703021576) (lf 100933) (lf 100933)) (node (lf 64346853) (lf 9023165023965226) (lf 64346853) (lf 64346853)) (lf 206095))) (node (node (node (lf 13766479907972) (lf 200035) (lf 13766479907972) (lf 13766479907972)) (node (lf 32123997839) (lf 27426068526) (lf 32123997839) (lf 32123997839)) (node (lf 62235341) (lf 8316175283941390) (lf 62235341) (lf 62235341)) (node (lf 17074804303) (lf 31972686908) (lf 17074804303) (lf 17074804303))) (node (node (lf 48050839) (lf 32253730846) (lf 48050839) (lf 48050839)) (node (lf 30702101) (lf 8953351672225876) (lf 30702101) (lf 30702101)) (node (lf 32941386437) (lf 8596691142857764) (lf 32941386437) (lf 32941386437)) (lf 34557252305)) (node (node (lf 10351222039006726) (lf 7047752515075096) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 21723960603692) (lf 29981968444) (lf 21723960603692) (lf 21723960603692)) (node (lf 24422989) (lf 22296426534) (lf 24422989) (lf 24422989)) (lf 17077952063)) (node (node (lf 10492234943714826) (lf 7895064474849310) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 54366919) (lf 8174887233413128) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 14317294483504) (lf 64869095) (lf 64869095)) (lf 207143))))) (node (node (node (node (node (lf 17732043541508) (lf 207147) (lf 17732043541508) (lf 17732043541508)) (node (lf 25144678027) (lf 28495620126) (lf 25144678027) (lf 25144678027)) (node (lf 60657287) (lf 12662653612040) (lf 60657287) (lf 60657287)) (node (lf 64868007) (lf 17615841949744) (lf 64868007) (lf 64868007))) (node (node (lf 19668491) (lf 202089) (lf 19668491) (lf 19668491)) (node (lf 16378903743630) (lf 34136980526) (lf 16378903743630) (lf 16378903743630)) (node (lf 8318658068976836) (lf 16236883769358) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597218146260130862) (lf 16244131530812) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 48049799) (lf 25813876776) (lf 48049799) (lf 48049799)) (node (lf 8470687283) (lf 34154282096) (lf 8470687283) (lf 8470687283)) (node (lf 8599858840176788) (lf 7330466055086116) (lf 8599858840176788) (lf 8599858840176788)) (lf 9023792654438576)) (node (node (lf 31048683143) (lf 7048439709847576) (lf 31048683143) (lf 31048683143)) (node (lf 8740695599) (lf 31730751548) (lf 8740695599) (lf 8740695599)) (node (lf 113365) (lf 16377544472614) (lf 113365) (lf 113365)) (lf 6885977045520137278))) (node (node (node (lf 39129733) (lf 199997) (lf 39129733) (lf 39129733)) (node (lf 14645748269) (lf 8949360036965416) (lf 14645748269) (lf 14645748269)) (node (lf 5912387943877871624) (lf 7331836686534664) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16524007557320) (lf 8597655094587442) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 73231) (lf 216433) (lf 73231) (lf 73231)) (node (lf 25950510765) (lf 8952248134058038) (lf 25950510765) (lf 25950510765)) (node (lf 8389164252632206) (lf 6485626654315540) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953355324476622) (lf 16799526607932) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14868143221908) (lf 26889195566) (lf 14868143221908) (lf 14868143221908)) (node (lf 16929735402646) (lf 14523469160462) (lf 16929735402646) (lf 16929735402646)) (node (lf 126687) (lf 8386546981433380) (lf 126687) (lf 126687)) (lf 30722645)) (node (node (lf 14105727527) (lf 7895888303269912) (lf 14105727527) (lf 14105727527)) (node (lf 5730834862954798110) (lf 5780013451320328) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 17622443342032) (lf 9019316733239338) (lf 17622443342032) (lf 17622443342032)) (lf 33866305))) (node (node (node (lf 18632199) (lf 214345) (lf 18632199) (lf 18632199)) (node (lf 6589011471) (lf 8952246255009832) (lf 6589011471) (lf 6589011471)) (node (lf 7614145052117128) (lf 5992632319232014) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 13493731358776) (lf 62772939) (lf 62772939))) (node (node (lf 14179607584394) (lf 211867) (lf 14179607584394) (lf 14179607584394)) (node (lf 15450533427) (lf 34140126266) (lf 15450533427) (lf 15450533427)) (node (lf 28105874121) (lf 13488899520532) (lf 28105874121) (lf 28105874121)) (node (lf 17343765097) (lf 9023998516062316) (lf 17343765097) (lf 17343765097))) (node (node (lf 81439) (lf 26893914176) (lf 81439) (lf 81439)) (node (lf 25952611993) (lf 17622159654948) (lf 25952611993) (lf 25952611993)) (node (lf 56994505) (lf 8317827504185380) (lf 56994505) (lf 56994505)) (lf 66973415)) (node (node (lf 22726658697) (lf 6133921711937566) (lf 22726658697) (lf 22726658697)) (node (lf 17331155505) (lf 6485212726839304) (lf 17331155505) (lf 17331155505)) (node (lf 27576869) (lf 16378081343530) (lf 27576869) (lf 27576869)) (lf 222127))) (node (node (node (lf 4758337233296296964) (lf 214359) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14910508559) (lf 8949360842271790) (lf 14910508559) (lf 14910508559)) (node (lf 11687544482993220) (lf 8174475721856014) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32408717997) (lf 8319479455993912) (lf 32408717997) (lf 32408717997))) (node (node (lf 55915157) (lf 77848) (lf 55915157) (lf 55915157)) (node (lf 13388309) (lf 8458844703336520) (lf 13388309) (lf 13388309)) (node (lf 58963) (lf 8314941286140964) (lf 58963) (lf 58963)) (lf 32409244369)) (node (node (lf 30781297317) (lf 104524) (lf 30781297317) (lf 30781297317)) (node (lf 25145726619) (lf 15972895346736) (lf 25145726619) (lf 25145726619)) (node (lf 114331) (lf 6908253855309862) (lf 114331) (lf 114331)) (lf 128635)) (node (node (lf 31319216777) (lf 8949358694788126) (lf 31319216777) (lf 31319216777)) (node (lf 28642218693) (lf 6485625043702792) (lf 28642218693) (lf 28642218693)) (node (lf 60132005) (lf 12255704933424) (lf 60132005) (lf 60132005)) (lf 218399)))) (node (node (node (node (lf 71303) (lf 201009) (lf 71303) (lf 71303)) (node (lf 16103756617354) (lf 8953344424468510) (lf 16103756617354) (lf 16103756617354)) (node (lf 9816541705) (lf 9019861925654536) (lf 9816541705) (lf 9816541705)) (node (lf 29676105) (lf 16791205084208) (lf 29676105) (lf 29676105))) (node (node (lf 104075) (lf 200045) (lf 104075) (lf 104075)) (node (lf 15183667759) (lf 25012237366) (lf 15183667759) (lf 15183667759)) (node (lf 6020121941324106766) (lf 8598474896476174) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245391) (lf 15970863194172) (lf 32409245391) (lf 32409245391))) (node (node (lf 14955029) (lf 30108860456) (lf 14955029) (lf 14955029)) (node (lf 8470154775) (lf 28355622920) (lf 8470154775) (lf 8470154775)) (node (lf 61017) (lf 8597103459721252) (lf 61017) (lf 61017)) (lf 9023792384942256)) (node (node (lf 12530342776454) (lf 23125317656) (lf 12530342776454) (lf 12530342776454)) (node (lf 17062723119) (lf 32804497468) (lf 17062723119) (lf 17062723119)) (node (lf 65119) (lf 8177090283216934) (lf 65119) (lf 65119)) (lf 9024756340350174))) (node (node (node (lf 84613) (lf 205119) (lf 84613) (lf 84613)) (node (lf 46488235) (lf 8457466018824232) (lf 46488235) (lf 46488235)) (node (lf 28104298121) (lf 8388192490790920) (lf 28104298121) (lf 28104298121)) (node (lf 16524007542952) (lf 15966836652082) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 9505146765057546) (lf 203659) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 32397157039) (lf 8457468434743354) (lf 32397157039) (lf 32397157039)) (node (lf 10892384841) (lf 12114507882516) (lf 10892384841) (lf 10892384841)) (node (lf 8953355323415726) (lf 16245742149694) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 81563) (lf 89134) (lf 81563) (lf 81563)) (node (lf 14970409) (lf 15347303339044) (lf 14970409) (lf 14970409)) (node (lf 126615) (lf 13491047004196) (lf 126615) (lf 126615)) (lf 64349396)) (node (node (lf 7663276581) (lf 34131213336) (lf 7663276581) (lf 7663276581)) (node (lf 8740698673) (lf 9776435567624) (lf 8740698673) (lf 8740698673)) (node (lf 54887) (lf 12667217014826) (lf 54887) (lf 54887)) (lf 34560918209))) (node (node (node (lf 52236935) (lf 216397) (lf 52236935) (lf 52236935)) (node (lf 14911036967) (lf 7048854711065644) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701662856) (lf 7329638468569102) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 16379960391736) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 39660179) (lf 219519) (lf 39660179) (lf 39660179)) (node (lf 25012299410) (lf 8458431312731200) (lf 25012299410) (lf 25012299410)) (node (lf 32401366729) (lf 16375128553492) (lf 32401366729) (lf 32401366729)) (lf 15195218481)) (node (node (lf 29838095510) (lf 32262643776) (lf 29838095510) (lf 29838095510)) (node (lf 25818393768) (lf 15972892725286) (lf 25818393768) (lf 25818393768)) (node (lf 56988313) (lf 8600951750447140) (lf 56988313) (lf 56988313)) (lf 33877621)) (node (node (lf 31319216807) (lf 6556271619103774) (lf 31319216807) (lf 31319216807)) (node (lf 34544644785) (lf 8174062599686152) (lf 34544644785) (lf 34544644785)) (node (lf 30722629) (lf 14316489178154) (lf 30722629) (lf 30722629)) (lf 204041))) (node (node (node (lf 27017941639) (lf 207763) (lf 27017941639) (lf 27017941639)) (node (lf 32124526251) (lf 8949635720180782) (lf 32124526251) (lf 32124526251)) (node (lf 54893259) (lf 6486038165872654) (lf 54893259) (lf 54893259)) (node (lf 16524545464492) (lf 8601229312710712) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 77335) (lf 25005945886) (lf 77335) (lf 77335)) (node (lf 16019989) (lf 34143796296) (lf 16019989) (lf 16019989)) (node (lf 109141) (lf 6485628801799204) (lf 109141) (lf 109141)) (lf 32409232049)) (node (node (lf 30645766788) (lf 105550) (lf 30645766788) (lf 30645766788)) (node (lf 33603544218) (lf 16795918985266) (lf 33603544218) (lf 33603544218)) (node (lf 128715) (lf 12254362756134) (lf 128715) (lf 128715)) (lf 66975467)) (node (node (lf 8174891678910600) (lf 25005945886) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 30791801541) (lf 8174474916549640) (lf 30791801541) (lf 30791801541)) (node (lf 31248999) (lf 12668022321200) (lf 31248999) (lf 31248999)) (lf 202021)))) (node (node (node (node (lf 68101) (lf 212277) (lf 68101) (lf 68101)) (node (lf 6588487205) (lf 8456229068233768) (lf 6588487205) (lf 6588487205)) (node (lf 10890807817) (lf 15961199507464) (lf 10890807817) (lf 10890807817)) (node (lf 6489131342348980264) (lf 8389847126954032) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 44906123) (lf 197999) (lf 44906123) (lf 44906123)) (node (lf 15183667753) (lf 8458017653690422) (lf 15183667753) (lf 15183667753)) (node (lf 28105873039) (lf 9023436143777806) (lf 28105873039) (lf 28105873039)) (node (lf 32409243311) (lf 17620136927292) (lf 32409243311) (lf 32409243311))) (node (node (lf 20574972553) (lf 25814925356) (lf 20574972553) (lf 20574972553)) (node (lf 24878343847) (lf 15352396292104) (lf 24878343847) (lf 24878343847)) (node (lf 114393) (lf 8386134664569892) (lf 114393) (lf 114393)) (lf 65923827)) (node (node (lf 15829952974470) (lf 25004373016) (lf 15829952974470) (lf 15829952974470)) (node (lf 17062196791) (lf 34418262076) (lf 17062196791) (lf 17062196791)) (node (lf 130783) (lf 8390120662685734) (lf 130783) (lf 130783)) (lf 17557085609182))) (node (node (node (lf 51726981) (lf 222127) (lf 51726981) (lf 51726981)) (node (lf 46488229) (lf 26887622696) (lf 46488229) (lf 46488229)) (node (lf 31329718981) (lf 8389841758244872) (lf 31329718981) (lf 31329718981)) (node (lf 28628523) (lf 17616110385202) (lf 28628523) (lf 28628523))) (node (node (lf 27824823947) (lf 215971) (lf 27824823947) (lf 27824823947)) (node (lf 32397157033) (lf 26892341306) (lf 32397157033) (lf 32397157033)) (node (lf 15187877449) (lf 6486176410133524) (lf 15187877449) (lf 15187877449)) (node (lf 15195757137) (lf 17623895038014) (lf 15195757137) (lf 15195757137))) (node (node (lf 41760403) (lf 30112530486) (lf 41760403) (lf 41760403)) (node (lf 14970409) (lf 29973575716) (lf 14970409) (lf 14970409)) (node (lf 23374409) (lf 16377276037156) (lf 23374409) (lf 23374409)) (lf 61043)) (node (node (lf 14107824677) (lf 7048440515153950) (lf 14107824677) (lf 14107824677)) (node (lf 17071673) (lf 8594763239398408) (lf 17071673) (lf 17071673)) (node (lf 124645) (lf 8316179042037802) (lf 124645) (lf 124645)) (lf 34560655552))) (node (node (node (lf 43855495) (lf 203089) (lf 43855495) (lf 43855495)) (node (lf 8468059687) (lf 8948810818018348) (lf 8468059687) (lf 8468059687)) (node (lf 54368971) (lf 9018488341415950) (lf 54368971) (lf 54368971)) (node (lf 12814822679300172) (lf 16242520915000) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 7400970914441363) (lf 23393754136) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16655125669522) (lf 8459668263321664) (lf 16655125669522) (lf 16655125669522)) (node (lf 32405562061) (lf 9021512803721236) (lf 32405562061) (lf 32405562061)) (lf 6633810031209926704)) (node (node (lf 17055257) (lf 27701320776) (lf 17055257) (lf 17055257)) (node (lf 25818386584) (lf 28364535850) (lf 25818386584) (lf 25818386584)) (node (lf 47643) (lf 9023439096567844) (lf 47643) (lf 47643)) (lf 30724665)) (node (node (lf 24876765861) (lf 23395327006) (lf 24876765861) (lf 24876765861)) (node (lf 67207856) (lf 5992768952880136) (lf 67207856) (lf 67207856)) (node (lf 64344805) (lf 8317828309491754) (lf 64344805) (lf 64344805)) (lf 200975))) (node (node (node (lf 27022144137) (lf 218465) (lf 27022144137) (lf 27022144137)) (node (lf 23533014671) (lf 26889195566) (lf 23533014671) (lf 23533014671)) (node (lf 31864494789) (lf 8597100506931214) (lf 31864494789) (lf 31864494789)) (node (lf 17075330639) (lf 27938290748) (lf 17075330639) (lf 17075330639))) (node (node (lf 40185491) (lf 27690310686) (lf 40185491) (lf 40185491)) (node (lf 30700053) (lf 34145369166) (lf 30700053) (lf 30700053)) (node (lf 6128983214411523092) (lf 8174478674646052) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34557254353)) (node (node (lf 10347922430381574) (lf 114784) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 8740173357) (lf 16383603694648) (lf 8740173357) (lf 8740173357)) (node (lf 113245) (lf 8175441015762982) (lf 113245) (lf 113245)) (lf 17488499299514)) (node (node (lf 10488934797694474) (lf 25811255326) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 15696548432516) (lf 9018899852973064) (lf 15696548432516) (lf 15696548432516)) (node (lf 31247911) (lf 9019867294363696) (lf 31247911) (lf 31247911)) (lf 200999)))) (node (node (node (node (lf 9710085) (lf 219447) (lf 9710085) (lf 9710085)) (node (lf 14641550885) (lf 6767928951204904) (lf 14641550885) (lf 14641550885)) (node (lf 14114132489) (lf 17610473240584) (lf 14114132489) (lf 14114132489)) (node (lf 32407669449) (lf 9023440707180592) (lf 32407669449) (lf 32407669449))) (node (node (lf 88709) (lf 207215) (lf 88709) (lf 88709)) (node (lf 10703754299202604) (lf 27696602166) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 27836386959) (lf 8596276678510612) (lf 27836386959) (lf 27836386959)) (node (lf 34288293551) (lf 17623358165052) (lf 34288293551) (lf 34288293551))) (node (node (lf 29173822101) (lf 32257400876) (lf 29173822101) (lf 29173822101)) (node (lf 33200369319) (lf 16795907975176) (lf 33200369319) (lf 33200369319)) (node (lf 108231) (lf 12666411708452) (lf 108231) (lf 108231)) (lf 8813030826419378)) (node (node (lf 5513169417) (lf 26883428376) (lf 5513169417) (lf 5513169417)) (node (lf 8470158879) (lf 16799283079276) (lf 8470158879) (lf 8470158879)) (node (lf 6345578553394901072) (lf 7330466860392490) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 33881665))) (node (node (node (lf 10228231) (lf 206149) (lf 10228231) (lf 10228231)) (node (lf 16241464267940) (lf 8458428091505704) (lf 16241464267940) (lf 16241464267940)) (node (lf 29180138121) (lf 8601222870259720) (lf 29180138121) (lf 29180138121)) (node (lf 65919723) (lf 8598479728314418) (lf 65919723) (lf 65919723))) (node (node (lf 27829026447) (lf 199555) (lf 27829026447) (lf 27829026447)) (node (lf 16518490709160) (lf 30113579066) (lf 16518490709160) (lf 16518490709160)) (node (lf 15192072781) (lf 12664263700500) (lf 15192072781) (lf 15192072781)) (node (lf 15195755057) (lf 9023994757965904) (lf 15195755057) (lf 15195755057))) (node (node (lf 49100427) (lf 25818595386) (lf 49100427) (lf 49100427)) (node (lf 29209) (lf 16246159497252) (lf 29209) (lf 29209)) (node (lf 49753) (lf 16239836560420) (lf 49753) (lf 49753)) (lf 31254071)) (node (node (lf 14105727497) (lf 7892865451577374) (lf 14105727497) (lf 14105727497)) (node (lf 33849919) (lf 8313700577454088) (lf 33849919) (lf 33849919)) (node (lf 32542149860) (lf 13491852310570) (lf 32542149860) (lf 32542149860)) (lf 201607))) (node (node (node (lf 9808654857) (lf 217429) (lf 9808654857) (lf 9808654857)) (node (lf 14914706987) (lf 34136456236) (lf 14914706987) (lf 14914706987)) (node (lf 54367883) (lf 6204150870201358) (lf 54367883) (lf 54367883)) (node (lf 12814822677714988) (lf 9020693001832504) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 9716662359303172) (lf 27420301336) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 30700083) (lf 8953348987871296) (lf 30700083) (lf 30700083)) (node (lf 16522794081484) (lf 11429460593700) (lf 16522794081484) (lf 16522794081484)) (lf 32409246441)) (node (node (lf 38671498264) (lf 34143796296) (lf 38671498264) (lf 38671498264)) (node (lf 8202774059) (lf 28366108720) (lf 8202774059) (lf 8202774059)) (node (lf 113355) (lf 6485629070234662) (lf 113355) (lf 113355)) (lf 13238135866568760)) (node (node (lf 31321313957) (lf 7471615056047134) (lf 31321313957) (lf 31321313957)) (node (lf 11428729413) (lf 7329775102217224) (lf 11428729413) (lf 11428729413)) (node (lf 62245573) (lf 8390121199556650) (lf 62245573) (lf 62245573)) (lf 198933))) (node (node (node (lf 13766483841670) (lf 202083) (lf 13766483841670) (lf 13766483841670)) (node (lf 12118160657550) (lf 27694505006) (lf 12118160657550) (lf 12118160657550)) (node (lf 31867640517) (lf 9019862730960910) (lf 31867640517) (lf 31867640517)) (node (lf 14926257711) (lf 32779566140) (lf 14926257711) (lf 14926257711))) (node (node (lf 41758355) (lf 80926) (lf 41758355) (lf 41758355)) (node (lf 30689813) (lf 34146942036) (lf 30689813) (lf 30689813)) (node (lf 32939281045) (lf 9018903611069476) (lf 32939281045) (lf 32939281045)) (lf 34557252273)) (node (node (lf 10351222040579590) (lf 21246262296) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 8740697655) (lf 29985120316) (lf 8740697655) (lf 8740697655)) (node (lf 59095765) (lf 13491315439654) (lf 59095765) (lf 59095765)) (lf 17076903487)) (node (node (lf 25144679083) (lf 8458014432464926) (lf 25144679083) (lf 25144679083)) (node (lf 60658375) (lf 8315624722817032) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 15966568216624) (lf 61198023) (lf 61198023)) (lf 208167))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x689e297cfc46a1085f3b162979a182862e5ef83360bc41a718c81a61695f372ec869e1ab863218d823e7848a622ff8c597a1cbae7a15f332a38a617cbcbae3155f2b36f8c557c9c0b20ca5dfb01a9df97c8c58a5e6982a78a85c217d9806618862e7c7ce327645f1b04481817c5d022443d15e443427f09f827a00a5f132ed9e997c3d18e4585f0b4028f8678b5f0713b80a61078b720cb5f0312985357bfcfea45f901a14c5e83324812613d9e817becc962ba5ef745791217bcc42a7a65eef7b585413f2c9061fb48ff2e789e21f248e323f88e22ba4f8f3e38fc97bacbb60b75edb02c8a617b0ccb214d9ebf796911d79fc0a60c95e5b460901d162de7e7a79e7e162986260a9e5a17e97da5de9d9e16286b27a9c11a1085e7f16284625f6982a796c6ba610512b0689e5d3e2cf8a44a4f7f45f8fe92e4c4627aa458b1628b923dec42a7aa4b931628b922f082de019982a5de85fa17198627a198052e4c58a3df858a41398627aa84625f6985a2e49e5a5fd8bb66158d96772911a7b68f7a4009ebd789c06e2f382dd413cbca3dfc05e0b7458b3df980679f9eea1189eea41383be615838a5ef8be67898f7e60197da7b0858a7bb985a2e19ea57bbc47a7bac05e3df98060b88bca61885ca60a4f873e18ff17a9ded231b9012440cb623e29101413c42a79697f601782e22f0904e6165e273df98067969ea6789838a79fde7e6045ea71209e5a5fd9e7e604838a5ef849e126985e5d88c920499e83118841d3f4d13a3f45e7f16c98293dfde5a5fd9ea65de806679f9d9e0b88bb62f098566168d967a0904e3df84827b6841e04998421289761413c44e60a4f7f0cc85364078f7e41386fa60a5ed331b83f17a0de5a5fd982a1d7984179fdea65de81a201983327969ed25f69e7e7a098120e283be7b097be78998561829ebe2f99d924018ee63df8fee0bd807200a827e1b85e837a9977a7ba9d9238c9e817bade7e0b3859660a85e239698617b9ccd27b8cc7e3208ae97afc42a7af5edf31e8d517b6d7da7b697f579fded27a9977a0689e5e16798621829ec279f98117b6c48a6105ec35f6842a0cc9e5a7b05ed37a9977a0689e5a5fd982a7b49e5e167986217898121a298421d795617b4c466616982a0b3842a06880660cc9e5a5fd83fe101840a610875e7b48e3200a986201c85e2604838a0ef97be61584962f98d960bd85367b5cfea45f90197b4de5a5fd982a610875e7649ed261885e2604838a1a297be12594e97b4dd9206880667b4831b2df802a0c68b7e00a8e9608386517b4dd92068806658a962e18c86361a481da27d8a622df880e00a5ea77a99e9a2f2986217e98297b3d0023de9ecb40685397b1cbca38c82e200685a57a9c2ce60a85fa7a95ec30e283be5ef9e266158be60bc8fee3df90067afc3f231b847a6165ea76189e8738c8e59796c46e79698127a1977a17b9ea57aed1824015eaf0e19ead79ec3861359eb60b68b662da9e797adc01200583267accb721075eaf11b9eab01782d17a9de9e6185e4312b9e425f65ea309a86dd790c48213284c67905e9f2f29e9b01782e17a5c06e2f387e57a4c06e2f387e97a3cbb60b55e8b45f90017a1c06611b9e5a60482e22f29e836189e7f178982979ec326007841d79dca3a1945e7300888020769e6f2a7889979aca8e799cb0e2825e634579079797ce3216a5e5b01783ae0b45e5701b8bce0b65e534488fdf4578fdd793cc9a04c8421792cc863385e474028c7243fcf8643f8b61790d762617812678fcc921075e3b32d9e37400917e4465e3316785a20068b6e0b84ce72bf8a8a2d14cdf3378b6a3395e2f02184b20bd41932fd8c4d063c18e007819178ad79a60a85f25de57e778a97e625e895e4b65e2b5f992b625992ad612c26209a85a95f9d2c24b2896e4aa576b01f8be60bd575f04c8ae95d4ce324ffcbae39544bb4ff97525da84ba5f9575313484be5d453ff5f5975e1309849419d16a45b90654e0d3824db8c224ff50934549091789d7be5fd84865f6538330a8c1e4e04c6337e8c5f3188b663175e23381857d787cb262748a8a2985e1b0d383365e75e172c9899222b8949777cb2a7775e1321b88562985e0f3248d55782cc961075e073228d4d780ceea3b98b7d77fddc20aa889f09c8029224c89e28c889177ec9fe2f187ed323cbce0b84c8b3238c8a2ba5df7098826600a5df32a7825177bd0e677ad18642e48cf22888cd779c8be2554f132cb8a623c48ae9778cb2a1fe88ae2638949777c7fa2545ddb3b88f25775cb262698b022d05dd322b890d773cee2357ce3a16a4d5b32484251b6cd5e2dc8d59095c416107826a3258c9a2ba42470958a3a09146d71b68ae61b55dcb31b8cb1771cbda31c8d0d770c1fe09b82a976fc4fa0cb5dbb2eb8c4d76dc2760a75db3161862576bc1e606e822976aca8619c8ebd2a8cd7a35b9d31285c9ca2858aa227b5da7097829d768c1160478ae9767cb6a766c0660b85d9712f86ba0fc5d9306885a5) (ReplayFast.packedGroup 6 0x40c600f2cc81f27695f8b2c39f89802cd3e7ff600704480297c3cebe7c39031800df9245850c746390c62895fff3a18e8e2df5ffb2cb9fc22978f21799c9d2799506f2c989b22a58b4141ad06e41a5ff746690ab45490a976cce761999db17fcca823078ec57dfde027df5fef0979f9d7faca7a2608b3d7f9c9d62ba5f7f1b786e21659f7d7f8cc023155fdf76880297f6c16a00a5db72cc9db57f5ca4e2979db52f5c9d22f55fd317d9a357f3c62640ed16e40e5fcb34c89457f1cb2e3c88ae60a75fc32cb9da57efcede3b68b7d7eec4c27015fb72cb8ee23cb4a0b2748a09280c7ce2805fb32ea8cd57ebc9d228050ef43c90ed040cb2e34d8f2903fc0fe00481017cacbf62ea9f297eacd3e3518b7d7e9cd1a3498b7d7e8c6621895f9f2cc820a0a75f9b2c18289410d06e4105f97321841d7e4d18e4625f8f09d8b3276d86de07f820a1695f8b07382897e1cb1e3a087463c15f7f1048b7d7dcc3161955f5707281c200a50bb1fe8899180c586180484f213908b42e91864225f430829db57cfcbf63c75f3707e824d3f3d0f23f35f2707c9db5339cb26339427309c829d7c8c0460b25ed32a38b0e2815e5b2c287ce2815e430469e3f13c9e3d78ac0ca3facfea45f8f91784cc123038a61619cc9235458633b88e923c8585f38c8b7d616cc127c941ab2de81aa16a58572dc98430268325604d1763f1d0f23f14da71de8da614d580730097db2ea8c515efcb562d68d095e6cbae314577b10a8cd55d8cb76396562f3bd8d763424ff33fc8ef64579136342458b2de8e59069d82a069980616285c25e6562b321811a7cf54af7968fd91bec6122fa86f94e5cc024e5412f04b8ae9069c58a5e681a660485da60a54ab2de8cd54e5c0a60cb538f37a8baa300839e314531b31c84c204283f5415c4e2300839e79f504b06080a22985007068859d400c10a12c83f52f5cafe28248e37848c4d1bec33a13282f1069c1a62388bd658a9f425de875a60a862e5ef860a1ac86fa11797d91bed842400917e41286f92f5d62a58b9f425de863206988e276d879e619868e1d6982a18b97be610860a1ac9e424e597da4c68bd64019182415874e1d482963bd976213a985d4c6d31a4e382b252a8b062d353977d0862e5ef9842790962a58b977a18c81a62389db61e7986618d86d23c893960a59762136984e52b8c9261553974e3939613798573bd985d613c1267dc562b06988e260a977a162979a58a962e10a845210e985a5f6811a32186ce1b4841e7d8855e33748e31629e2a0699ed211d9ed260a977a162979a58a962e618984e23897da10e962e58a81a65de9ed2618984e23897da7d0862e5ef9842790982a18286b2400917e3f59f567c898560f29f357d5c0060fb900624191824159f7d238cbbe1b386d232188e233858637b4982a7d0862e5ef98425de859618281a6162979a1ee8ba60119f865f6843a6188fd645f90033fa90027d5586360a858a5e682ca7c885f60cc98566188dea2ea9f8d2f5c58a5e6843a2f583ee617810a13a97617e1ded25de962a58b86ce1b49f620169f817b4d85a60a858a5e684527d0862e5ef98425de86b20699f8a457900a7e1845e5f684ae7b45f8f3988c5231789f62ff888d7e2df4218b97be5de81a63fc982a162979a114984218286b27e1845e5f69f56400917e41287621be5f87162979a11498421d8922d7e0c11a0525f7f016814a04497621d882961d35f7b38c85a57ddce3a169507f437907d7dcc4da1075f6f3df8fd57c8c58a5e68b8e7c85f5b2db85a57c8c2ca7c89f597dacb6e2de8ce17d8c8ea2428ae97d6c3425ef5e872ee8e595dec58a5e6982a5de98567a19f61765cbae396577b1629d96162979a2e3982a6109f5a182862e5ef8be60d0977a3f5917e3fa90027da82fa7d580865f681265d8577b162979a5de82c97dacfea40082f27d5848213297da356985d7d9cef6570577b162979a00f977a0689e5e60a9f6317d98617d7c8e62ba5f5b069858a5e69f5a5f6843a60a5f5b60a858a5e68452616811a3219f4d7d5c4ae1ae83f20fb8b5e00282fd7d4cc6e32e5f4f11784217d2cd664145f4720080295fdc9e21f141a75fd858a5e681a60cd97be0cc862e0d99856300832a02b80b2008962a58b85a62db8e3629886a62a78c59069df220695f3b00885a5765d79a168859e38c81a261885fe5de4bd731c9d95069d7f65ef81a61259841069d7f62f5917e3f5982a162979a11185f66188e32069985a2e682ca78a80466138bc627f8e61069ce32069858a5e6962a58b8bba7ce82ca78a8ba62e39d92613985618d806a27f9e121fa5f3b2ee858a5e6802e011803e613977a27f8fc92f5d7be5fd8bd67d0505331a8cb12f5d0524008fea162979a1829f3a0bb8bd62d58b5e2fa9842000800a021985e5d89f460b283f63f697da4608c9213d812640784261ac982a1d785361d48d623bc8d517d1c58a7d197997d0df421698e32618858a5e685f660a5f4711198297d0c58a)) (q (ReplayFast.packedGroup 6 0x2728a863cc865a3ce8f3629d89ee27c8aae2bea1ee55f958655ca1f326b8b4d87bcb1e39d865a161872e879903640f903240e902e4118e2643291624659c6a18186ca3b08f0e1bc8ba631c8be244591023f961eb55f914a55c4a772c78e7607989ca2a190b64309dea40c90c63e3916629d8ec2209a1e655f958641b956d879c72e76c61e339492e1825cae682561df28e829d876d3264d7932e39d8a72394a0857f3d35255195fe55e81e639da06a1cb85867f39195875deba4076087821a069863c0ee1a481fa77c5ed309aa18d1f6c7da0759ed1874cf8a32d61cf34d8f25872c59639961c704980297c1c1267c161c320790c586fc9a234e8e1986ec11a10761b734ea1b3265894d86bc09a82061ab16980260068149869c56e1e961a334d9dd9867c81a3b0619b28c8945865c40e0c48029864dfbe3c7618f3b886dd862c4e6355618710486e1860dfbe3c8617f004832985ed0823f961772a6909d85ccbbe1f9616f2048a61427cb0681848cf2be88ce42789e585ad0ce46561672eb976276e616338b8e59857c1f603e615b1fe8945855c1fa094615303681f6092614f308867a3b2614b03b8245851ca36297824905dc0621f8416b05a817600a5dbf0299dbd850cb1277d8289774c9967744e3f1658e3d84fc8ae255613b2f387ed84dc1f20a96133297825184bc1f2094612b07da0a1849ca422ba6123295895527ac67e3af484f1ef8afa21389e9847e03627b611b33a8f01845c1e61988229844c0621f9610f38e9d91842c1120526107297829d832c99e83261032c18a962d1430b0c28e9630560ff01580f583ece923cb60f702480f583ccee23c860ef24380621fa60eb10386e1839dda205260e3289909221260df2df88bb22e8d1e25160db31a8b8630b8cb6800d0f64425f877e1a00276a60d709d82a9834c04e03d508b42289e5833c04a052801e03d49433228942230606719ca065832c7fa25260c704e8029247c7f624760c3434910982fcbba33560bb2968949080c20e080509f42790bd77bcaf23949ded82dc1fe00a60b32f187e582be01a2794e6b22b8945397ce6a2db8e5d81bcb062d160470b294ae15160432e382c977bcb1677b89ed7f2c1fe06b5f4b302832d79ccc8a3555e1b3b58f0577fcbb21f95daf0c086515daceb6288884158bc8a2246518733c87423c251830c0864545fc04e0158a0545bc20e45ac09e29842030808029457cf36810515b0049e71454cb3277f51432f6962d323c05e3234a7729d9dad44ec5fa81b512f2679fc9447c52281151172e99f2143ecb867d250f30d29e192cfc35a5da49f327289f1247cb1a24749ef27289ed279c9ca2794b172c58b3d3c1cb1e3c1429b2c882993c0cb1e3c04f0f2c78f0d246cb1a24649232c68921432d0f2432509743c9095003d15e0034f9b4578f99434d182434507746090753f6d1823f650f7460911d427d15242750cf45b90cd437d16e45a4e274618e252add1862ad509b461909940bd18640b50174619015418d06245050db4189115420d06242050b343790b13eed0de3ee4fa34378fa1417d13a4174b6345f8b61435d17e44b4fab45f8fa9389d15a3894b6343d8b61434d0fa2d84ab74368ab5289d0d228950cf4338a25432d0d62894f834328a25003cf8200360ab2f982f97facb167fa4a032a38b0a28060a707c829d3c2cb1e3c25dab39d9da97cfcb2e7cf42732cc82717b4c9d27b448ff01088fd776cb2e7765de72ca9de538fc9d638f41af27681ad2d3cb262d34b472c98b452d0cb262d04a132748a11281c9d22814a0f2748a0d252cb2a2524b532c98b51253cb2a25349472ca8945254cb2a25449572ca89553cbcb2e3cb4f1f2cb8f1d3c9cb2e3c942a72cc82a50a7cb320a74f232cb8f213cacb2e3ca514b2a5914979ec45a79e5dd72a59dd5770cb3277060a300a9f5607b8249827cb062d2cb262a58b49826cb062c98a9626c8b450aacb320aa5da72cc9da5825cac20a260931ff8a61823c022076608b09d82a32cc82a1821e0023af607b2cba079820c04a03c607f2dd8c5181ec20a7695f3f3a39f3d81dca5e09360732ca87fa298606f17b85fe68e5ef70d699bd463c862298514b2c9918d41edef641e508f452908d463cb022698b45419d0661e6518b3b191624638b1e4628f0581aced62c7872e3a08f05819ce763b149eb27289e9818cb262d2605f1fd8849452d16e45258632cb9861816c3825ea6057091824a07e869d7f2c7fa7f260532968249813cec633ba03f80f9171812cb262a68b495f2d86e5e983425f250a346390a1811c52e48f60432c78e7233c8db63c29f924514a032748a01796c9d2796603f36d914f454914d7c9cb327c9462b0ba862980ec99e77760378068ebd80cc8ae2ba602f34d8f75604d8123af464b13586471918a5e192602b3d687a9809c1ce07e8a9209360232b08ac61b75f432cc9f41807c936063601b77a9165805ce523af5e6b2749e69411d1864116013012814940cd18e) (ReplayFast.packedGroup 6 0x1b5489f07f82a60a8820622761f77ff8f2987ccb0e76981fe0978a3a08182a22818112018802987ac05e88761e70448189876dfbe802cf228028f25870cc2e867d0da3f96117097a0b72c48289791cade2435dab09d86dd181ca3a29688950a6c6960a686064b89e4682d8e5206e8af227b9dea459868a49d9daa3cc8f461eba0e315b92f182dc696473608f3ce935d398cb7a3985c5b1bc9c597f3c1ea7f2e06a410a1e507fc26e07f829d7f1e17a1f05e470a692ed71ecf3215887ad6d4c26e7f256e36d4842e6f355f307f9db5563d326161932d55ecc2e03295773e89111547c93626f49232288921545c5a61b753bf2b78f254cec20682d50cb29c8a824ce50b73d790b53f0ce763f050b740fa06228d8a3a7f1503740d92f540fcac62b0a1063c850373cd92f13f1cb0287c4b1b2c687f68384b1f4248a2529dca9626c8b511b2c17e0a8429b1a286960a686ca4b88b1e2c1882639485863f181ba3978a753f1ce522c78a7227c8b06209865a3f190362be93be1ef89e642d90324bf860307a860140dcb062d38a7227289f240d8e764bf93422c881ea1ca899276c934a40f87f643253bf2c188263f190372d2933d3f1cf323d7a1d92c7cb0620992852bbc2622308ae92abcae63c84a7765d859e098828927ccb06233c25e0a2482709a82891b2c68a49d429b0a686ca1a288264f2868a1a5882649b82b24c948271a586061b28e5e1a2a11640181b247f882657c82b24d448271a5882655f8e52161872a71e48272bc81ea39489ee42d90320ac932e180c72a76c429b0a68f5e1a58b068188a662d286ca1a281b219691fe47392764b88e760788b2239486024ae46cb0a6869687d9fc10a6c29a1a58b061b28f328188a96299868a84581b28788e5e401865a4b9882623395fe4d7955a57781e616196e218048cf0a68b061b28f322d3895a8188a96299868a8788f3627c9546554953287c9c8654e88ce54f49f31a286968458e5e0a686ca2c181b28788f3627c865a3cca0622998a962098ed6401833229d92e127ccb063cca0622a590062ab935a01aa1f21f848274b9951e563932e55b957a0798b1e18046cb0a68b36397868a84590061a581b21969fce29c92e61b2951e563932e0798e522c7a11e1808afa87a956d1b2d2e68768e5229ca11e3af8aaa458916640c9f9277a89f21ee8fc609786ca556942216181e61ca86251b2cf0681a873a4f2429b397868a84590061a581b219683321b2829a181882639d9fce563a19e55f429b0cc868a1a581b2845900639786ca196829a09786067f38aee5828e523b5a1c12bbcaf288246cb1b286064e7954a4d5960a57c81e63b5a1e6394903629d9dea2bb89ed4e7cf3a4bd46cb5638f3a55f429b1b2829a285d3de4cb82b255f429b0a693265568a16552429b181939e0a695f14e7cf3a4d782b2508429b39489ca39d93565829416079872e0a646cb54586ca39d939d1b2c6ca4ef95794e7d5164e79fce4ef9415545dfce55293bf2bca20d4e7c1ea1caa2122aa939e4658f0687e539f40e9db14e6c42e11284466e2534f10e843e700421306782114cac01282350c3019902f2f282e13f3cf0e3e3cf8e1d287364ed4f8f4e6873a5304f0f3b0872e1d1939d3b0c73e1c987424f84be300580260764a1729f8e720ac93bd209d52239c95151b2e2064d3951a4ca95764f59582394a2267e1460729f934d180c9ca28590b64309dea4318f8e459822a2098ec10a6c25a3b58b1e76c858640d903e40c903a389902e4118fce4329162465860218186ca0a68ec23c3931a2e38be279153bf4f093be86793cd545d51a5459522867ce52886608701a87ed3f0cf368214a172728a1627ca23a08a8fc23e390c645ea19d88ec81e20e90c64588ec14d3ca722a1934d88dcafa27b623321e885a298622f2ff8bfa29846031bc860188acbca39862272aaa11d886cf3a886622310b91157f4c43a1119b4d468d1a28889fd271b622317285d269d51a36ad91a2755621f2f0847a0b852e739c92e5886caf2847621729ca2033948afa84761171a5805a076819e76d81a2880a11609a868a1b78ece4b891fe4bd92764738e527e152e739d927949ad2e649a874647c621388395f24d482b2503620f29ca20b8838e76882620f29c955a3948e72847620b394a11d881ce7239d954d880c6967b481a287b61ff38d9d9187ed5fe2bc9609845cf321a5826a1eb8562155805a07680260689f971b79e0a1b548cf1ef88cd721c9a22d35c7f11a9f95468c5c272151770ff86e1410d0424684fc72728a72870955a4d7958e39d81e676a8586847916245d96e271f8af22be90c63f1960a579a116452881e57761c329c8e728478ebe2bc8afa458916645d9f9277a8fc63c189f27e48b1e272a1da870a06a84581e687a90c6207956d870cb1e547954a54e873a45293ca54c829e077a1c208a61f707fa1ef01681d92abcf324d4935e4cb93263ce8f3616193564d69c7e2d3906e26b933e1ef934129dc1e6))) (q (q (ReplayFast.packedGroup 6 0x76bce9207e869276b626f05c9de589ac1f60378249884d6ca86b8bc687e87e5880c40e0ff8149250ca822be87be394894186bc1ce7994e632da8e61869ce923a185a5819ca962668b45817ca8606ea20180dca322d1419f081819e00a5feb3088c1e4c353cf1bf870a4f3561346982b647154df58494dd7d3c34e8b15def29f9ded213ca6e21353d31c593d1461ce82461534f17ba2e13e3c42e4d34f0f3e38ef23c34e272a1a065273c9ce389567b2bc96797ccc39a86b5c1b2fd9c19084c0960845cdf324a26d71fc05289a50cb2a190c944bcb2e44b56772a29675719c68e07ea2ad3c1ce723c150eb254894e202a21136edfea26090ea4538db9712ce8e3a19fbe7e98f256c9c9d27cc494380d89e504ac9d22c38aea04a8941674d9d26c985e217d9a496c9dc9a75185ea69a59d37379aaa1769d455b2cb0e5b257cb2a28afe7eb56c75b197ca0d683726745a9b1d19d655f0c3b20b657b327d8a615b1d86e6c9833e6a650f35ec96c643c99ca0d897c1605d8166915aef1819df168bc54e1e957fb8a7847d5d1c29a86956f315a87b55a9ce925a956d76fd99061239b7d5b2ca926bb56c75ec97fa684833e6b556b30ed9e8d5a9c1fa29856a35a896a669385c272756a716d85b269b56a368b9c4a1769c655a7c2e215882dd5a0c11a7d3508f25ba05e4238db959eca6a2c556772bf8a05599c126324a2c9597d66659d96b2111965d59dc4328ef56675b0966610e96a54ecd3b252f56730049657007814952ee3ba52e844611496d552ed66611396813f2c0622ef8fc952dd6725bc84465b14d2f5b29675348cd2e3488b7d4ecd4b633b94b93f3d28a1ca92793b0cb2e2cc8fce4ec96563b0873254856572cb8b324ec8ec23f393cd590d7465cb84525a356330469c7d585c0868b056135848dfe5a8968e0cf9641584d616595967a0d69611585d69e585834258c569f0cf83725a756ff02680f1586e36e58656cb5b284465bf63bf10b966d8eed7165b0844a59b63b70e98e118ecc11a10563af30083218eacbb60f080520b6637b0eaa3798e9c0ca8e8cfa23f8639f2458faa056639b0f3a39738085818e4cb2e2c98df23dc638f24592d98dbe36e58c836259e636f0d9a36d8e2cc025b3638730283295b3cde25f6561b599961a0dc96cd8e0cc020ca637f0268092141556748087064a253f355993f1544c73a544637b300a37702683298dccc6e0fd636f0df961178dde364c654ff33b94fd57acd0257a636b30283215a4c0a60c754df5379692586833e59954df53783360d29611537d6160d89655533cc6a32d53b32cb8b323f393b253794cd8d9c916771636359b96c20cd96998d7c04e03e635b026831d8d5cc020c963533ce94898d3cd7e14d53b71c887161c293b58c6cb2e2cca31a2cb8b328d3936a1ce94658d3cb2e2cc87061c293894f4c7461cb93d18d2c07e8c455671ca95658d1cc0a0c9634340785398cfc07e0be633b3d396098cdcb2a2cc81128bb633331c83f58cbcd7e8cacbda30b632702184ce8c454df1ca94dd8c8ce263e0631f15a8f654d8d42a50d873a4d8631b51493661c894558c5c22603063132fa82f58c3c10a8754fcf2cb8b323f3630b04481858c1cf3a5806303032a2ff3e690218bec2f68bdcc2e8bcd0da3ff62ef02481858bad1d248782b246a62e73029e7d8b8c5de1799a718b7da7a17a9d65084c22e08462db04984ee10762d700d82c98b4c0b202989498b3de5232d61d731c849214ea1d60fd62c7021a2c58b2c4f610762c72f9a2c3126853a7b582f58afcb562d78cb58aec0ca8add0823e9596f8ad996e17c9a258adc5c617099358acce723cd8f018abca9a09362ab2978f218a9cc7a33462a334a8806251519f2c288ae2658cca1f7890d466c8762ec80561fa4a1b466919e42a90ee2468a1a2c5629f04684258a6c0562ec88761f9530719e866619f93058a5c56a1538d5189bc4de1075aef0738a055e7d81669199ca0d4979d605d8160ce836a5f05817605833e6bb57b35ec83660d3837e5e057b389b83720d097b189be26e5e25b436d09b86699842e6ff5b436d0843211199ed6d0da1210e9b418a4cc9286e628f00985a58a2c2964e062876ee843a6a862830d0834e6815c1b36f97d9682da0a7069a7e1139a59706c4461129cf5682da0a70684526fc51b346c82b2477627f0a686a589ec4de89dcc92106627303980da00a626f0d699b589ac3b20b462672f082d576fcc0a76f62632bf8a8a8184bfb2fe8e99897d1ca25f91bd896cf263ca8e8e7ef5e1b39c9e19895c9b6894ce1e24d8e0d830e0c230b61df0198a11283cac68778a0d893c06601b8a05892cb6a35562470cb8e8e3028f2d890cb0e7eb623f2c3882588ecd4a776600707f9da609781d6081a0060a84ab32ac8919889ce327a15fdb07fa1f2769825e0a881d60819fd9887ce5a2f18a05886cac22b186e1884c8be00a5e5b2a39e59883ca8e226620b2dc8c4d881cf5a1eb61fb0168062281610f1b8a10e) (ReplayFast.packedGroup 6 0x231864e1e88b0e20981d63d8a456052811291a648319fa4c591bce724bd646b4bca46a19f91cd91ae4ce91b645f2c989d277f97ca1628bae230a1622ba64472a28b26274821221a885e29897ca4d4ce2a3968b663a64fcf0c7832202b9e1127addfe85997c924bc6d618b90f2481946e3079b41193e2623d88f5e2a28ce62c98b0e274828e231864e1e789ea3f381d6935868a4d4813624b97ca789a44611fa3d608087e681987d6214886a759863e3a58e8a02d8b7e100818d1f9c9ba1f980fe2028b6a298a29e18f817a02d64472c389d2927492f0758b0e274a482499858a90d847e8a7828224ba3d54d4c8c633782d249088c632a9352786dd469119c394d4cb0e27492668394fcf2c38a8a19388c61968bd659d828a2f1a1fa09987e659d8ce62148a8a2f58bc68988f5e2778e5a38a9e1e07782024d492e62a18ebe4588fce78664471119aa9734ca8a2f5a0b259d464f339895a8988f623d788c61e8851691781d607192f29388562153864e4d7932e4c58cd24c8464f158a2623d78f6233992f2935867e911864e5f29dfe7348c22489464f153856244a858a90d864e1918b662eba29679f96a291b8d6663ddcaa0a598f5911e482911a46a7289a5216a85c271364e32318cde938931e4d7932e32a873a939c6f273d64e319f924232a9c9a937c6f24a1645f8988f623d78a8a3398b262c389d22778bd659d828a2f1a45e87ea1122b982629349dfe81988528398562153846e1b692f27978e5a1938e2a787a4de07793534d493267f2935d937d77e19f996e5a88d66725464f7978e5a1918b7638a832602b864d935e4d64c9a4db4d79fce4cb64d74b98a8619f8ebe45890324a1860249d5e1b7e492f67869285934c86a45f87e5928e2623d88b262c389d292864cf32a9241932cbc684464c719e931527ad60e4d6958639c8ed62a1873a3c1919643789e9930cc22457c74a457422b2a181e208a64bf04c8425759c8026c959831119aad649dd660a599252a9cc8610848db1648319234c8d22a988d95dfd77e6604cd3308873a4574c833208bbe2ba8eea33464872db8eee9215dff2199dfd92eddce2ba64b715587a192cc26a92bcee21b864ab3d987a9929c6b6285492f0c48aea230892e24a850d928e4825f2a49f2ef8c823348c7e926c2822ba4c832ef8c82334649715887b5924c5621e8648f2dc8cd1922c54e1e856f33d896f1921cb062c9a0e5162cb6a16264839119e85499ce2e3bb8b6a8584fcf3f3873a1d1926591fc09203c601b806a14d91ecf5e1ea647772885f2694647339d8e72513555739d95555dfc21e089977d91bdcae0a598f991ac47233764678868825918c45e7e0645f2f1a446396645b3a48f29915c476337645328b8ae9913cb2e793811a2ba8ede108644b2ee8bbe28464472db8b7a3345983660821a6066443200889990fcc86106643b0ac91cd865cbc20b854338659431101c4061b864372f282dd57ecb0e79a95f990ccbba3955b4f6e59b4e11199fd90bc80a255642b2c38ae9909dc7e69d642319fa05d907cb0e887e21e799641b05e80294d4d32e88f9351905cabe2b88289904c7fe3054cc73318b7d79dca3679d640f15787ad555ce72555419f0979da60a88112067640b19e9221901c1ce5b28a927e280628f2a26a77d640301287a2194a3ff0e6a3fb02680f9472d1ca47e63f72f28e598fcc6d618b85018fbc94e25587fa27163eb2cb8ee25d786e18f9c4627a655fb7a58a1155ac66657e552f54b9fce55a52b725d92b586bca9286b51cb4ba82b247263e3073a3ca55bd17e092451f147852a4979b564905523394956d4f8cc1e30892114f3c7121c195214edd3b64f393e18f7c01200581818f6ca9626690b914bc52e14a92058f5c1c607580298f4ccaa56163cf30d8c427ef61ef87b82896d1da163e39b4571ddbc2751843a6aa5b573b89175634ce7639c9529629ce5256a517709a91751afd90e629843a63446b71ad9ba671d86be73d46b78f39b8a1ad9b558f3c6c21ae9c6171cc4222da82e12bbc0262768aed66adc7266a85d675963cb5b28a9282ca1ad84aca3a84a63c713586518f0cb6a2dc8c598efc1ee06b607728da0758eec1f602d636f39c8941704dc121dd87626fd9c0a278995d704e36e1e19c1e65889e2704636f6629cea2789cfd8b8dcf673a88ca73b605328ca0516fbdbee1e0878a7035bef6fb87867295bdf6f787821db878a6fc5bdf8b89bde1e19c898b8c7761d89bd98b2c80202d53cf1c193cd8b1c89a2238bb21fb62c32c38a9288462af024a04f01280f9805ca9e092824e03b869d7fdc2b647f508b29ca0153c2ca9e5b281ce21a82493b2c97e25992d52adc9ca2be8ab5210ce7281340d74228841034c0d200080d53aeceba2878ec9213c97a307884d248ce7233b8f0a7fd892182bd5d68ab955155bcafa29c956d80fce5229c852e308a03e853556f30787be82b8ec954cce5229c953255b95fb39d9f0e18055db576955657ea2af39d8941)) (q (ReplayFast.packedGroup 6 0x6c81ce461884d457de120ca503b6a59cce0ce9b21334cb66923484f555915d064ca9a093824607d819203a9039064c0e62a6824e07da04e09140e738da1763d88f5e0398192036931603b80ba06c88c62108e5e337931e1e883b20f399d23348caa21394b1064ce36039900607288c62108b062a6a1763d88f5e2c9825207781928199322311a49239793260b887a215586da2318cde67496a232a93b14c8c1f629181ca1819f568218136193a0e5064ca9a09481f6072a1763d88f5e2c18b462c993227d589ba04d8a5a291a0e6052864e044819277953239248a9a0948a46072a1763d793220f982e2767a4854c8ca9a09481f629681ca85d8f623d78b062d18b2615589ba77d88be4c8814a5a781120f89f4a25548bf22f9f55334d5d249a8c1e334526b0a392694c9d5525619fca583532307d8a461939f5622f8ae94c7d55257d866682b40e72a6824685480e640eddf67e64e3785d8f623d78b062a68b462c988c61a381fa8099c660948e5e0728e3609a87a2915a4621b586e22b58ade3ba903a4c7a066037885e2988e961909e064c8a462153a10a144532385d8f624c585754c7e2ae8d789ba900801e0278e96052a296255503b1a387a2918826a1b8a02607ea18e0ec83ce05da4022f48e967804e3771981b21a3a02685d8f623d7903a4618e354c5c1367d5518b1a387a1461d2e229c8e5288d9dea459a14e489515f57da40a885503b2a69c6607081fa1a382521e8839a2344e37397949257d9586583867a394873a72c4cd38b79ca9320ca728474a87004814927ac112248492f11b9c7d248c09206048d319486463a285a9210c1ce5b2869609180ee015a3c91f9c29a925406b01a92ee47388d23588b061f9892e14588d22c18f5e1e7892227a8a968198b4625692f62a192264b78c221a1884127acd62231817631792e227a92b9248c79e3d78b0615885563208a968198b4625692f6497874a2484c83231851638d817632092ba4978c1e4574c8357f8cd2577492f2348d622c18c821f9cb4a1f980fe317892d1f9c29a1f94c833d787a21968c8138dc97a4ae49234b789224974e2701ba139248c15224849eb30787be27a9cb5334c7be35888c633794be32a9cba27ac21e089884d234d1ce23489ea4bc8b063d8a09a2d380fe380892f489892e4ae49eb83888d347388d219689ea320d2f639ca05e4b849eb234829a2c18f5e2d280fe881949231795d624bcc2a02f9875234d2f23d887e719f8e5e8789ce5165ce723b5873a462431b2da8b72314420f01982dd075c882317406b23189d20758e424bb8b262a2a26233997ca79987e609a820e1e798160c6859601a91cd165de26118868a843406b2c3a2621e7865a09a88c62a28f622c989d239097ca3208ce6799806a77f87ba2568f5e11fa20216592e607892f649792761d29186464919642690de40e88d2389862636585ca6fc45971a2822b4bd92264978c221d282290c6c26a01a9dfe323814a7e0801e1b5a10e18c86361a28a6203c885224b420f2c387e609a88c68988f622c989d239097ca3208ce62568f5e60587a2145831a4d7820e158854e4c5a4c24c8420f323820e4c7431b1f9a2621e888c639097ca2a29e666058b0e09a806a91886d61b88eea84385963d88b262748c8289888c63398e425f28a8a799806a77f81c63d7867e27a8136158854e0c687d64f892f6497874a72a49eb3908c8e93399d11f9ce425f28a8a79988c627a98168988cd21e7865a339806a77f8f623d78b2691181361f9932e4d78e721ce8ed63c19196437903a7fc86024cf932621a868a38d9e2643c93151f9c1e21f99e261a288d91f9c136799806a77f89d211f9c161a282028f587e621a8e3643c9225911d24232a928693992f61ce9285705c1e22364cd36058ce6256a2623d88f5e1e88516938856215392f64a19226334925d605e262604cf624bc49eb3908a8a9289e65236d2f64a19fca49d464f2da8b6e3bb451b06885a90c3cb0e2849e6a912a11108ac51a705420f32a99d1075cb0e27488c64bb8b262a2a2623398f62193826a20981d6236879e605813608a84628f586d6843820e18d9d66298880a26e422b2c389d22c98a8a339a2623d78f6209a8826075879e60581360c386a691b822a317a066917422b19681b24898ce62a28b2627a8e3608a90f138dc63a18f9d668f549eb27489ba03f90f218e863e8f5880a298430f2c389d22c98a8a339a2623d78f6209a8826075879e605813619681b20a3868a8f589ea819a446200a45e0c383dd27ad2e626e89ea202830e0f7822b02e91ce2a1981208a430f02b830e7878e9a3b98e361b758170529f8200786d6843863618c862e1a28a620b480f248990f22168c5d236cb0e1938826075826a8988f623d78ce60a388c61e8a4621b886d68438ade3b98eea91a8136158854e11b88da8f58b664bca29692092263089816819818e91798f5605e4824bc89ba27a80fe20298160298955605d226308981591ae262) (ReplayFast.packedGroup 6 0x8ef640b3258421713e40a68c9c6a1769c4d902e40a69c85b6728640b16c85c26945c5b1619c59901cf5e89864031a3a0258fac25e84282a98f8cc8631f86e18dbc946253880a06062df021849a0bd616f09782a119bde1285b441b325841918ace7619b8629801c25e57c8826801a1ed8a5d8623a484263258f1d89fcee23c7626b2eb822a316623706e87c5661c83a1f043ef04283ed119c466865593765f998617d9935884cc9a10761cf09a813a0519f95824c17a84e53cf89f86a14edd3ce4ed427b09ea09138fce8a38f61b72a7a26986ccc9a92f61233a4a181846e1223ca47f31fc8a22846895536ecc2636e614f27689d6169613b22ba42d84ccf5a8735ce77399f7d847ca5a19460eb72f883a735558730f9585838c05e43760d328e8655461cee209a8b2e1b891868a48a427ed60af390a1ae629558730c8b7d1a0c6825614c073018d55824c5928ef608745b80f9817c8ae253506722b906625560370c1a3b980cc8ae86c519f2748b2a22b89968a8919d80bcb2a80c601b7299ce21109b757fccb2a22b89968a89dd23328cc272a5fe722ba1b57f7c1524b75e6b23e88ea251417305ca419799c8de2ba5db38ae87c1739c3161435cb730b87c272cd076442552f22b898e856519f467952d72acb7e7809fe5512d44a3089551096ce520965c4b29181f67f75c1707382456a6ca3684c59ab09fa0ea00a596f7128f214c2c67e19e9309634d0623ff46c701982d1180ce761b1860155aca7239495694f3c7224f3533701a9335605c34a8d2576b8f59e695d8cbb231448471fd895e211575f029832918ac1ea1cf86295cfcbbe2ee9fad538c74a53856a32dc8cd55a7c09200a517b2a6917957dc4c20fe55df4b895db4ae87be4b3511f23c8175236ce92236452f447852e48855cf02981814c7d31e34c89a22af8ac22518a563c755a33a48651555c26a7e2517b2c09179544d32a834517b8128b4626b8f69419ca3e2ba47cf1f388913aed0663ae51630ad92c542fc1ce092509342495c630a9479424cc22307946941acb02264a03639a50332a68b45064c7da064a3d53b5c8b21048c9d3adce5e2b78ac285887de2ee890d2f5d0623f949e734da0f924cc3ca31747d73d58fc5189cb2e3a481fa7ed8932298425b25e8eb501ad2ee2c195da2a688c601aa212096406b01a95da4bb8a9a2c18b462c980ee09689d21f696ca0738bd63c287d6854a16277d8ed501ac626576806a231869e279825a3afd6ca8f281ce0158245279c06a189869e57692ee2a68b062d1825a5b281ce21a82451e6c57e6d58581189c8c64bb8b065768a9a07e86268f88259189d5da4bb8a9a2c18b4607e8f0a096c25a4b8451f1d19511096c25a57692ee85d806a3da806a189825a14798d257692ee2a68b062d195561e6451f57692ee096a17601a8f6a57692ee07e8a9a147865a09480ba09381b21898afa29c89de2c18b46256806a26c89a262989ee42f909256487be21187f6568479b29c89de26c98a63af916677a89e61ef9591189c676147c25a57692ee85d806a3da825a57692ee2a68b062d189b24bda36e4ae425b01a92a23948676573825a2be8a7249d8e761c481ea8478ebe458917a40c906a1899db217192861478799573d2ee5768ab785d8f564bc425b39492ee5768b0685d8f562a68b4625692f23ad92ba3a48a722a68b462568b22863a06648992de80fa14e2288cea459a0fa7ed8ece4a1825a2ad4eb72be87be3078eb5555c66654949e729c8afa27951975558ae9464ce9682450df1189f81422c42a83950473a49fb53b5caea047a1293adca8257346c740c9162422459739c825a1ce8ed61658f06464919641190de3ad85e216f86c5576c06a4cb91cd574ca962668b414c8ce924c855cf27990be77a90924599769561cc223ae55573b8a3ea550c6e254ccc9a230552f7808ae9548d71e5b6844e5cf55172a587fa266888d52fc06222354b32c18a8a87e9cd14eccbbe2ea88894cfc3ca1ab532f0ab92a14c9ce9204053233d581014c7cf5672153173a48f1d49ac42e69d51875d782553a3cbaa3134e370c183dd250ce8e3cb48db3c8a02e3cb484f2c38e5d099c80e305422b2d99761064c20275940e765b9a3a71185ce65f406b01a92ee85d8f623d78b062a68b260a388c638d80e619686961e7a406064826a209a10e06c81c2072823208e811a828822a819a202063a2ca3f389d62b5951508ac26631788c68808229099d5565768c5e39791868859492573954230a9a99064c8c685d80e690186961968e363d88f5e06481b221392e229c8afa394a21627ba01a91c419385d8e362c18a9a2d18f5e0648266220824a07788d9099ca9a89a9f9a099826200a804a0188606092419385d8f5e3d88e36039865a231a40606486963179f9a098859e39789425489531250d5d249a8c1e66a419355595da54b894257d40e723180e62c18826072826a38d81921e8518739495f5064e46284340e738da1763d88f5e0398192)))) (q (q (q (ReplayFast.packedGroup 6 0x3a82827cd8c0503aca9a397860285d8b0670296da03a8f5681b8b2e7e681ca07081be2ba88be22d825106fdbea77381bd180e1763d780ea3978b061a48c0619696da3cca06e2cd8b2e7029f9a08c9da6707876254995aa4fb860201a95625668ee27994c0709a82620a0859e91b9969214d1e201a9291045ce5250340eb03aa1763d78a9a2c18b2e81581ca07081ce39781161a7825222f9dce6f798a66fa9c0a06fc5b26f5419b4208fa603141172a6a1763d780ea81581c207281160b4819a22581367d1419b85d8f5e2a680ea81581ca04582d20738e5e0708f5681b813600a814626e880a0668925045e1760458a9a03a8f5e81581ce070a06e3d58e5e06f8c5e3cc8b062cd8b2e0a09f9e8789c327029a1e4e0806a17090926f588de92e41bf5b696be17d9661045ca9a85d8f5e03aa0560738e5e0728f562c1a06e452819a3a481fa2cb8926464a232214880282881367688cde2f49fbd03ac11606c9f9a06f80ea0379df5249cb2e5a948131a7a07506fc04a03e811606c8a9a857a1763d781be1a78e5e7d4819b87896d9045e06e85d8f560758f5e249811606681be3978c0601298a603e81f60a9881208e9bdd204c8126594c070668926045a06e85d8f560759c3265a822e0a993820a59c1d066e06e21a96ca0668e5e0a0a1e265a419b2a6a06e21a96ca2178926045a1763d78b067e68e5e08b823a301819a6f798a5066cb2e5b69bea3c48a622b78e923c69c1e0669c420a5876e13493a1249e06e8ab80ea2668925301c22e7694927044a4e1048c1220978185204d3820a59961189cb665a845ef398a0bd066cf2e1438c0e8dd4117045a1762a68b062cb819a63a8d463528f1a3c585ee18981ce092a1fa230462785d8f5e6398e5e63b862662945ef593a06e2a688122988236637822e62181be39785ee63b4813217809e20448c32c188bd06fcb0681b8a9a5b2917e21a88f28f2419b045848285d8f5e2a68b0681b88c263b8e5e27796ca073a41e2f18e32636819a23ca4d1066d88606682165d5a05609180320cc81be3ef8f7e8d298b20e285ce62448c385d8f5e82b98e6189c76263841d33e880d1045d64e85d8f562a68b0681b8b2e045826a3b886262ba98e27e2828a04788de39781ca0709c4a63b85ca6369d928698b7a2988926230411785d8f5e2a68b0681b8b2e0458e9207e82a659398e60748e5e63b8c0662994da1c193ad301d8a61c687024f741d307e8f0a80981ce07486928218249045e1763d78a9a2c198e684d98e21d894c204581c2073859e39798da17298ed045d8e6593828a2b9811630198b212b84ca62f8d5a63a54c353493a21ca94c5301cb2e891a1523f346c31b084ae18694c1189cb2e07e8e9241186262988c8a30148bf07b9c4922dc1c207280ee036802a22f88b626e6547381857989dd862106a2763c765439508aa27478d6674865437499d363649d413e3e5424e68f8e6ce65436819a6a10d99e194fdca669d833a6c4653b94e8eb23aa9d3994edd563ab9d3d91dc36a0d499bd64ddb020ce9a6144ed93644ea475689c5f66895c471729c4d16fdc4616f85ea68a5c4768e85d271165374d3913a728440709f840594ac23a94a653300da33e94bdf6e0b2652b01383c691f562f1278d0d288d0a27e4962e2888f01192c79e19265272c1a5230a2819f016819d947c39e8d54a773d88a75946ca368184fc73d88fc547ce00e47c651702c8325944c3aa03e606f2a6a06d943c1f60379df1942dd4a69d843e6e55dd32659dd222ea2a2941ccca2df644b14d90223e1a3257c2df0a4004a0b9128a1228289062a3a111940c4ee3009e7d93fc8ca20b87c193eca9a2d4498735b89162616483380a232317560728e863a02b55b7581a4823d18f3656d518f221918d02bd85a0ca80ae29864f737a97d993cc8769255a335408f4e53a5253245925165dcbea0cd9615175c01e00580f9171c5c693ca4f617d85c265d45c793e85c669c85d668a45c717185fa68c64fb64c993a172993d93de4f265c85d266864f317f85f21739c694e7d39e4bb64ef35c94cd93acd6e533598f93a803e011998d93ad93a0109a5d939c63e8de64e391f80928038185935c24222180fd931c87a3175e2700e9e2603264c3042931a0568fba40364bf3ff9012928c2f600283f5927cae60aa619334c9ffe86464972ec8c59223ca9e7d1802a037888d721cf627216493024a1e5857c24e85782457d4cb2e3a4916d65ec43e7d451634a4916247a561358491b5650e49265e99421719a3565ec5f21709979924da7666985ce71b648f60f883a74664870118fda41d911632a87c1920d60656f8f3a56b56073cf8f4a3d3960591ccee23d9646f70285c66f563a33d194918bfe2fe0345e278e89115225de260b78bb622562b72e2883a034a2b61f0646b0149ee955bc12610541d32a481d255b45a338c85a1917cb862f9883e3648c2d911cb8a2cfa42f1f0a41b41d8fed88dcba641da23509bc11203c802a248826e) (ReplayFast.packedGroup 6 0x1187c9883c3161944e3f3b98e3d7c0c77a7c061fb2c48b0e1fb5fc72e99fc644561f3026822185cc0623f28906883a171877c4fa8b9618f2e682c981fc48e042a371694da566918ea66945c230b1978e691835a66e5b1f12d84ca6d75ad36b49b1e683834e6a25b1f0d083367085ad36c79ad20d999c50a7cb322ba8a460a75b2f25892d9471e25e471592b0058126227591b2e6a2d562ed91a6cb84aa62e591b127849a64a4f038d492292c5d01e14d4af72dba07d288c1da2094a1f7f59fb5286c74a64648a32bd88a22868a223c090e22878b1585ec56a0525b4b6e39b4a11199f56cfdb826cf844667a615328e9da5846ca8e89049272a78925841cf3e01a60c76e59c0e10d9d49830d67643097c982bc4fa0625a27713a0a268985bd828dc4e17885bd821c32a144607b2c4890d281ca92281587302f9871794c3c291a558b31a8b9a32c9e528b54d17321a2d9344cd122d78d151c1c706562606b8ce95c1814cb022d04cc73338cc580fc4e279f60277b89fb1805c83e0345fe311694017e8c3ba90d5f9f23c93bd7e5c4725ac4b1f2c19c852a1ca3a42748470448a8687947f71fd8b1e211597f3ce950d440cbea44057775e4834a66f517f45f997e089977545fc21e0869809410df961078b7a1694e831cb8e82410a06945bd16e45f80f12acc7f625b8cee2aca2b17d7caea237a0e5410d0427d7531f3d5931d7d7c1e61619fa17d4c68e8555f3f2a68f624275f3713a85797b6e09a3c44e4f7dba2d5391ce4e391a0c1799cb02812495f893902d19bdeda19b40d729b87be25787f60355dff136956d25dd23625d923177ac8822715be307d82516baddea6f89aea0cd9a4177addea68383466715deb0ce835e6b45daf7949115346c9de3974c8300e8c81327cd1a3275d4f9168d268485c6b91d97b52abcd360408aae3c95c4b6b298e212c9b39710c9da2748ada87b5beb01381d92abcae684142a30a982a22978aad6f5c99e85659872dd8c5965ac25e8fa805a0a2596725699632c18b4d63be2620a658eb2ea8dbe33558e712c808678b98df05598db3ee8ff962fe36e06358b323c9dfd624cbb28444223139a34500cc22200c80cd621ca6218f915d5fdcbda30b91063df84b62cf57c30189f5e839419b01d803a2e5882e066a4fd5d5d0d6343571f2a49fad5b7ce063dd56a30d696a15b6c04a044a2ae13aa4e254b81495a9cf7e3e9a33e19c80cd5a8cbe620e803a2e5a4462cf8caa8bd568701097f5593cdd214455ab025823603c55a30d08be6021a2f9558c4e60c9519b46683ce21da1ae03f555321a93be03d54db0e79fe1534d0823e980cd531e17627154c3442911288d8fa2033540301497c14fbc05685c53c71628ce14efe3ca1f853a313895cd4e4cba61f1938b85e91154d9c04a03d529301ba1dd47cdf9e2b9a0f9464d33a29851677cf8c59424c68e568426f024804a09b50673cca2613efd3be8464f1385d80ea3da47b39018f5e4f387b13c2c19e87c4ebb097a52539de12a0944d5b24d86d9351cd461cc87364e24d474d9874a5154c832e29985301c27692b4ab72fa8c7212da4a127bcf7e7a29e2e2d79001250db866c184b264248b70c8a36a250479b7549b9612d9b111bacb2a2c490651b9e14e7648e3a2ba468302984ee0c746033d195b908bce5219f8c8107cde4e321812e10841bf390a1ae87840eb06f826207c80ea85d8f5e3d58a9a05181420a08582854a0c506fe17681b8b063d58f5e03a88b606f81f21b9828a07081ce397822e3c59dce8038116301814623e858276b86761ba9ca271a83ca1a086011bac6f64e446837519d4e3599d3908bca9a85da06e2c18f563d780ea07c828a06f86e63018ab68038b2e0738e5e76b9006045813a237822e2ba86825b7971e0eb85c25a146e709a81461e6857a76b86ea3b88a428539fb613786e51bac26a3b88b2e799468309480da7d5422f072822e84a41f306f81f2803940906fc1f24b388b603a851685d8f5e3d58b2e1ba81461e6857a76b867681b89a685d8f324bc92ba490927606f8c1e1bd87121a046eb81b89a622d80ea145a1763d58f322cb92f24a192ba06f86761c186ea30786838788eb907ccb2e06f81f1092c24a0f1824d096c9d616a41f381b81f2266a1763cc8b3601a8f563cca00e500940e096941907ce1763cc8b3601a88c622d8f5e3d5a06e26e81f21a0860a19a8e7680591f206c8f32885468385d8f322cd806a3d58682554a07a50646834b88a9a85d8f5622d81f2231a06e26e8f322cd806a2bea00e3948a722568f322cb93ca3a4a18e4e1a03e1a08cea4598f2e77a8ad627b8a6206c885e81441f385d8f322cd806a07c91fd301c1469514ab70518581230c09a8d740eb03a88b785d8f5e4a840eb80380ea85d8f322cd924247f876301a81464b346034f685864f140eb03a852a2ad452f14b922e48385264a740eb2cb81be87880e906fcb0681b8a9a5b281ce86ba1fa90788f29328e2e2308f0903aca9a3978602)) (q (ReplayFast.packedGroup 6 0x713a0ed2acc96e3078ab136dce9a2434ab333b8db645190a27e48ab1228c9622286003359a0017e7c0627e7562f2fa962d8d9c33e94c60077c9a0053b5ceea3b554072e19405261c03a26162f72e2a2f5828c65a8285c4335ea3652aecaba71056072919605917c35a917656f00da56d934cdc2934623300ea23162cc06262c601f13aa01d593e4e659365ab04d8cdd774c8ae77454c300f94c15fdc35a5fd48bf29488bd912c49a91258e704298e5568cb8e56853c72ee93c58d9c4c28d95d4f3d69d4d1ecc0ea1ec422f06e822d4e9cbda4e960df3a5a0dd226df4622660df2958e8a83765a724584ce8dd600b323a0c17eadfaa802629f7279b5a13098f157ae2624b8516f274916d54dd5ea54254f78a7a56151dd4f654d82ea51d65a3007832d83bcb0283b659f2648e69945ca62784a515315cbb2315659b740876a72965973a48ee23c8416b07f8169835e0d67ed5fbb6389fba6ce649f3ca8f26297a49d835ca5e835651b23788f62ba6507930847d92dcac294660533df8b3d7e9e0f228da0516c5c336698596f0ba9b1557be3ee26f550f2b78ae21b754ff7e9996d3a6ccc29414cf70a6a4b519bc66e7848e9933cccf257b8cf65434cf333c94fd4e2d38a885659316985c57bddef65e464c30179ee96cfc3426b8548f60f9a760dc9d3d516d48e5168f3a519548f3d38f3e52359db10b9b914e6db3e676843a4e659db6769a61661cb6e6615fd30d3849a7bba4c1654c03655ec07e2f995795b8d95217396e1654d95e10b9951652c43a11185f26525b4f28c8a363055b476e384aa6314b572d58b5a34359db6cf8432683539b6e0842e6fe526b6d3939a49a9c0d4e6dfd210c9a213e3cf8e4e699da10c844e67c59db6858442676539b3e3939a1149b45963d9b266d843266f5abb6ae9ac210b9ac96aec44610e9ab9416cf86416658b1269ac1865c59a195594f014a19505ac16a22757732348652068a075087d772086821e5f357735dc82266536587014838e0b4495f2579fad960e22e316657f0e49e8d95ec0520b4657795d87a17dde57648147f31fc8849515c45e88651f33a4820a47c8651513cad683e51f347ca1de0a9543b784984150dd492307946d50ae09e26e5427898a17607653631b59f761b84d47488897e485473735193611cbc736509942a1cb94351cdd43a1cd8726513543b50e874251563a38e8948995dc56248961f72d98b7287d65733da8b4d89ccac23c760db1a5a27209156132c08b4d53cd61253c82ba0ab91f553cd29a0ac91e1533c4f602489361c7540735994cd4e9cd66836471f04981891c6c71a1c787224e9471b53c871a5014f233cb8dda3c84feb0308fea8d2656f2e383720b2656b31c84b60fd65672cb8b2a1b648e32ec88e1876c06287e4d57355a1da3535ecf0e4a1dd10dc4361239ece81f619b8668b45958c47e3e392417eaceda3b79faa87d4cd782f8cd62f085bd4eac7264ea655f2f99f09956d13a14685bd7e9ceda3b79fa687d654b95297b55cfd73e3838bb22eb9fad955c01a03e65531bf9d01952e54a6c1621f2a2a21d953c4b21309b0d952c37266f425b276825983bc99222ba0ed949c4ee55b634f4528f65521c49e8d3544712a85394ddd44652187464dd460b18286a993fd66a0d99701935c34e93064d331ea0bd921c38e610634f2fa82f18ccc37a8d3622b124a3317bfd07e44991128af8c2d5abdcb230b56ab605849e0d29efd172cada2b586e2172565b2918a2a09445cb27589da16a96aa5aba48659689d217256bb0ef9ee9172c5ca88a96b9930cbe68b764bb2e383422f98c2d92bc5460ae80d1928cdce54758171279815921e48617d96ad6fac23a6fa627720ea275921d6ba2748e5d91bcdca31e8d5591ac882813645301d80c9911c08613182ed90ac04a276969f044969d5add6b659f844259656b7114843a5ad641f28aa4518fac33e8dd498723289858ddcbea8c9a35f6348d0d8d4e3263fe8fba056633b2f680360dc883e870e1c20b2606b38189c5713cb662da8d51689c9d290a534f81a934e3ce95b1668d2aa25f92b164fcabe251493f2ca8a3e24f8ae94d3cf3e81a513b44e993e4d3993a17a99a116fda2616f9c4d711c0220098181689dc46689593f44e934e17685e264f61f3445a18e74350af0e6a1f1261e23220b9e6242b89858bec82a7f15c2f8be9c2e3639c358becd6a35d9c297f7dfde49762f720e87c58b9cdea91560af0448936029a0ad800cb862f690fa8008c2d8adcdde547560729796058acc4c2930525312a925189dc03a911625f00ea2b5893cba6921623700fa2357f1c0467f140d72be80d5327cede3276037036a0354e4c0464e4509307e9091891ce9289d62332e5a4fd65ecb9a65e62172e9a21581fc43681f58eb31e98e95a1c3d29354b9f2e7968538ace2a7655fa30149fa154cc46e5ac447b11ea26504cc13254c621304ca21179fc4ee79f8b728b6519f2c2919d7dcce967dc530b19d9309147c7221476217) (ReplayFast.packedGroup 6 0x60f9d4a2ed82de74b8d9e216889664584368f99b95225c1127529c0e74b8d9e017814a1189b964bc9d2e7038e163129ece4859b1225884864868d3a482485b7a5a5ee74688ca4aa42df703805e60f8b3662c9d1a00e82de205885a645a4523e49e8a81f8a69216cb3660f82de21e885a20598b2746803a017a4a27548d066c483922254d0701f9e2a60542df0b78bfb645805e2718d6210d8a6b4379b950b7cbb601789c626da4a235889127548c6a0209b120e482dd020d816634962d00cd83e752960269d80362e680327038362112991a3f88fe63e890da0208816914991629a9d3e365a32e92e9d526c4a0ae38792f129ac03611283626468fe23e888162e68a6a74b8d9e03482ba8114a6b00d844a0d8991a3f88fa2205a4526458b369289d5235c9589215c0a613b81827fb9395020d83e7529a765808032703844a0d8991a3f6901e3f88fa22cd80822159d4a69d9c0e11283626468fda4079c0e7529d3e36589c626da2526459d02128853921bc22603448575809a767038362752844a6468fe23e88fda40780822cd88566e589c63588dce754849214e4857703844a0d8991a3f6901e3f58f7e2e680365808b362718d623739d526059b12511991694083a6181dbee81140837039d4a74b8d9e97ba4ad00cda7660f9d4a5c9972e215842a10f9b9604680320cc948e0cf836a6c49ca630084d68ec82560c8807b18ba02100cdd4a69d885610f9b96046842a7379d522e6983e2cd8032205807a74ba46201680626699d1a0209d3e18190e2530807601f99166c49da64e84083918806274688160469cde7548e0226f8912020857615e83ca1ea408331a848213684d66459b128faa3268938fed01ec81610f9b96046842a7379d522e68036256807a6459dde01d89160328f923e98f7e436a3264389b1274f839e520407b0469cde61384da326a15a2114033752811a7379d5231a8b9a00d8b365c8972a00c9d2e91889c626d805a0188d6238089126699d1a74f886e20e8bda441910a5308b62435907601e808234185fe1f18e7a3b485ce29aa32100cc11a73780327468bdf018a46100ce5ee7549d4a35b895a232a23251a95c64208e0a3e9a46200c805a669485769d8b9a60f80362cd885674b8bfa6468bde3f88fe662c80623e88f8a4369d3e9189b9655388164389d528ada452645554f74b8b362718d627724bfb69d983e5c9972e0cc948e0cf836a3809b1272989be2719056300a4c658187fa298863e2bd8fce2fe84e63ef50e3359a32900cc39e0f29b12729807e00c4bdf7469d2e2cd983e2e691163f990da21b89c6205939259e90e229a97225ca954e74f9e2601e80760209916431a2b62f79d523598c2d553de2601d807e978486f3588e023779d3e754883a8ca485769d983e5c9972e256a61674680625538332523833e0da98922ec886e2159b12729a2c630096066c9863e3148fce4578552595554f2568b9a60f80366468fe23f98fa2436a61a2d98bb22f19d3e755883e364a45e30b8eae0329b122f69ca601c9d525539561986c06260fa1121fb88162a380ca01c807601f99166c4905613890ba879661769d8b9a60f882e232a2327f1907e0cc948e0cf836a4499b12729a4ea3009d5237484e68eb862e5e691a12d6e1d6754a61214e9022406910e7a283f62d68b5e30b661312384866459b120e3a1dd983cb0e399660b10a8c8d500cbc211c9401981cdc654766038ad90ae6459b120d089ee3f5911597fc82a1f065f7014809289483c203e52b797d897e4ad65fb10a8cdd97dd2ca26092a997add2e7528e1e232a5e997ccbbe84465ef20f882e74fa5eb6249d19979ccda3219269978d9164159b11536d83e69d948e0cf8baa5369b11977c8160f3839a21a9d3e6c49d2e364a4b9911c61291165db184a0a9975d7265cba49e83165d374fa48e48464cf0449915927c11a09558db15587ad565db1231aa375465cee246554e363b87b54f9d3e653895954cdc3b20ed98d94becee23c9a0f224a8a362d04bf34cd92f9023cbf202382f585ee4d66c4497b25e92e9854c45e1b85d6b34da49d720cf7e7b25bc310a81496ccc04a91f503f09782a240f828a1eb805a044a179160c42a16058db9239d3d560e152427497b4b1897a668554f0cc83ca0f183ae0e59d3e60f9a766c48b8e8b5a19e92e55072789d191c9d5825538726541555f49380be482541f156869d4fad1de50553db636816546fc06a46f41ab06a8ae9477c06a4b1470b1c291dd1c1d3da557870656f53db4fa941e1c293d9557c7221ce955d580d2ee898a09e05d95de74654e77299a7694f836a42b983d52ad60293395e11b0dbc27209d6a1b09b3123bd7ca23b8ce5517cb6e52a4eef3258eed460d45e49c918253965cf5439e4d972e57a0b48066091620f3a5a20d4d6d35a32a9341971da6a16d9c61970d5ba32a95998c7e31e1ea65bf48380be4a365bb3d8a26196dc39238465b331c807e2fa84b696bc2f66348d0994ccf4a58050a3))) (q (q (ReplayFast.packedGroup 6 0x2ad931a6c499160eaa2ad0fdda76703804a2cd83f67e09b962009d523718cdd0fdcb361ff9d3e0d9895a328842a11a9b962009d52371951e2719916205886a123810a746a2224e49fc63f58af259e9e8a43983f64268c7623548031ff9d3e2e38366200881621aa32e746910a3f6a221200c4921ff9d3e35f836626d93ee2449d1a7718bd688847ff3799de903be1ea03b47bf245a375198c47637da5aa05240ef69d87be74f8b8e523866274b983e03b84765c9972e1ff88920188bbe87ea0e631f8ce11ffc83e2cd92b66688dca7548bda30b91123e880d2484856e0ae928d1efe2e603b466303b8df691540ef87a80ed0b7c03a2e2a45255da32d03bd83e5c9972e03b82de19888920188fca2efa1722c387fe1fe880277d9ee22df8ce204d9f465da8e2e2bb466374f9c0e60f9d2e20f92b64aa8e1a25892ae34e96324939b96122c48a74042df7039a762ea82de1988baa1efa2a674b87be2ea97265cb9d5236294828568abe2b89ee51efc8160d880363588dbe3129d52481846a6e58492875853a002a3010b7cbaa7039d2e69d92b6624a5ee36f9d1a75482de198c42a79292690b7cba60d8a2d678992323f5800a11a9e8a88a9b9503bd83e7039a762cd80ee74f82de205866295b842a49a9f8204696323218aa6006805a09a99a665085e617f9ca67559f7a2ee8e3218b86363369f7e348a411198cb8e0d880363f88fe63e890da914a32e645a60675442df69d8b8e60f9c0e0d880362718dc6754a5f2746a48e8cb910644291123df8fda3e89116914842a49a991634598166c440ef69d9c0e2ea8de603b842a97940ef62c9d1a2e98b3637989c6205895a0d88036328a2d64e49fc63f58fe22bc967a3df9e8a3e890e6914909a64588d698188a6754a22a6059b966c484ee58c403358080320b7892e0129d4a5c9972e69d80ee0cc866274f836e0d09ca66c495aa7cc809a08e8242457862e65046632cd9a761989d2e0cc804a9189b9610f8b9a31b97268a69d1a01188ca1ef881622187c241f912693a8cb6754897253992c256aa07238a9d56846a1e11efe29a74688ca012a4626e58c6e4ada2ae3588dd26458cb678d9d51198c33201297265cb889674f836e0d09ca66c495aa7cc809a09080fa457885e0bec63e29840ef752804a9189b9610f8b9a2cd8d1e74b87be74f8d92216881603b8d4638290ae6c4a4ba44290f677240ef3479d2e012a4626e5843e205892a7468c6e0f1839a97780ee7299b12441910a2f98f7e3f68cbe86391c600086620be485b74f9d2e752804a9189b9631b89764ad8566382a2ae42b885a64547bf0f38d4635887bd347c04a9189b9610f8b9a31b889674f8d1e205886a746a6024459d5234acfe643690e1347c89674f804a9189b962718dde7548bda32fa2ae03e99160269f0a6c44cbf012a4626e5839a1599b120529f0a93348973809de90b7c032012960270382de22583327949d3e0d3837a6c49ca60269fa275580f286b823a38999a654192e1010c7c201099a52d6d5aa03e885e21f9885225dd4a7038b362259d2e367804a4379b968318c6e2d6881632f9d3e3878b862fe8d460e39b1132fdd2e752a29a0f09d1a23292152d6cb362259d2e4ad8e1e97a83c24854897703804a75290de6e5a0c622588162208e7a74f9916365810a2d6489701290de6e59c0e75289c626d891297d9916225a07e74f8e0e4028d2a34e8f86921a179225cd620f0a3aa91a8dce118809a754879a56542df70380325c9972e69d82de0cc835e0d983367299d3e6c4809a8dea4e618e918e81342df7529c0e69d803258082de2259d4a69d9c0e11282de2059d2e24a9d1a8a68e1e2cd8d4603b91c67039d2e36787ae0ae929d24ac8ca7f14897205844a2e6886a2209d1a74f91163658fe63e290da30b8b5e32c42df7529c0e69d844a0b79d2e36787be38792b51efcb9a8a69d1a44588ca181cfe63e28cbd0b7dd4a7039a76112804a2cd89c626d89120b78896383991634e86067e0a0ce6e593be5b2848e74694a652787be52846072cd89c626d9d4a0129c0e69d89120b78e0e347892a34a8d3a2258d625cb847e5fe826a1819d1a1f8a0b26898a6b1b491a1181d91674f9d4a7039a761128b9a01191163f58f7e9359b1261083a218142df358844a8a68dce7469d524458c6a3f590d658b9b12026a51100cc03201782de11b8a6a42ec3320b44a6b60f9d4a54c9d3e11b805e918814a6e5811231b991629a9eae6c484b25a88a8f3239d1929ad2060e1885b9579b110b7c032017983e5809c0e0b783320df9eea74f42df01782de10a9f8283142df703983e7528b360b79d3e3658a6a74b8e1e21688923898a8e42e94836cb92c929add4a74f8b867038d9629a881639e99167d384366c49b96046846278f9d528cb9f165114e7b7529d3e2e19c0e365805e044814a1189b9631b8bfa6c4a0ae7548e0e8cb8bda12489be44189125d54bfb1218be630b90da92f4a6b7039d4a2fe889789589c50b7dc0e) (ReplayFast.packedGroup 6 0x20a8b8a2fe9b11119c0ee010810e014846503bc08e74b804270380322319a7603b9d3e0d9846b241a2fa74640ef69d808e74b9c0e7548d8a03b991611a99766c4446b69d80ee0108baa0438c028de83aa610850a043809a01083f7012962a09f9ce503bdc0e7548042043803223180ee6c4833624183f67469b967f188161ff43f711a92060f4848903bc04204380325c9972e0eaa37a3008baa01281128ab820221888863148a623308e8a561408f2298041022c3aa94040430109d2e752897674f8b867038d96023810e00c88c602283f66c4834e2f980ee10aa0c6599a29264584829358ffe3df90da4068c2e150882a9669d1a0ee9e5503bc92e03b99167a09b950fddd4a703838e8778c0a645984213c9b968318849022c9760108e1e74b9c0e7529d3e365808e0439d5231a808a10aa0c6046a5866c4834e12787be64583f60ee87ae14b43f7729805270380921ed802a740a59a1849272460859271c408b752804225d8e1e7039d3e36583f5010c976023810e00c9d4a74f9c0e365805223197265cb88f623c9d1a010808a10aa0c60469e42599a2923249b126458422935826a3fb9f5e41d8ee61b4887e7e883ba1b19d5623f99a521fdd026c49c6e1869ca6191a53a49c8bca348408b23d8b867038d96231808a6c4834e2f980ee6e5846218f83ba481463f1188489022c0525c9972e026838e8e1a1de30280fa03c81fa61089aa263885e21f89262989e06740915218f827e1c19a2e12240437469d4a74f9c0e36580525c8972a7548e0e0109b12022842a831a5d629b83ba0b44a6f7549c0e6c4849e74f834e014850e729811a70397265cb80921ed9d02966861277d802a49c91827d78592902408b127834e2f68c6a2e18d964e9940620c881a4468f8a3df90d62d8902a52182f63428e7e3b485361c5808a85a8f05010c0527529c0e026838e03e80f22058042289c42a0b440432e193a6501837a4489ca6798823a0104977023891b794810d187c09203e40ef31b8486874a4bd023da7603b808e3879d4a7039d2e367844a0fd40ef7529c0e0239d2e367803269d844a2e688c61879b120cd891a754892e64580ee6e58c6e1218cb644691227a28fde8dc800686340ef03b966524bcd9e126961614e9ebe8af491b0cd844a2e6a4ea127911a4488f7e3f7a312000a18d187dd4a703808e74b8d9e69d844a2e6810e00c88c630083aa610861e87784f26459b96212cc6e78ea07d187dd4a703808e74b8d9e69d844a38583f5181d52e93843f700c814648f408f7529c0e69d844a2e6810e00c88c623c9d1a011808e74f8d960d98606863408f69d80467529c0e1128b9a30685d66c483368639fc64e28fd63f98a6e3df8f8a93b9d5202383f66e5408f25680ba5c8972a533991612680868b7808e0bb8bee2129086431861e74045d702683aa91a410f175a1ea04348d70bd84866e548a723e8031175dd4a043983e70385d610aa0c62359d2e229a29279084826c49f1274f8b3e8bca45d229dd5232388a5235d83e00c88c623c9d1a2299d528a49e421209b1289d9f1274f48a77468b9660f80322319f1274f837e200e48e198cc8272c90e1175dd4a70385d674b8d9e03b923e3879f1204345d7752810e60f9c0e00c88c623c9d1a2e580ee7c49d3e365837e9239efe320448b703a59a1e9922d0fdcc6e2e58fe63e28cb90fcc392930410f60f80320439c0e69d836200d88c623e890674b9d1a2e9882e7f187c210a926a4208fa691480ca645807e3459b11043c0322319c0e7529a762e6844a60f80360d8a18e3f98f8a93b9d523f6901e0439d2e3678cb614e8c6e1209b96051a291043c0322319c0e7529a762e6844a60f80360d8a18e3f98f8a93b9d523f6901e3f8907e3f58faa7a28f7e5c8972a25688f274687c2885883620789de03b83f2645807681f9b96790a2926c484828b782ee14c9d022fb861e1c48a26055816242a810e24643f369d9c0e112983e0d8920600da18e3f59e8a3df966682b9b966c483d631b807e121829a0fc82ee954922d03bc14600cd60200c80ee0fd848a5009a75122c3f611d80ee012814a1989d3e044a4626e5848a1758dca91545d72e39d2e6459d5235e891631c84c2771913644c910e7ae931a0b18bda8dd8c2e6c488160e685d5198cdea96a448b0fd80ee01286610fde1ea03b83f674b804a1229f82052926a044811e25d9236258897e48ea0ca48f448b03b83f674b9a76703804a10a846a04d9b962009d3e36a836622988161229d1a3f28bbe87e892e2359b1124bc3661218895235c09a77da3d60a248972e38be692e91064428f7e3f682f60b2c0020b2448b703848a22548a70d993ee746882a5769391200c46a6e5842a8a69d1a2009d5236f88a60cc9c19229d2b6205a29a7469fc6351897e0ea88961219b11200c04a5c9972e3628492200886222188960cc835e0cd9ca66c4a4e656a8a61225e222216cfda8d0480301287fe0cc833603e809a6c447ff8888fd63df9e8a)) (q (ReplayFast.packedGroup 6 0x54c9a760fd9b9631b843e2468332539833e60f892e6458086042900240281b62499d1906dc04606d492f01284ea024a2ae27aa47e91aa1e621da0a622b8ac6243491b54c9a760fd9b9610f8b9a2fd8dd2246991627b8fd6646911660f9d1a0f3892721d8c55246d53269d8dd213a8926729879a60f83ce246479b00da2d63f88fa21e649270f2891b7dd857d1e6c07e8c543f71378c9204340ef02380423748032139839e0518575023c04200c9d5202380ee500983e0fd9d3e1e69b120d68bda60f88c623e890674b9d1a9238d7a2e288d75ab8c811e6c04202380ee0e184790fdc0420239f9603bc08e754803269d80ee74f83f66c488fa241846a74b9d1a41f8d7a20a911292e446b2e388c623e890674b9d1a011a5fd0fddd5203b9d3e2f69a762e3808e010803223183f66e588fa2419d2e7468d7a011882a1f0907241f90d64449c4230b991611a948d0fdc8d602340ef69d80ee0239d5201080322318dea4e39b120fd879a23e890674b9d1a246983e0f3887d246cba6011833e01f882e90ba31123fc07605648d701084d658c487f15d96da14443f7010808e37a80ee3219fb106dde62885800e277819606d9bea66940ef0238476010408f754804200c9d4a023842a0fd80ee6e5843e90940ef10a9c7e10a9d4a31a88c65c9972e69d8b9a0468b12095848213684d66459b1202180ee74f8d660d0a312212c63e3fb40ef69d8b1210a811a5c9972e09584d66c48bea13699161208b9a31a88c603b9d2e35b88032458d0e1ffd13218fd0f632b43f7023842a7549d4a0108032231983e18f83f66e5805e54c9d3e2e18d6620090ba1ff480354c9d3e79588f20e19d2e6c487bf20f97f50fdd83e7528c6a01080322319e7a6c487be74f8b86359835a1ff97265cb83f51efd6b2010463f60f808e10a9d527528c6a010803223197265cb9a762e6843e6e5863e6c4833e1ef9d3e35987fe0fdc8f20fd9d2e96999151efdd522fa833e752808e10f9b9610a8c6a00c880264584ce8c98fee2129d1a23c9d2e35b87bd212d0767528b9a31a88c688590d22778e4a38893fe755480301080325c9972e136984e8848b722de83f620083ca15d8e022c48db5200d72e5c983f6136a212200a0790fdc4da04683f5200c4da38087aa15e463f752808e69d843e6e5811a2e6983e10a9d52010803223197265cb84d618f9d3e52383f61ffd83e2009d1918fc08e10a9d4a10f9b960468042135841e2dc8b6a75480325c9972e415839e6458c523809d2e2619d1a0fdc902095408f7549d4a31a804200c88c60239d3e2f68d66501911a4489e8a4359e620fd863e60f83b201487fe6c4884a6e5879a4c6a56a34399160418912938484b0ec9fe21168bca2f39d5674688fe1b199a51ffc0520ec97265cb9e7a0269b964c6991680f84e291f80fa8d681fa2a79e1118fc3f6754803223194064489e624468f7e3209d1a18f9b122cf84ca740463f010838611b9e550fddd5200c88c650191223f7911a7a28f7e0109a7695b983e0fd9b964c6991611a9b120d08ab511ac4e20e68092879952e8ab43f700c88c650191223f79a7695b983e443911a3df8d660fd9b120d0a4ba863a326445881600f9916746811a66980927d5a0fd0fdda7695b983e010839a1359856043c45e86e408f0239532010408f7529d520108032023983e0f39a762e68c6a231810e6e583f6645931a4048f8a93a8cb674b8d6207543f72e680928aba46a205887674b9d1a93a804641e87c1043da762e68c6a23197265cb845e0468b12095848213684d66459b122fa80ee74b8d6e93a89165d5911903bc3ce38081d5023da762e69d5201080320239b9603b9b121e6807e0cf8bea39382f503bc8c641599164c690123e29979023cb9a010845e0239b120cfa2d64818fd60f28f7e72986fa740408f046804211780320e784d648184168eb836a729862e873404300c88c6703810e010808e74b80ee0fd80522f0846a74f863e10a82da0cc838e6c487fe2419d191ffcbe636a8b8a20a8c2e441910a3df907693587c2645800259988d518fc08e74b846a74f83f603b804204380327038daa231890611e9d1a0cc838e0ee8b8a20a9b1218f8be66e58c2e98484f3441910a3df90760bd80021f0446b24683f703b808e74b8042703803269d83f674f8daa11a842a49a9e42599890658c9b126459d1a120848b20a95a111ada7670383f674f83660239d2e010803223184690fdda7601080ee0fd846710a98e90fdc032043804203b9c0e0fd9b120cd8dbe2fd88c62419d1a7f188163a343f736f8bf62ea8c7a0ea9f2a8779de235540ef0239d2e010810e00c80ee10a994e10a9d5270388c65c9972e69d926a2419d1a0118ba60fd9d3e0d9882a1f09cb28cb43f724288ea58a8c8658c811a01289062ea83f6143809209f9f6272a8ee62ff9fb27748c3693843f72ea9632026a37a02283f503bc08e74b9c0e7548d8a010810e00c80ee2469d3e1199b9631c890611e9d1a0cc838e) (ReplayFast.packedGroup 6 0x69b9b0e2e68036940a0460e9891901ec032958842a03b807a66f958a6c2407b0468855010c032010807a31592427009c0635a8c6a5af96c2958811a347a3b20959dda2c181231eb934d01ecca201098b200c807a03b812232e4d23750844a69b412303b98b201e92229589f8201680123588c762448846048a40e8268c3e345d4fe4d34ca301080323158ca27009c0635a8c6a2fa8d16638a3261338ffe4188d0a3bd9bf1345cca27009c0631a8d6a5af924252ea5620468d16347a3b209587ae7768b0656d4d1f2fa84828d28ff26824d177e0805a0049c0631281222448cda1329bf1336cbea8d7a34932fde029024ca303b8ca232ec2e632f990e62e9d4232ea32532fd2421129a6e605849e32ecf7e40687961504ca39589f82004805a31d89120488c4a21e909e26f4c77490808275098161278ffe4188d123bd9a09020c44a69b8c6a020412326d81227e64c5762c842a01e9a067009c0600da1f22e68d6a314cfe63e28a6d01ec42a3148d9a10a807a314dd4269a981600d9f6e87c407b10a807a6979a6e2e58c6a6058bd73fb8af343d8cb101ec42a11a404300c804201e8af27009c0635a94912bcc03203b807a010949101ec03201e924211c98b295883a624d82be6818bd663842bf03b8af26979a6e6269a3a00e82bd2bcd2422bc854524dc11a029893511cc47266f493794984ee7c19f42060407b010807a10a803224d9a067009c0635a958924dc0ee488492f03b803624d8ba624b822308898f101ec04200c807a6819a6a69b99be35c8bef0e98a8f68e89ef1e387a64a7407b10a804200c803601e9aca6c29b0e35c8b9a1e5a04501ed8b210a803687c8fe63e280320e987a601e9bf67009c062e98d6a29b407b00c807a03bcd9a3619d4101ec42a00c80ee01e9c9903bd58a727807b1e395b9010c03295880ee490807a6819a6e66f8c020109e7e62684aa27b9a0a3bd8a8d27bcc028eb83268ec9eb60089431010d8b2697803a69b9a06358a56201083a66269a3a0afc07627b407b00c80ee49094ba358a56204684722fb8c0279f8546314807a68282be58187ae0a982961df93692a3df82004832a4c994990afdc063bd9bda1e98a8e1dc94662da9dda108407b5af811a8eba3b20af9bda01e8255314c032490a56279f854630094ba2bc9606682877a1eb82a60a593692fbc0324908d6295883a601085462bc8bd76f682bf01d803608987920308f9e3f482be0a59bf12bcc07600d92421129c9a75089ef1e384aa27b8541151d8e2112990d11cdaca1129b09010c11a0e984ee7c1804221140ef358803210a80ee15184722bbdaca66f9b0a6c398b664694ae511447310a8d6262c803211c84822bb9a0669a9a5e69b9a5a31a8b961de9ec12bbc48200da1f23f6901e14e9c025629c052a3c7a66f69c066fc8ef61dc9faa519497744594ae7c0447311c9a0669b989a12a920911cc42a358803295880362a38b828b589763f98fda3e2901e11c8a6d2a3e3ae300811a8a5803231689b23c04a6f7009052701454710aa562940854503bc42a358803203b85476b299be6c2846b6468fda407879615140ef10a8d6262c80320e980ee11a9a066979a6e68e989a00e944601d89ef4088f9a8c5446b10a8d6211a893525dd912562990d24dc0367439c8e6fd8b9a088446b10a91163f88fa22e98036358846a01d80c224b82266f6492f4458fda4078ba600d9446811891b1e39c9d11ac03610a846911cd44673e877a811446b63c98e2088c78e81141b726da1924d340ef0e98032958811a13b80a64e5808f87980438a589a21e9934d00cc04202380ee06d940211c8bc260f96b274f80320cc835a0b69b12004822100cc04203b81b600c940260f88c6241953211e9d1a74f83860eb933600e8c826c49ca641c908201f8be65a941b7023804203b803269d81b60cc846a60f90ae6c483427069d3d229c04a56a446b69d8c7a37280ba0cf948e5369b122fd9056778a18906dc0ee023804200c81b660f891a6e590ae6c49a7611d88a664598ea74f8be611aa41a78b48a711d8dca13a9f3615d83c61ea41b769d80ee00c88a66c481b674b807e00d88c62419d1a2e9882e76c491b03b808e01084de58c48a769d808e03b8c7a0108dca00c84e6302a46e35488ae06da2d20c9832e0e5986272985ea17985b675599a644a9c6d06dc8a603bc08e010803275280ee74f81b669d805e11b90ba06d9a7611b891a71f983d246c1b669d846e231891a6c4893624b9d2d24dc3f66e588c623c9d1a89d84b2249991524be45e44290763208a8d249c4ea37789368078d5a87982067f0491b02e84e630283860c99e5601c9d1a9238c8200ea2b906dc3f66e58c6e231843e06d983e42b9b120d090ae6c48be60fd9b9610f8c6e2e19f0a64584ea024a1e624d9d2e3648cb644691223df8fde863800200fa0aa669866694a9ca506dcb86231a56e3f88fe641f8f8a3208cb67468d9223c9d2d03bc08e010803203b9b122fd8dd275288c6))))) (q (q (ReplayFast.packedGroup 6 0x7d39759315cbda2fa9b052f5c42a0b28bd660c9d323ac9c9a2fbc3a24884bd704f842a2e681d24458756233809a55448cf02098211d5dcea020c77a02042cb62c82ca1d588ce6439d0e2c5e3267db9115233cbea62c8b9a074911658599051d5dafe62d911612a8fda407879614d42cb62c85d660991163f6901e7c0982109fc42a00c80ee010827e60c87562339b0a1279cf63bd9f02408901a3f78f86435a3125ef82c924dc1fe00a48cf10aa5620468aee1759d322e388ce2c18286271999a205886a00fa32e867a1f11d5c04260c809210a803203ba562383808e62ca46a6c29d0e0f4849e4459c9a3f6878e2c5427f00ca562010813e10a80ee31a8b9a1d5807a09f848218887ba24d88ab074a18e0008bd68c446232e688a909fe56203b807a2e6813e10a827e2c1828627188161888bee12795092fbdb0624da32e25de19e44546232e698b266381d287c427f95880ee01e813e046827e1888936127942e0f788ce24849376bf97b621a86634efa0f509fcb9a31a813e10a98b209f8661247c0921f9d4c603d407b04684ee2bb80a62338ac22c38b0601e87e656da2963c78c0e0cb48cf097a521215e42a58747572e6842a00c80ee010a56238398b202388561d5848222ac8aa07491168639cea0009f027b5a311074cc6a07448ab6bf89766be485762c8b9a31a842a0a1998e074a1f11d5d8b204fa5620468622198d8262488882024a0f67d588cd188cb9a31a842a09fd116074cfe63e28cb1023ce0e04684ee029a5024e583a6023404300c80420748e1609f88c66819c027019bfa35b8c6a188842a5af96c2958811a1988756207cb1209547577008c6a95884ee3479ac9198dc027019bfa35b830509fc04209f863f3488547051924109fc1d21519a6a31a966a00ca5620108e1603b8146490827e52e811a4888b12095863e34799bd18fc0ee3858bed151c1d200c804238580ee05192421129d225c3a56252e811a2c48256120830624d9b0a68298161de9eed0c1c546817a38d074c04223188f20749a067009c066fd8b9a0c19bfe20e86610c1c1d200c804223788f670188c66819c0231a8d6a188863e63888f26fd8b9a00d83066b28bea8c98fee41d90d21f28e2239289de4ff9c090c1c03201088de23d81d230088c66819c027018c6a35a862210a96be5b0a56204681426828ef60c18b6a1089dda4bd43070958cbe7ea8aea48a830677d463f10a9c0235a8c6a5af96c2958811a11a87566b246232e6a2ce64641d300c80ee01088f623788f223181d24908d22188881e62684aa69a88f26978b96231803269a8c6a4909a0a1de854218f901d20dc7ae4a9481f490854623c92421129d0e23180322e984aa01d92421128036682877a15090227988f9a1f280c206e999a06787c71eb829647846234908d2252e80ee256a562046862259a9a6a11a8c6a66f87573478255188d24234894ba03ba5620468036112970e5c4970a7438ba611a9b0a6058c763fb90761f0881e20d82566058ff6417849e05392420468d1e6828c6622a8cfa1de842224786b242987561d481ea18890cd11ae5268b68aee09d9ef9074c03201088c623c81d210a80ee11a41d310a80ee0749a6a6978c6a2e58cb63e2902a7c09a59074c42a03b803687c8fe63f68f8a4079f0273d8b9a93b404300c804221581d109fe54202e8d221f19a6a6999a6231a8b862f6883e8cb91064428f7e4359076605a23211c9a5e018827e62684aa2458d0d09fde7e949a2da7c180a60f9827e325862e1b747c702e80361129d2274c883e2e3a32e55e911211c8fa2914854679fa2da7c183e618b9c6216285d275141d395881d26819c067008b9a00d9bfe7e0805a018995e6fd883a438910a41d85fe1f18d1a70241d34908e0e34881d269a87961eba5c1074d242958844a0749d310b7c83a0b741d32e3844a7e0805a018999a743883a8cb910a444a2360744aef13b95cd215c032010842a2159a067009c0670b958911add4211a9a6d215c03201082bf38380ee1e580831eb929d01edfee0c7404300ca5620468042385807a0af924252e80826fe9c025af9c0635b8c6a34782562c18b3a52a408300c804201e82be490807e03b8d226058ffa3e88aee1128c6a0209a62969891221598992bbdd2269a8036032892f205882e246d892743485700c924231a8d1e21142bf01f842a0af9bfa6819c0200d991a3f8907e3e8a2326fd989220580c90afc07e03b82227509d2669b80366468fe241f8fa288c80ca74488166244223605849e720407b010a56201e9bfa6819c027019aca0af842a24d98e208889866fd42bf7019bfa35b958901ec032010a56201e924211c893603b8e16958822224682bd088c0627e0407b00c80ee0108e1610a807a2bb88567509a6e2468221215c42a00c804203b8e16215891b0e99221215c03203b80423858a8e24b82226249d226439dde8e3422303b803624b8b9a64698923f888163e8a452088407b10a803203ba56201e9d42) (ReplayFast.packedGroup 6 0xd892425d684aa6088ef61de818600881b60ff83121679802174983a20d8bae53f41b78eba45a4984187300a3820c9932620d407b00080420cca56204684ee2bb868202983260828b7276d8425010d7760d883365ed400300c80420009c0270197f231a8d6a01e842a02081863859bfa06d98e28178916969947e11c83a26f687a6682877256741b70618e1610a80820129c027018d6a5af81d2958418710a8082231804a7009c0635a96be5b0a56204688de23d881e061827e143809a06d427f681848210a9c0235a8b9a31a96be5b0a562046846a6b287fe6824187012811a38385d609f850d020c04a7e0a56101ec00200c80425fc924201e8e166fe81467009c0635a8c6a6818082638a5a66b281866ffa29a0ea9bf62329479061dc027018b9a1269bf6061910a3a990e2702881693241877009c0635a8b9a43d8a6d020cd6a18f9bf68a686626ff8816800407b00c804200097f20129c027018d6a31a9a06020807a63881863839bfe188809a6b284ce8dd8896244881626e46232e695521f99bf62058d2a445418762c85d66fd8b166b240832e688c623c8cb676b9bf501ec04200097f202480320129c027018d6a6818b9a5549bf63149115000c04200ca56203b807a38580020208186348870659a9a62188a05e8e398991c1c1863488032958804201e8e16000808203b844a5c39d220c1862310a804a074c0922c481b777d9a0a3bd960e776a44d061c546000408314d8545000c042958800210a8cb1000c07a385803203b80420009a6a5e49a6e31a808266f892a2fa8bd5020d2220e88a8d000c03201e8e1603b804206d81860009d42749991248892ca2329d128a69d367d39b0e0e88eb2727400300c804201e81b606180ee02080026c2990e2fa9615000cca231a8b9a18887068a68c56074a18e000853a408901a3e190d68c48d0e24598b51c1cc6a2129afe9699905188cb9a07491168639d0600fa29a22a4083061804a4908e1603ba562046809a00a8082748990e12a891649692224b683fe0e88fbe7709cf61e98705020c6228a6808212a84a66404083046804a2158b9a074a18e00080060208eb2488853a0e8901a8e798f1020c08273c48572e6809a74781d23aca18e724803e0e899921d5df5603c46232e681d24458755061c04a38580ee958811a21580920619d4274986226c3863e744a29a74d866220588722258482248818a4cea15a81c9fd686c4663012866118fc8ca4b2462348883a227b9c9d061c04a9588e1603b863e188a29a24a818674c9b0a2258816198492b1279b026588b3a4ba41872e68c6a8a68c56024811a074a18e000803e22a925a24a81862448d0e44d90d63e1901a8c49f026be492b05f819e5f99946665881622548ab747999277e8ea674a46231889d0e6c291161278859188c84a6bf849e188484b2e681d2445463f38580ee958863e1298bee958811a2bb819e72285e6662463f13b950906dc07a00c80ee010982a60c983606d975a12a891614e90224068fde3eaa18e000800605641b7010803203b983260d81b65ed9242958811a2bb80a604f8935126c82a24a41b72e68c6a12788a901ec07a18f803201e88f223180ee01081b61269a6a5e49a5e2e5899621285d63839a662fb8eb268e484b6268c6a66f884a8c94997958811a52e842a59a881e1209a6a23c9a5e2e58c6a23d88de231846a68299be1ffcef62fa87fe342449b52e842a23d80ee958811a112970e60c804a207849a14385d60268e0e77d9a0a7d78ef61dea40a3b895be52584a30e887a5126e56204694ba10a844a5c3881e01288f274388f623788c6024846a68284723bd877a09f849a74c891e205a0f68ab84a20f6491f2e980461f09cb292e44a308ea141126c092012888291aa0f60f4a1761ed89c256f9df688ea44d09fc09226589aa061a00e83d41b71518079023c49e8c4407b00c80ee010827e69b8d2260d804a01e99120238e0e74d81b66c3a4d62f98fee3f68c7506dc09a5549d124458fda40781b61289cf906dcda673e408f62c85d67449b0e445849a216407b00c804209f9836958804a348924269b80ee01e9b0e023891e205888221a9d36744897692e408f010827e60d809200ca562046804a383888291aa0f630d8c420f4a3ca85d87b606d9f566678e6294d407b023807909fc042958827e32cd2427e0804a14dd792112983109fc03203b804210a827e69a979231a85366268cb23839a663ac9a3a2fb99be8c98fee43d90f932cc4aa175888266fa37691289121e389b668ea1760f480fd14dc27e69a8c6a10a803203ba56214d807a66f8bea1278bd76968ef67c082ca3424537010827e5e4809269a8c6a00c813e10a80ee9588e0e023888291a99be83d83d22fa849e85d9a3a26d878e244853634382cb418902909fc42a00c80ee010827e0b28e0e2f58c5632c990e5859b0932ccc562e681d231d4ca312784aa62d4c774458c76328886a05da2622714ca364196166bf4c775ed982e)) (q (ReplayFast.packedGroup 1 0xc800203b8362233418700c807a03b8e0e62c818669a9a5e6268c6a2e584aa69681b71de853e2bc901d061c032383807a00080420cca562) (ReplayFast.packedGroup 0 0x61c186))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,4620076140446382120),(3,27284050807812),(12,67174460),(16,5851894030295593),(26,17205074463),(30,1211125239761187559733297),(32,4258587777900286524),(34,16034633162377),(35,10351839843208710),(43,2273100658525699920039),(52,18151616032777),(53,4088545417140809),(57,12668317542456),(58,66962073),(59,8390115697391665),(63,26887663753),(64,17626476176047),(67,31453437099),(69,28495637022),(72,17626336157825),(74,4512023976665494671),(75,4511425704497862283),(76,27702433451),(90,45956740),(92,14248458133124),(93,28507738309),(97,162554478160151009554282840348709),(99,27694546063),(100,4439367628210645642),(102,3840672102620681),(103,81557),(105,27952979976),(106,2310084218940549592243),(107,12252775786643),(109,610220261264173358668844),(111,78453),(117,16524002021513),(124,2310120247737564354731),(127,81555),(128,24601498756),(131,30645766805),(132,12528190827145),(135,6485626675287065),(136,2021521471534288393),(138,125671),(139,8811954874905),(145,24736245896),(146,7612010441550996),(149,4006951485453719178),(150,55407795),(153,8671741968469127),(155,6274798008213129),(156,41757835),(158,12875144177811),(166,28504847017),(167,17209450118810),(168,34426666638),(169,41757838),(170,21381065870),(175,2365478987758467053617),(178,188209),(183,2003297341852884489),(190,2051487104609281724054),(193,78035595957181697040625805969873445),(194,8389854532038313),(195,16799417866388),(198,32273978024),(251,10488934797694479),(252,61165221),(253,62743211),(257,8808966820531332),(262,17273598859435),(269,3948146684874767),(281,32140284461),(284,4257601927185979942),(286,62214309),(290,1034912034653197847055),(296,9020485780459145),(302,8385581962780168),(316,1705716888382521411653671),(326,32529540757),(327,6768205724679711),(331,16518489395249),(333,4257177639175084552),(337,105004),(352,16518490705965),(354,125675),(357,4512340982658591),(360,32932195507),(367,32797451428),(369,32795871380),(370,55399466),(373,31327604361),(379,16868546291884),(384,16518478086720),(385,2198862580088771777156),(386,13219013931063),(391,13766481482372),(393,32274501292),(394,21310432104991),(399,8458283135574597),(401,24744125606),(402,4636503600351501995),(403,34157218490),(411,615279180540191235942993558),(429,16241731885115),(431,4257390680574286350),(432,591071997293990455522420844),(433,23129574037),(434,27829026458),(437,49112234),(438,17487022103726),(441,4006950936773473429),(442,8812476094559374),(446,10351841726713381),(450,6555167948570142),(454,4582706074240451135),(455,14179610992262),(457,2346778279450777272383),(459,4582214044959669800),(461,4582213494395928104),(469,5921232270986372),(472,23253270559),(486,1803448389193189897),(492,17553716243632),(495,1035020967604187319817),(497,9019315105857039),(499,8177439544283784),(501,34288812749),(502,55939717),(508,124174238938622361375354619674268168),(509,285751209015147019488996360),(512,271324573533949413720873999),(516,8703758517219988),(519,4006599298135447178),(521,57767572),(528,14664679641753),(529,14183638325391),(531,125661),(532,7190827285659712),(534,10316724192172072),(539,18151620497417),(543,2217902955166873767049),(547,3754080438353204356),(548,15970888681608),(549,1034911716413032910373),(550,2143720754809997430916),(551,41753732),(552,2310319823034555981),(553,24874397321),(557,8989219225161895),(558,16592989691590),(559,17209437269636),(560,13766487779977),(564,6556962197679250),(565,529875341137587553456137),(566,8989224867032751),(568,2273281190502578358934),(571,16799421016781),(575,9505146761122825),(582,4259610052579592252),(583,2021312224493325861),(584,11978432910473),(585,32132915855),(587,2180920340594936805385),(588,16523999670961),(591,8811239142405263),(592,4185333223974271023),(593,16383207118022),(594,14321487285390),(595,16383207117966),(596,16383207115918),(597,16383071587470),(599,7755433906362533),(605,24817003679781),(606,8459669897003089),(609,3912966614556169),(627,14680282805364274),(633,17557084270255),(634,23395376777),(636,59063956),(640,32805067465),(641,15146924716692),(642,16799419706004),(643,8600202433871508),(644,16797136160916),(645,15418168782906),(646,4292431768243158542),(647,34288006815),(648,7755155527246980),(649,22591899693),(666,4620534088517634176),(669,32405557953),(673,67224215),(680,8319469927309884),(681,16311525660298),(683,17626474831519),(684,4512342188266032),(685,5378642594998538279),(686,108184),(699,11773486374538),(701,32677941928),(710,558200063828146558086152),(711,32405561025),(719,20217631100425),(720,17622442815696),(721,30256771280),(722,34418833609),(723,34418833616),(724,34418831568),(725,12885191690591278),(726,1050306038854765380963460),(728,26747205110884),(740,44912805),(743,22280832846357),(759,27432149675),(760,28494080651),(764,1885176344813626232856),(766,271300924698901486188122151),(769,34274628767),(789,15965227896380),(791,32273436840),(792,17692233142440),(800,22279223282185),(802,8425243860378778),(803,51730597),(807,8988608013636778),(812,2180396801478718677512),(815,8847113520764554),(817,16662522088621),(820,32274501324),(821,8460567272580268),(822,1035021001272032513545),(823,32274487468),(825,59091664),(828,17482441613935),(829,28504841897),(833,2002134881976193540),(836,12886153900104750),(837,9023791309095041),(843,7860432292323373),(849,8458290648621608),(854,8953355317894287),(855,33737500306),(878,1182631054339324796969),(909,4185544952321740935),(911,32812922551),(913,1081155877717769752616),(919,125652),(920,64345812),(922,16383207119558),(925,7612489326465156),(928,8813154168345),(931,16524545215688),(934,16662522088653),(941,33752981709),(942,115359),(943,14664681484441),(944,15349455608895),(946,15420841304653),(949,8390129948653231),(955,17488499274923),(960,17484855968296),(962,109215),(963,6556823548657215),(964,32271335577),(967,17626477227246),(968,17557085610673),(969,34426713326),(970,34426711278),(971,34291182830),(990,44124717),(991,199463),(992,7498148007314492438),(993,203559),(995,16241463478317),(998,203529),(1000,207625),(1002,199439),(1006,207631),(1008,2291917774994042935),(1009,32405560001),(1010,62236869),(1011,4006810749039628455),(1014,201509),(1015,203557),(1018,1024624368480483019780),(1024,10492233063878159),(1025,25012299413),(1029,213805),(1035,32928516740),(1036,30256767129),(1037,66707585),(1038,2180901626505864466473),(1039,9024755121357471),(1040,1728055325344053929098),(1041,34288006839),(1042,1163753641890540521332362),(1043,64311461),(1045,31319215759),(1046,163623),(1047,204607),(1048,208751),(1049,59091585),(1050,32002907853),(1051,17624591612105),(1053,201541),(1055,207685),(1058,4511425704498366509),(1059,605507100067750834626568),(1060,17549418646681),(1061,219977),(1063,67224280),(1064,615269892965366272217157806),(1067,32124522121),(1068,207697),(1069,34284602015),(1071,14872035536008),(1072,32928516757),(1074,28506665049),(1076,27022083017828),(1077,199535),(1078,208745),(1079,27425327748),(1082,8388202029718660),(1083,220001),(1084,8174891275718697),(1085,201581),(1087,27296960924772),(1088,14327888386508839),(1093,20075359784997),(1095,28509049029),(1098,32932193941),(1099,17555867407561),(1102,32797444244),(1104,6597816280586419758),(1106,59087561),(1107,217969),(1110,4186813861750706311),(1111,2051487103507484191878),(1112,15420593617996),(1113,4620675244511826088),(1114,4439367835568378503),(1115,1163753714160272794529929),(1117,33603542701),(1118,17484999917721),(1119,12664283625497),(1121,17553043578028),(1122,25952084121),(1124,2272956331817458013316),(1125,2355966820887724914330),(1126,16798876787337),(1127,8494098758858394),(1128,17624981915776),(1132,12803068969530),(1135,7188074471636504),(1138,16522780684400),(1143,15420576808991),(1148,17548210688159),(1172,7259952758678031),(1177,34157226682),(1188,16797136145029),(1197,16520107311697),(1209,66677879),(1214,4620673524774573755),(1217,24471744569),(1218,25813921849),(1221,17626477223095),(1222,20493313791503),(1223,34288812751),(1224,17555872116399),(1225,17626474835631),(1226,28494080647),(1227,50347545),(1230,21380273284),(1231,16037456470680),(1235,34150121601),(1236,34156178102),(1238,8458288504265240),(1240,12875014419602),(1241,26883461766),(1245,2346453878575885483560),(1248,8458015786717726),(1254,7330466882428973),(1255,66699393),(1256,12185803234954),(1258,2069175407332450659870),(1260,8354461990884038),(1261,8949636802314815),(1265,32945576108),(1267,28502748312),(1268,6768202503454263),(1270,5316995106446513158),(1272,26887643753),(1273,2346346144440864768063),(1274,15420584689760),(1276,2346201817042747686455),(1280,31856085641),(1287,8492652691022511),(1289,17622424167556),(1290,9023722183040204),(1293,16519562056232),(1294,2051487102957728377993),(1297,5480325431006613519),(1298,16517146137142),(1299,34288019127),(1301,29711229613),(1302,8952249487262248),(1303,32677943980),(1309,2069716689086887008295),(1312,8458432923353681),(1313,10351840516657191),(1315,4619860081033377833),(1322,8459669889669728),(1324,15490524221588),(1325,15348108655661),(1326,16247773284397),(1327,7614145052086405),(1332,5857215542374697988),(1335,4349327585241530409),(1336,17622435717289),(1340,30115183768),(1341,4259643996797225020),(1343,34426708708),(1347,53311154),(1348,14595412535945),(1349,15489718126728),(1352,8601232952322093),(1355,31998188233),(1357,8458428900761711),(1360,4510861654089348234),(1364,7367579016694916),(1365,55932569),(1367,7048854167368201),(1369,8949633572700735),(1370,8807517023775),(1371,12805221734031),(1373,185097),(1374,1034912703361620644356),(1376,67224223),(1379,12806290171416),(1384,2021311946117892623),(1386,12735691428484),(1389,17487018164353),(1396,17622442811081),(1399,28507738181),(1402,67224148),(1403,4331844944100693134),(1404,49102483),(1405,5372203513187933706),(1406,16796194261652),(1409,8107686178672279),(1412,34418827469),(1413,2021204812185488911),(1414,8178122433302569),(1418,62223531),(1420,62217387),(1424,9023447024861229),(1427,1168651557805832794610825),(1430,28368253576),(1431,15348110280749),(1433,32123213455),(1436,53565575),(1437,30254925972),(1438,24206461151824),(1440,31455797931),(1441,31329710729),(1444,12530342776463),(1447,19633345156),(1448,1967268544432590345),(1450,3909869936594441),(1453,8318034482592301),(1454,31321311876),(1457,4295601049061874729),(1458,55937177),(1459,17692776320168),(1461,3537026258733922351),(1462,6239682897714825),(1463,17691025178801),(1464,3212767086366448165),(1468,16591643570349),(1471,11567326368388),(1479,16797136160921),(1487,2365533101122509712048),(1489,17624588190377),(1492,32944531635),(1495,15829951401615),(1496,16524007541416),(1500,3357164646960804502),(1502,16524545476653),(1503,8316176096614425),(1510,16868545252520),(1511,4185825808144715817),(1516,2273370874297187904661),(1520,4511425704496552090),(1522,32808217284),(1526,16524545215656),(1529,16520376848465),(1537,16524545183911),(1540,34553037424),(1541,20218437193225),(1552,15828877659785),(1554,63530651),(1555,16104159270543),(1558,26757124263),(1559,16867739158707),(1560,34426681015),(1561,8953355323399339),(1564,2254686910506806301209),(1572,31326310597),(1577,28504549952),(1580,61186757),(1583,4294759099380866698),(1590,34410421929),(1591,10382554892604422),(1593,3591766269508623),(1595,17622435721897),(1597,8175437794537503),(1606,10281332988987913),(1609,8600948797657119),(1610,44908171),(1613,3752846776486359593),(1615,16384952213190),(1616,17616119867520),(1618,6204151678917157),(1620,1034912703361620658697),(1624,67224272),(1625,67224145),(1626,15145710468758),(1627,4401361821875592745),(1629,2021521471534025231),(1631,17478134841902),(1632,2365440418530687476269),(1633,32676090024),(1635,13491067975685),(1642,8808967090801796),(1652,16799276025964),(1654,4401502559093938725),(1666,16241461853229),(1673,17209721459866),(1676,15418978271790),(1684,4620286972874747940),(1702,33200091784),(1710,6204154090638373),(1716,4186670920545378345),(1722,3753480931387678761),(1723,8176613294420616),(1733,3752770632618889767),(1735,6485621688262183),(1740,22588497545),(1743,3320497155124253221),(1744,8174891812573229),(1745,4293417954743442986),(1746,4293630999095958058),(1747,16386434642598),(1748,23932512403),(1749,34274631341),(1776,27416660013),(1781,16593392080073),(1783,48324673),(1784,14868143214727),(1786,14593398482057),(1796,8598479468276289),(1797,28636689032),(1798,32140284584),(1800,2143142813770081917481),(1808,12885122160547343),(1809,23395378831),(1810,3176526907431739439),(1811,17487022115502),(1814,7330592214249005),(1817,15487834337940),(1818,2996169743513440806),(1821,4403828452479785005),(1822,25949459073),(1825,16591650660033),(1834,2162420405603339433626),(1837,529875341137587553456132),(1844,7931148401453188),(1847,16447756654218),(1875,17555872907959),(1881,8670639898832007),(1882,9024755113737870),(1892,32528492181),(1893,64349417),(1894,30646815381),(1895,31586339477),(1896,17209723298955),(1897,81558),(1898,33603544223),(1900,923708835994003573764),(1901,49102486),(1902,16868545252552),(1903,32125832847),(1906,12814822677698603),(1907,34291410578),(1909,34418825929),(1910,34426707131),(1911,16383207117454),(1912,27836912270),(1913,16383070510219),(1915,8809134465044),(1916,13837351070856),(1917,40701060),(1919,12805624387215),(1920,33749059771),(1922,17271987721866),(1923,8460704180427947),(1924,8142874722520726),(1925,15489719176334),(1926,4403828864796645421),(1927,16935246204054),(1928,9056771813760168),(1932,12806297311397),(1937,8847524773337796),(1939,27295045803),(1940,61164169),(1941,26486067365),(1942,28642218644),(1943,32932193938),(1944,203589),(1945,34418825881),(1946,16387099433670),(1947,8177095005516424),(1948,1135576492943257451977882),(1949,29173575334),(1950,23801450149),(1951,11842745355919),(1953,64349421),(1954,199467),(1955,31317905573),(1956,28506688165),(1957,27432946341),(1958,59857061),(1959,64313509),(1960,65631922),(1961,31455795371),(1962,45174949),(1964,15897598187146),(1965,6133923488812677),(1966,201515),(1969,16860746438821),(1970,13659239540611112),(1972,66942642),(1974,30251778201),(1975,8953355325263022),(1976,8354875116201114),(1978,31316855428),(1979,10387094950403112),(1980,59853357),(1981,2996169749554024996),(1985,12530075127439),(1986,1913118077396995599),(1987,10951151680794680),(1990,23395376774),(1991,32931145365),(1992,10280717870190629),(1993,49102489),(1995,8636695169306792),(1996,23800393865),(1997,8460699072551055),(1998,32528492167),(1999,32405553817),(2000,49114783),(2002,16448428265094),(2004,14869359047304),(2005,20574442630),(2006,30783661714),(2007,2309849960703845282948),(2008,8812409389685402),(2009,8950041993314367),(2010,32677140652),(2012,15898807721622),(2014,32931145362),(2015,8108098767904410),(2016,27425592964),(2017,2310319823828827673),(2018,55915673),(2019,33617966751),(2020,211839),(2022,59061396),(2023,28104034969),(2025,9024752974928571),(2026,34426701999),(2027,16797136956100),(2028,16524545479340),(2029,34290130107),(2030,4293630996130062383),(2031,34291436772),(2032,66928278),(2034,8813154168342),(2035,8813154168351),(2036,3947873821806095),(2038,55926431),(2039,27694480911),(2041,16589230792334),(2042,7048439720628760),(2043,93855),(2044,4349224855142495898),(2045,41468481),(2046,34426713247),(2047,34290390244),(2049,57767583),(2050,30254913701),(2051,81561),(2052,27425576073),(2053,9295900658642953),(2054,4620002197474668589),(2055,16452052925583),(2056,58029746),(2057,2217886914535896995994),(2058,34288796344),(2059,8811239547181722),(2060,16593392081550),(2061,6978554304994439),(2062,16593392079502),(2063,15829280312975),(2064,10281058111080964),(2066,34418833561),(2068,26745981390345),(2069,7613041099483272),(2070,2364142396675182580260),(2071,16383207119502),(2072,34418833624),(2073,30256766665),(2074,9057804894703793),(2075,59089049),(2077,33200091796),(2080,22588494470),(2081,2199312272033107221638),(2082,49102478),(2083,17475182051864),(2084,16383072362119),(2085,128660),(2086,63292105),(2087,67224265),(2088,32795871289),(2089,41759897),(2093,53818516),(2094,14321487261326),(2095,16868546303148),(2096,15490522110117),(2099,14045661966473),(2100,16934164587686),(2101,17555459489422),(2102,6802217978897546),(2103,8707131956108983),(2104,53565093),(2105,4511425704498387076),(2106,2365369490687534592009),(2107,4259435575464794824),(2108,34426711227),(2109,13764333998724),(2110,34291178679),(2111,13770376155782),(2112,59089097),(2113,8740278665759),(2114,27425578628),(2115,12875014419605),(2116,30655221957),(2117,53821076),(2119,16931748933286),(2120,17626471975095),(2121,8813096587072666),(2122,10534383063172),(2123,14868144796296),(2124,17557084275375),(2125,41759374),(2126,16383072345223),(2127,16383072373902),(2128,27553500292),(2129,33191962760),(2130,13837355266708),(2131,55405747),(2132,17205014387354),(2133,14868151087752),(2134,16383207118025),(2135,3898159619438356612),(2136,65923812),(2137,32946377416),(2139,81550),(2140,8354667072948872),(2141,67224217),(2143,15829951401605),(2144,17626476170468),(2145,17211459460762),(2149,8672078972136595),(2150,8389372021939914),(2152,17626474837679),(2153,34290362002),(2154,16657541588652),(2155,64072345),(2157,27017947271),(2159,4620181425272742063),(2160,529875341137308909849092),(2161,11770663865476),(2162,8635867705732787),(2163,27563746478),(2165,2021521471535075338),(2166,59882181),(2167,32122162831),(2168,108661),(2169,27694538374),(2170,121509),(2171,15146779488402),(2173,34426707175),(2174,30659676804),(2175,33199580821),(2176,14043917932164),(2177,34288796336),(2178,16524276779208),(2179,15898943250070),(2180,27291900075),(2181,22276404709925),(2182,58029738),(2183,16660370139796),(2185,64346803),(2186,10492577332614666),(2187,8213862748890262),(2191,55932564),(2192,32805857988),(2193,9024747328854187),(2194,8460704186473646),(2198,34426707172),(2199,3699591021080585),(2200,67224277),(2201,31854776485),(2202,32944525480),(2203,16383070527115),(2204,17626476174557),(2205,3699591022661129),(2206,16448965925035),(2207,17626476174523),(2208,6203733590430247),(2209,2365368574519478876717),(2210,4330504082799492623),(2211,32528492171),(2212,32123738283),(2214,31326309001),(2215,4293912471106777135),(2216,16592452820682),(2218,34426713239),(2219,26887659145),(2220,3910831337905670),(2224,28641955993),(2226,7083486392946823),(2228,14321487269511),(2229,10280714513697289),(2231,10351221367918095),(2232,8317831791017020),(2234,15415752863784),(2235,14177456166025),(2237,11406963394220548),(2239,20969114578953),(2241,16522773069424),(2242,27690344070),(2243,2021521471535075343),(2246,7859334123912744),(2247,8952249625698989),(2249,20218434833935),(2251,6489096157701104168),(2252,2805908396203183463468),(2253,58531465),(2254,1035020967604187580937),(2255,10351222039006729),(2257,16447352950406),(2258,10351839440555529),(2259,17695059843785),(2260,1025201040409753293830),(2261,16035036089990),(2262,12530342776457),(2264,7858231926880297),(2265,1840990801943611913),(2266,16448428265639),(2267,4294759446740548746),(2270,31320526473),(2271,8385998717784711),(2272,16036109831814),(2274,17692776288423),(2276,17692773679281),(2277,8212346883627176),(2278,8212346883627145),(2280,16522783293992),(2281,10313974195424260),(2282,31317904009),(2283,16036111405223),(2284,25010198699),(2285,2227128405557598311079),(2286,6977933679333511),(2287,12252776573075),(2288,31602348200),(2289,4438028557263656598),(2291,17557218513577),(2292,8457045773939757),(2293,28627506310),(2294,15973171958408),(2295,23395376773),(2296,31871301274),(2298,529930752651280512196105),(2299,4331844943832257678),(2300,4294019060548591274),(2301,64349349),(2302,13766487773828),(2303,13767695733380),(2304,28639063705),(2305,34284612289),(2306,17273598334602),(2307,34423014063),(2309,104084),(2311,17209454072986),(2312,8811953035801),(2314,55385737),(2316,32946903764),(2317,32927468164),(2318,39895583),(2319,16311526185131),(2320,8177645701632135),(2321,10348542382067215),(2322,1035019521535271521807),(2323,4601426637877237402),(2325,32274487473),(2326,34426707127),(2327,12673878489058825),(2328,27426903684),(2329,49108116),(2330,16039733695110),(2332,17694657200315),(2333,5851883828957705),(2334,34284602040),(2335,11565310743172),(2336,2273154701308775977110),(2338,25952345773),(2340,27694538377),(2341,16042560686760),(2342,8811378329097365),(2343,7826077120026795),(2345,2180757582511984947308),(2346,17487018164920),(2348,66942634),(2349,34425663201),(2352,61165733),(2353,16524004139688),(2356,17693851638444),(2358,4582211977171713560),(2359,48790061),(2360,7259544751772292),(2364,16042559885449),(2365,16317849100968),(2366,34418827417),(2367,8177296161661481),(2368,16034633436815),(2369,8319547118802088),(2370,4620001234596689965),(2371,27026076295),(2373,2272956331814239162006),(2374,8811376986659482),(2375,16035440316038),(2377,12804953034383),(2378,12736898866825),(2379,10386267629963780),(2380,16522773053505),(2382,17624996018233),(2383,4618171372370163753),(2384,8390129546748476),(2385,9056771813760172),(2386,4185192348230111782),(2387,8385296055686671),(2389,13766482530950),(2390,16800081866916),(2392,16241463478332),(2393,32275021486),(2395,20080191621641),(2396,8953353441747136),(2397,25952344616),(2398,23129574025),(2399,31317905061),(2400,2153160793249573589142),(2401,23129311881),(2402,3068292482136298511),(2403,3176526910380592164),(2404,8601641373739154),(2405,17555862154929),(2407,16385488820934),(2408,15829952974475),(2409,2021525393510518287),(2411,596053197844496596880902),(2412,2273762495512464905),(2413,2227128405556388515493),(2414,32405564097),(2415,7050091122668041),(2417,8315765919873081),(2418,12667513293465),(2419,27292948651),(2420,1211069251714581467789352),(2422,5299931857844981254),(2428,31863181509),(2430,32274487341),(2434,51726893),(2435,32946899165)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32153,get4 s32153 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32153 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a597e506dc92a0838622000803206d85d21c1c7066ff45d32fd84f72ed87c506ddc0295884f606d9bfd13dcd8e17441b73248b062fd87e661994e213d9bf2638a16e06d420f24a820e1889bfe1c18031083c002083892924dc33e5fc492b1eb88cf11a803122ac8aa0cd834e69948ab66f83666c1452b14a92a121cc7ae11a48576c088ca6bf46033d48601212cd4a50a996120dcb069588c922fd9e0e53d826a3b88b2e4bea12683c47ff0469caa10845d31eb85d11f9cbf631795d235347c78278c4d1e5c25e53c47932cc91910aad33a0aa477f7ffa18111ac46a4a846231eb86211ded39e00c47737988b9d121c772631848662d4773123a589198d75a12397d1188c0321e592a1126e1762c1913a16f8282068a26287b420f373996101ec0525bf4003083807a00c80021889bfe12686611c1cea670286834278a8a39746633a9904e702449b6ff9c0219894e27018d6a12685d1198dc027018d6a148849b3a99c0a2f2849a8fd40ef19880ed188c20e18886828278c5d1a0c07a00083926b283c25fc862253883322c1820e7009c0631a803235a86823bc85d11a0c07e5af96c214da5b21209b3a118a49d188c07a083800200c9c0693083be1ed9bda7008d6a1e480ed0afc2be566420f0838002383a4c20ef87b5083ce0e3858032000820e26b8681083c002383807a00c87060ef820e85d86ad083cbb60ef820e00c934e1888bb60ef8c327ef93161a7462382586211c1ce0e2ed8e167009bda1c189b285d877a31680fe30097f26b283521dc477b385870626c9bda3838bb670083320f083925fc87737019aca2fa807e7a59bf62e58c6a35a805e4379b3a12d82f63fb90f64348e22772842a8308e563aa9c090b2c2ca518470738386832ed8d1514dcbea96b407b00c807a14d46633d3a53118fca422b58f1d188d1664d3407b01e80023838bb60519e99181cf3a50845d356e8f3e583459f0498aed10dd5aa1ed42bf5788f42579407b01e82be00c430785da09e03f407b01e9e52000427f31aa5a503bc60256b407b01e800200c80ee09f830660b834e5ed43070df834a6c1427f00c800201e830603bc05e43780ee10d8506020827e50b9eea383427f01790de10d808214180ee09f8e0e496427f01790de03b84360ef827e1e38082141859e53894e9167c7b668c453f65f950110dc4360af453703b92f1148e306583449b8588e863c7443710d805e5ae443704487b610d44737a28ab510dc05e052842a4a880ee1e3980a72782226b8407b01e800210d803111acf4e4bb4307017830510dc05e03b830638392f10c1c3327ba407b000803203b807a0c18e0e488430701ea4c10b2cf4e522407b0e4838a01e427f63c9c9a10d9b59020db46124848e644407b38380ee1ed87964a7400300ca562000833201e9a0609f80820b29aca8a09bfe11a9bfa3859c027018d6a0cc81464908306012811a181a2ad11ad6be5b08146148408301e846a6fe8e1600c827e020842a0129c027018d6a31a9a062e696be5b080020cc82ca6b2a2820ce8bea6ff9bda8a6968656a9bf688b80462328cb644691222d89e6288587c239288167cb9c090b2c27e012a562046807a5af96c268180020cc809a0b280f203e802a77d9bfe2a79f568ef81ee0db915e18b9bd911ac27e01e9a06000833211a9aca8a0833a6ff9bda91a8092126446b01e827e5af96c268180020cc82ca1099bfe0db9bd909fc07a5fc803201ea56268180020cf9aca0dc9bfe0da9bda0cca5025b08c0258198e20a99bf21eb81b70a5877e478407b000833200c80ee01e842a52e81b609f846a11ca2820cd9a6659aa5621488e164bc4523046881e91a8092143446b000807a06d827e0cca562026804a04680f20d7df56850427f02e842a32ca561074c44a74c41b701ea562000804206185360d8837668e9a0a0cc94ba300960610a9e7e148989a0a987c501ed242051803203b80020cc807a0749a6a06d99be8a083466999a3a8a69a5e0d7849a09f435f8a69a5e69a809291a827f385863e69841b700c807a0749a6e69a8c6a59a966e03b80020cca5620b29a662f6837a68e842669881b662684aa2458d0e435901a1e5853d06dc09a012811a06d80f1074c03203b80020cca5620d9835e0cd827e11a9b066b89b0a8a69afe074849b91a888202780fe85d823a26da416255446b00ca56200080ee09f835e0d9804a0cc809a0b28e0e74d990a93f97067258426747891603e9dde4b64427026804a2d642cb02680320008332175a37a385a45a01280f285d918a56d427f0cd8366012833204680928ab80f206d9b066c2a29a2209afe074ce1618f9b0106de00e2bb407b000807a69b836260d407b00080420618c020cc8032958a50203b807a38581b669a9a625e4989a261976269741b70cca5020d8975a60a84aa24598223bd877a34482ca14f418706197920df9a65061c3660d8982d01ec00200c80ee01e818669a97926268c6a0df84aa69998b26979a5a2e581b5) (ReplayFast.packedGroup 6 0xa889420ba804e12c832617444b3054800224a80320519242233855e26a88561c1404f248804e84543271f983422bb42eb000814649085d20a889422f98a8e05489aa3828706205892a233855e04e8d622248b860af88e61f48c2e4418f7e2cf84b20ba912e349818e7ef9ff90bac03224a88ce15b8f010a8c15230f8032060d4fe4e7415324a88ce15b800205081460b4800224a88ce15b82ea157814623581528ec82a2873862e1ea4153051813a490814215ba3fa1578b8625081823778c0a8daa1de1c183267fb899e20f891e49392ae05491e5247c8ae8b441832508a8e15b88c63588e0a23c8182320883a41f9126484837269a99e231b8cad235c03224a88ce15b82ea1578dd28eba45a4e742eb24a88ce15b800205081460b4892a233855e15b80320008146490813a0ba8dd237783f6250870617488d68ab8b3a2bb83421f99255235c2be2e1877b20f92110bac77a24a88ce157856e00c8002051924204e8d62776a45a8ec82ea38088f223589ee03f42eb05192421c185d22ce921e49582ea49b48d72318b862358bd6207969a59b96fa24797052f5d69659a96f65c0891f20e891d235c8c60af88d62e14b9f7ea934d235c94217481822a38be620e88d52e6c16a53c4b87588961e20788a52d8da6e10f9b8d2d6d55e46b47c7029a1e5060c7c6743400300081822338b1715b856a7aa4af32bc9d0a20f98252bcc82a20b982d060c0320008182233855e15a856e59ca34615a924237783f61c1855e15b8dd22bb92420fd85d225083426789a5a12b88552bbcb3a4874a8f2e18b8e69a49432a39d3112cc5d226789421f984b22e397d220f9951265dd1e698837260a48a75e4983210f97d116ec5b668a85ba64e45b716d85e665c47e767899be12c98991c1c706748475774d9b861309909163db7a696843e73d4183060800211b805e163856e0b4458f060805e000846e0528112918800211b803216385720e187e668c458f00084cb11b805e15682d1013c09201387550afc4ca95242a30c783220079eb1083cf1e89f8419069ddda1068f25060c032000818235881a60a88482154855a157924259c820e3bca45a86888a62678ab617482be021804a05280fa009810620589962a38b862f995a269b99e231a8d0a44d91323e190fe7ae82fe38883fa16385ae68a4ab7916a1f60ca48a749084e25b682bf0b288a60af85d31749b092a3da6610f9b85265dd3269a95a26c247ef7e287ed132c8a60afc3420d697910a8c1a600c800213288ce15b818238296724908996267939e916831e1f982a20af804a55489ee03c4a6f0a2a07689c49ef5b2872689642bf59ca45a0c7920a0af89b70a593ad267c986643499715b96727c69fee5a4903e12f853d261d89a10f98c5229da6660b833e6c144bf22984be6c384ae6e348a76de9cfa12d9af9132c002159856a06980324d39a3213287e618fc63e2cba45a3ca8a363f344cb000856a00c934e68c85660b2813604f81a606084ca38247ff8ab899e92447273978bd1132e45a5a484ca8ab899e93844cb5b182be12fc4ca12f9ac10afdcf26be835a60841a7000845e00c81a6157a3b20af8031069c45e04681a64d3862386885379028f25069c182918804a016845e59c810e15ca3b22dc934e891a27e0cba1461a883e1060ce0235881a67509d2269a81826e28c7214d856e15a855e49096728d59b0a188990e0b1a5a5188c56a59c855e7489d421889f1a7fb825e40f86e273d8b3a3bd872514ddb8a31c8e0274897165c38d621ff8482154855a59c89866c285366438916969a3ea0ce9832726804a03e886222188a65938a6114dc4825b6983273d833e01f8ef614d4987156a382232d3264d347ff1ff85720e788c91ffce02748842a15987fe232db0a12d9a311ffd0563009842643983201d89168ac41830699a6a3809d227508d62046845e9189672012983211a856e1579eb6043a3b28849b0a31981820cfa5a664341a738087fe069846a15b856a157924259c87064e793167fea3ae7c687e6215cb3a49548372af8289069c45e069855e1c7e3b20afddda4e741831c781822518a5a76d41a79188062012845e49087fe3808d6220d848213684d61568f260af8ca68b8885606988ca6979d126099906245a3e9069dd260699a623bd833e52648370438b6a896934d1ffce022618c4a30f8c321ff47e71f99b0e6b084c262d47ff1ff9fbe4d3856a157924259c862214f832620d85d11ffcae62b78aca2b08c9611787fd261d8922b78e024e7a3ce3b88ede5a0846a15a855e9169242188a3ae1c187c625385d223295ca51d896a4b047e71f9a54e12d991120dc7e612d843e69b47e76e384ce63147c7697843e6df47076e0843e698462359c8ade2b0a1e604481822518a5a65a45d366f843e6b044f7043820f157934d06dc83a5684003083892a188803200081b61c18bf613d8b065af96c29588c92046883635285d20518142108826a7e98ee27d745d32c1942a6fe8b42)) (q (ReplayFast.packedGroup 6 0x8997d51c2d1ce0ae92a1198dae6670836a5ee463f2c4a02e79c4537046853514fcf4a14f463b268996114fcf36570432f4ed832d147c0f6025809e78744fb197952512fd30201a9345128ca9a855448f2a6a12d121d33a76944772daa2090cbc32e4fc952910dd2a6082c20a478432f147832d0f9d666822432f4f493b90b2c9a61f342a31c8870909cc2ae480420b1ce927d060c06a4b341230ab91fd040cb46296993d03bcb067698a3a2d140b3254894e28c8abe2d1408346f91a5010d21280e921900cc032000c04202080b2138800204080ee37282a200080b203b8dca040808201084e202985664d3a45a0cb8b663048df637284e21f19e6a22e8ce103bc0ee040c08200080b201084e202981023728df615b856a80f96922d98b723048ce239a818e062820a09c4103010808202c84e2040a1de5a4a45a1484103010808202c84e202980021588522189832e916811223340b3010808202980b28778122040a3561eb80ee1ff8e19040c122010808202c80a61eba33690a9b328ab8a9e03b934e4c98102297915d048c04202080b2877818218f8121060c7ae010808202ca1de22a800202c847a01080821eb80a65d7a3822d981867ea945902cc0b2010808202981820b2a1e64d38d32916a1f60cb42cb06084be02c804202080a600081121e983a61a2829a76f832e3868b7623e822a084802a071830d084c01a016a591060c0ee010808202980b287980021e9868a0cb8c1276f9e6a33440b3020804200084fa02c83aa0e887a6012811203b8e1a23e934e0528cce7ea40b3010808213b80021eb80ee02c83a60e2934e7ea8bba33392426d08ea61df40b31eb800202c83e62ea8b9d02cc0ee0008bc23454083010818202080b20e690ae08482a318f934d084c082010818202c839a8d68002500809a235852214f8f0215a82127ad82ca03c4213026839a8d590ae21c87562bb836e8a740b3010808206080b26108c0a8d68002916821102cc46a02084a20104083060808201080b218f939d084c48614f420f2d9887d02cc0820608042000a36a02c8dca11d857502cdc1a4e780b2489846a0618bc275340b32f5a3a1020c08210d80b201080820e5839e06082a214880ee158a45a776820e1d58eb28a740b3020800237282d1020c182000963202c808249740b3060800258c804230282d236f8dc611a925e19882121ed868a0cb80b285c88925b5883a4ae42131239bfd060c1820108212139800211d863a156934e2ada25a332967118ec0ee060c04208484e61578556060809a2ad85210b2c68e1ea41830848556153855e01084e60608002337847a24188fa224a3a226588562bc95d5084c18212080420008c0e1eb847a0b281862fb8c32026804a820a3fa2a780ee4d3899e75a9326386915e109a2aa0848ae629b42fb18e82f930ce4fe5af4c0f11a82d24e78d3684c8f2a8968ac25d18a365cf4bef5c196c20d9966d2f5c47a06148ab916934d060c00222a8baa06048ab22a80026018041247d4824ba48ab11a80420e78bd521fcb72338487369b989a13099e11dfdc0a6769a7113dc03a8bd448f642848e6e1448758c8081010c00201084f60b48d3634c84861df8cce33288451dfc4f601082d20008d2631e877d121c4f601082d234d8002372963212144f714880024d3804237287ad010c00201084f6776962913dc52204880420008c8613d4503046a0110b4c2d24bc44bf87a8001010c00287a8872010850212f82a1215cda23609d35010c04215580ee140c04210dc56e11a4043489887e010804a247846a00084361408856010a3625f681d62fb8bfe22aa42a59496be5c689524944bef5f68c5e221a22d21fc91e000847621f9fb22dca4f521fc87e0af435f04e835d247c46a2478042140804a10d939e2fb9fc227a4bef2478502121c486497491f000846a37a8df6157856a0af84be14f804a53f8f2a3328a3629596724ec80f922adbfa6c59b01215c8aa6b2a2826ff404321580426b2423702682361a38242457420f247820d020c0827ee4aef0268aee82041870619a065fc83726ff4bd70e987b5198c6625fc4b870e48882014a3f92bbc68e8d64a8f646807e8e949ef1279eee605499f4d38d3668c4937025916924ad68656aa22d121c4867124857010893668142a30a89509148c8561484923270a13a271491f303a5a210548d742ba45a8d645370fd8535233d3a27fb9dbd215cf363d196091f9ce32612828914dddda14d471f35d8d8e75046035a49fee4e845d3012a3f912cd9367244327016a4150badb5a726843e68e400300080320b4cf464bb42a33d19501000c0024bc40ef03b86023d295b1054c792412404f0139c6a6b8404f013833e91d9a39013d7920ce9809000c04e000815226a892a233855e15b80320a88e0a30290ae8da88921f4a1224e7404f000892a233856e05181420b4800224a88ce1578032051813a0139cde1c7404f000815226a892a233855e15b8032051924204e8706) (ReplayFast.packedGroup 6 0x114844267b4c07301836e6cf4c0766f835668e474b725874a6994bef0058cdd164c5922fb836e0dc981d2fbe05a69541d32fb9a660749bfd2fbcbee111845270a4bef6a5844e6844bd70059ea92ddda726aa844e687456300585624904b23658934d2c2c6f6518425b04e814212141ab09681a91c6c71a4f94a8f00d833e2a34aff1bc8a152bbc36a5f848a32f988a12aed27232a95392adc74e4178fb5052c25a052a0e60098d5d2acdfaa89149738f49571247d41a32a940916ec91e3b285ba25c92c516ececa4b0414705185b911fc47e3e3924104dc1364904a7f45d9241299cb66892497b2b09e45257e28674f478b1e99d011e0c7821e1878a726478370087826f9493b1149a2122dc4621b548a30a598e51fdc8b27b8890d1f6e20e7df435f050835d1e4e4b23d947634248f651d2c33a6c1474707394b21d0cce623c96751cfe50a1cf9aae11099fd1cfc43a1149bc518adb220cf986916dc44262345971368575087c21e5df844245f45638ec8f8d153c1268849e0a2ba440b3e3811a8ec84229028d3e83e4407323895d0b4c1fa5dc864507acb0a5c741534ad8979051c0e616d85de16c9931007c01e165401700581465bca47a40d81527fb91fe0518b361d841e709a86e1051c1460058629051c406051801680a92f1051cd620518f6615341470549fee05193ea35880161e881ea1588c2207989c64ad8c5e19e9cc1079c15200587a21589fee05193ea92281e60b441530548eba005840a18acf321ea440b2bf815107ac01695d415310281ea101813e04d873e2cc89d27f0a16e28e8a5a2978151101c01610141eb4bb862a07a91cd1cfc016922456b54ba0f5102c01610241eb005814607a840b102856a397846e1cc41eb3af81ea7e2456b005840a15aa4aa09a8ee2854473316f900644e4607038a441064c0da6f8401f06491d61d0801d165d27a480873e498412b04a93d604a94d61cf9519164daa2735836a61d454f00587a9102c0161e844078c787a1079d0929438a9e8d1944e2ac41931d1801d005c0160648f0a0a6419307980171028192005854e489868a1a5859216593de4bf94164f28606101459790e92ed164cf6263b454f15391fe0648f5a63b92ee1a5a439153d226102d1fe2c8840a0cc81924bd8e721538f324e78b067218a767cf8fc6818830689892de4ae91ce4b38a66577817602f81e258987f5153c0164a19fce49d868e05191ce4b382b201a440b064856a88141eb07387da07a44073a09421064c192803819204f81362ae9da628e8a5a2978791079dfee80386a5064c1921a281e62c188b61018f32898a0622d3a09e0c1a4c64898e5e87892f24ae93e261c44072bf81e707988b6064432347381e718a92ed064d2760c8840606481e68988f3290180164a19fca4bd419306492fe0c8a2623cca406064801693644074bb862a06491cd0c8c1924f342d318a91cd064c19286b96ca7e281ce2f1814604fa11207ae1b677d41931a58016196819203aa1763cc928607a944a4f295465568a7216541eb07a8116506940e5088a723f041eb07a956a7f295fd064c1920b4927647f956a4b841930059285060c7a674f412b04a93c21cc94c904ac72a4ea40170058eba005812a2c1826a04f828a1e7845e1b581a2509412b47f80160518b361eb8f3206040171d2840a005854e05188a1005c40a47d801604a9862102819104ac40a04a91f5005c40a005832210187ad0c8cf3247d8b12477401710291f62f5821629f8016102812a064c1461eb856a14891dd04ac40a3cc8ab5005c26a2bb8b2e3b89ed23a490460058632164862e87b81462098aba0649a2604aa3d646580fe24e80b50c7c3220c78b767ce4bd71028a7e1a3935529fc40a09a8146209a10e11788a31eb8f324fa440b10283fe45d86d68868ee62289fee29f48a318a840a0ff854e2f5813e05186d618b84fe044a3f233a85921a391763b39b5682393424d788a200a817a4d24bd710283fe88686d645d8ee629fdd92209440b102874b7fb9f261d2440b47f82b210288b71a391cd1d2caee1a9462b0ac91fd102d27618a840a4e7462b10291fe2bb922619686a65558a7e497a1e24b99f0e18a440b47f8aee4898ee222d86a6555925e397a1e21cf996d101c26a1028406843440b5158825101c40a043401f491874a476401700780161014b9f23c8bd12bbcaee0a690662bb8eba2bfc1462cd818247f4aef71e8aee0a68b0e8014aef47f869690e8ab701a81465784ab307e8b2e3a4a5164244a6f16985bd287d63224349a7008a555267d0424d843e794e9ca50a8ca1e0f98c05082c2a208242371a582351efcd7a1ef44270e88425225c3422254997015955114dc45e14d45b717685b50b7c37e0b748d73cd8ab1174c39a17447c713887c501ec38e01e48cf241a5f122ad94a5b8487f0d6957921cc4ce8fa48576aea58d1ffcafe88747cf3baa185000c00270347b733c953658347a73cc80011dfc2b24f247573bb8ae91cedb5e))) (q (q (ReplayFast.packedGroup 6 0x34e84da41481022c183de15a8402268a06e05f84ee04985c230d8c420f58cbe182893e2518cce7df86a1182cb062b8a199170cb06268a3c2108826a1708e6a41c9ff1170d31e2cd921648391d28419229100cb266f595162b48ade2b88db50f7c30a268a06e34e84da040905205f84ee05e8126384a1be6b48aa63d886520f783d90c2c9a281b8d3a1368102414817e13b817a049830a384a1be2a98f6219483de43c83db48391aa0ab91d10c2c30a0408d3a2448b36358856a1828402111844a0cd83da60c9d4201f981600d8ffa3e890b2032898a205882e2318919100c60a0c289a21008d3a136810215a89a22448e163d8863a17097fe11497f118edc061149c35170c33e1208d623368c6631a9c022c285f61708c363109c3a6179bd1182cd3a1369052040856a0c289a281b84822448d621d7978a686807e2fa863a3d88de26858c6a3438cda44d83320d48f86680860a0bf475f34e84da414810215a830a05f84822448d621d797926969a6e0d298163368ffe31a906269a8d123788ef669d456b268a06e012856a140475f11389a24c78b360f68e1668297a23cc8f621d7834a48384362148c42312826a467a0ed0f6c9a2100430b040905213684ee268830a0f6877a66f99b61138402673477b268877a6b284521009ad91dec9a2111844a6c2840337899610f6dad667284466c1430b2c189a234e84da040905205f84ee05e81262cd8c1a384a1be2a98f3209a86520f790f28f684020f6830a20a806a4db465332189a281b865283f8bbe54b8c8d194c26a2c19ff2140440330683de43ca3da0f6830a1ee882a7fc94690f6cc1a43c83de1de97810c2c30a2339acd0c2c4462339afd040c30a040905213684ee00589a281b86a20f583da312813e83d430b04084021368d3a268830a1948e8a05e84ee2688d3a1368402040830a194813e049a1c6080a1950c2c8060c246533318b7e3108e110c2cc360c241030ff84da13b817a34e8a8e41e90662688a1683780161ab9e76040865141ec9a2384813e2c1a09a77d8b46661828a146904141cc8069255067268a06d2a3c0160ff931e05f832e41484da13b817a34e89a22a3962a3844a8f005869e268962a4199072205a06e820930a6b99a3e6038a8e72b5073005869e6618e5a1cc5067005869e2eb8731414cd3a41aa0e13e3cbc23e3504f31c810a57d504b04480a600a5047162841d410ca36834503f1628c8d40bc58a35d502b2eba5813fcc23208f9e113f8d9fe65685fe6f2431f18b831d3f4d6ca3974fcf3a486553f0da9275f85fe66b4fbf7ff9fb53edd1e626091f93e9c4da85b470b1c292ed324cc921084f9f324841d3e3cbb63844f8b3058b7d3ddc7a65c94f532e2882a2f69cb53d3cb8a20e887d329c8fa658442b10a8ca53d2c42a7a94c7b10a8c792acc42a2ac4f4710a9f69052c42a05248b722d9241165c42a165454f10a854d102c42a10242a310a82a1101c42a1014f4310aa5c9005c016490420f10a820d3cec42a842499f10a899d189c42a18941a710a81a53c7c42a59c450310a8501188c42a1884f0710aa5cd3c0c42a52a4ed310a945d207c42a2074cbf10a8cbd3b2c42a8024ebf94192413a0c42a95e4e7f10a9e9d39ec42a95f4e4f10aa58507cc42a07c4e4b10a9fb138bc42a8ec4e2b10a9dfd389c42a9494e1f10aa4d1335c42a335452f10a852d2a9c42a2a94e1b10aa025331ccc649046c710a86c5211c42a2114de710a9f5d373c42a4f14dc710a96d936fc42a8e54db710a97c1369c42a65a4da310a9f3517bc42a17b4d9f10aa545366c42a902441b10a8419365c42a55b4d8f10aa211360c42a40b4d7710aa0bd35cc42a4614d6b10aa43d357c42a7e04d5710aa44d353c42a8ea4d3f10aa39934cc42a7a34d2b10aa291349c42a89e4d2310a9cdd347c42a8994d1b10a90c1345c42a86a4d0b10aa0cd33ec42a7c14ce310a9d99337c42a6134cd310a9e55333c42a7934cbb10a9ec532dc42a78c4cb310a9e0932bc42a76742e310a82e1118c462490446f11b924104fc13e490445b1169241117c45e490440310092410b5c42a0b542db10a82d915cc42a15c457710a8575105c42a105457b10a8579159c56649045531549241323c42a338442310a8421107c42a10742cf0b39241285ccce490425710a8255152c54a49043ff0ff92411dfc7a6729421b012805a60c821a66644330a19da110bc5ca1df843210b96691dfd6be10e9661161c89226a8f75125c3ae0ef83ba0e2842a1a5829a1a28c8e78c89de28584963c2842a8028cae161877e563458716191b132bd54a161957d125dbce7149c566009ade71784f6125a05241c4a171a5829a10aa00a1bc8f0a2854ca701682827d8a0e52d6c4c22d64ca37589ba21109cf111ccf7e11c4c7b046881e59c4c770d4a34931bc7a67524c530a1a499313dd22698844a6fe4c3f3088c2a5754c335e199b20d499dd304c452304981a0ce97c5304c36a0cf9af1303cc0e6a5843a6ec4c0f) (ReplayFast.packedGroup 6 0x28b81c20a0842a3d99dce1fd8cd5192c79e157a456134e50e0d7425359682526a69f5229480ad128cb262a688c25969a9a12880ad11dc4e61358556157879e1458016134864a4bc862697ea38a452906a23093e211d867a48a8742089986e33b92191d0d312235930d192c322138a16d134c556157879e0058f5e189832205a91f285f447b1558bd511ddb6a725843a11e9a4504bc79e12e80d63d78b02005812e58a88fa23a8c8609a8b46907863a335412f12e83f641a813a45280d63d792f22c080162c9812e134855604382562da8b7a11d8e5a33c97363ab9749134c12e12e80d6005857616584d6134864a27487420a08849192c4ba04b84d200580d615d84d64528c5e1e7813a0508b022c9864a1d18a9a81b88be7e78e76397a15e23789a62f482821b987da234474712e812e134801603585761358596452879e04e814203f9306080a3c62908a5621280b677d464b1e78865134c0163d780d615d84ba1e7914a18e864a21987464c1412f12e825a1e7813a45280d63d792f23cc8b020058b26134855613684d6317812e2a287461d08ce603f828223788f20e09a268908ece18e8e42192894263d9385250d3823079fea5109f8651c44d30fd810e0958476134412f12e83f61e7914a0358f5e4bc801615d8c5e16584d6134812e212863a219ce5e16f412f09a812d212c13a050914a2c080162c9828a2ba8de62a3a06e2d181a203f8a3228e8919134d6ea5bb8d665b944bb035801600784ba134879e97e82ea3578b06018805a59d882604b44d31eaa26212e80d6005829a134865a2128575134e2620a684ba035801615da09e317886613784d1219c0d6005996282789ba898829a317909e28c84ba15d8b0689b9bc2016828a2b8895616584d397e80d6005873e13481e1196cf2a92d8f25134d2f23cd8c2248a44bb035801697e847e357811a2c180620168c4259d88261088b7a398808361285c5007c65a1e880162508b060358f321968f1e007828a2099df6018804a3699676020812f04b8f49020c4ba97e8b360878081007c01612e801e15580d64bc805a9188f3a19ea5fa0e786be19f829647444bb85b89f20168f3904bcb7a398a559007c0d62508f5e4bc801697e801e04b8b0681986da3c7a1e685b82d207884ba1af867e0a587ba13491d51eedbbe750843a6a944bb1b68caa359891e57994fa7f78a190b4ce2e09a8c4104bc01e00589423d780d604b414b089983104bc5763118c3a2c98b060b4814a3108ada04b414b15d8c3a3118b060b4a5fa19684ba2c9856a422926605244bb2a58b062d1886601687b90b4c26a7808cd9007c0162508f5e03585764bc865a12e83ce11d8b06624810e85997ca0b48eba209805a6f0801e1288be1007e5fa0e7801e19fceee73d439f32a92cd0b4c5760e7a5fa196867e1cc99d20b4935912ec4ba25080d62cd92f2005a5fa3cc8b063ae882609a8c4207886d63078eae2729c767c78e5e900867e2fc49cb32a95c912ec0162508f5e03585762cd92f297e8f321968b2612e8d2615a81e23c78c1e2c189ca34283e27d28c0a7fb8d522fc8c8a0a0821d12ec01638b801625080d615d92f297e8f3219681e230789ca3ae84b9272c0162c18b263698842397814b05285bd12ecf1e7c68b363428bf208984ba53b494319687a91f5dc76110845267e40d73d880d61ea41e33038941035c0ee3d88a7696e829a1f58b1e7cf90ca658895a4b892264ae8b364b38c2a27291ce4b791fe02f80d6078806a3a78b19105ceca00543e70f9a53a7258ea6728412f363841a04b84153a3c6263a348c303f809a2309c660ca5053452a5f93f1c0260069bc13d4ca260b5801a7d64f4f0db99ce11099b13cfc0625b24eef3bb844210e9a7d3bbd9e61149ba5369c04a0168245338cce235acb6e76445630058d6a1584d3b57c9fee0978016801a21a64a899d336cc420794cc70249365310c28a0168d5d30fcf1e8204c1b35e8f51084c05e0844bfb30f94352b4c03a3d3449712580152a9c3569764a8f3c1801518ece3a18e463718da1fd18fe56618f4a870d38bf924ac3d224a462334d8621180c4e21804a173cf898b26295ea2628a160ab898a03b8a1656091ea39ca421285d58285d80ee2cd808126bceba47f498b3ae8b363cc898a01a91fd262c0ee4b347d72c180ee0058f622a18da503bcfc64a887d604889ae03b47d73f187d645e91cd24fc0de0128029246c0b600a47bb44e9676397477b37c99611d7daf2733a27672e46a360684425f3465396f91b50bac2ea19499de1149b6d194c43a1109a4918ec6d23bb460b4a886ee4a145cb3979139170c5c2598967e1139669170c5c211184525b445c35c3844a5af456b5ad85ca5c3843e59a440344e863617143df3638f9e8db410377789a643a40b32688d3a04080b10c2c30a70943d78f59cd10e0d79e30183d6304835a0e099b90f5cc125e7978e0d597810c2c452683410326884ee136905281b830a2c781020cc86ae6ba4103)) (q (ReplayFast.packedGroup 6 0x2f583861e7864600984a291985aa2db9ef1009cbd60e183b21e780163468066009864679d81a27d4a60a89081d9009c4a2005802633886d5009c01619784a240180263d78f021ad957d009c016019867e005801e2f5865e0ec879e3cc80263c3812a3b080660a1828212f9ef281b965a1938de5009c0162f580660ec879e3ce9bc2009811e1a18b267bc8eca19381da59684311a1c016128801e1a19c4e7bc468704195ee6e79d5e1109ced197c016017865e19fcf3a85b465f2cd84a21e4805e0058bd66f080262cd83860ec83b6128801e1e78e7e7bca60a2db85aa19888420918b3619881c219746634d6a4a5197c6462cd81da06f9aee1b0815281a8aba7168971174ca0e28445b713189b5128c01e1288015155ddb664a9339128c10e05fcb6a7bc410725685ba7778151007c01e256855e041817e12892f24b7896625b92ce45292b9128c55e007895a041817e09685b905fc17e1b282a62b8a0b9041c55e04192f2007895a00584a232a92ce4528b024ae8b4625b8a324b7a59e13a9e15128c4a2041867a3cc855e007895a3d792f24bd8e7233992e229c8c221458ec645c914e36b8cea33b92de41a85d1128c55648941070078556157879e041a2ea11e84d24849222260921d11ecd46487410711e81050d5c2961a191a5094c2ea12c84de1149c9d041c1060078252157879e00583221d883561288d6e49d82c619784b30ba84de69344a315792f10d5c2c66929a7e673861249d41070c882521578762005a5fa3b4879e041835e0088a6d05ec80a05e8949041d02e005401f0078016041855e97e825a0c8801e005855e1558d1e0d58106094879e4bc835203f92264f8979d11dcc865de43570078556157801618996cd041c55e155801e005879e97e825223ea06e1d889065b2835e0088ed2041a43229b43534148015059c6265f6410750084a2091401f11e801e0d5816613684de155855e1e785163cc8016050a16e041835202e847631780fa82489224848a82488921a4f8a54242384526a24477134a2e90d4c10600784da85b8356050811a0598252155879e0d4825200784da046835605085da05980161e7855685b810612c8b121579df685085b611d864b3668ae9176ca4628f89da24645b7050811a2a381a200a83530d4858f28c8a3a02d44b328b835111dc26a91c8ae90d4ce768ba431b7249cc61149a41041c35600784da1378252155855e120879e0c68106301874a07584b1041c79e120855e155825200784de13683560c6a16e005867a04184527319af2075834240e41076909a4e6929a3e62581d60a5810635991f90c6c11a005804e0e08c12317831a5a0a16e0d49a3e625829647f43531aca16e050875a0d486626719782622829621e822639d92fd0d4c3525e597a65d382961848bea02182fe416874d0d5c166007879e136a16e0c88173369a461059c12e007410740e874a1149a45007c0161c1810615792f21e780160ba8556007914a3188649041c0161c18252155879e041817205987460ba833a03f88820788c060d58f4d059c0161e782521c1810605c836a10f82960ba8556157a13611d858e110845266c93860598356176458f005879e09482ea1c184763cc855604188f205c836a10f829684d855e47e85161448cea36c915643b858e05980ba42591467e488de5b2835e94389c235285b64fe8c26176c1d607845b759e94124fd8dba29e8c262aa87f1163d37e5b2967a4de44771e78252041817284d80160da843e0a5855e09485561e793860138c06075874910fceee163436b1af898611485b505cc016155855e0448dc60ce836a3698246070a12a05c9df2270433b0ce82e90dac25a8ba41071e780160ba8252155855e26f89120418f3a371817e369a2ea0cec04e059cc122128c320d4844267341070058f1e1e782ea094855685b81068baa0820da804e110845230c4107005879e0ba8252155855e1208da66f0810605984760ce9b7a10f9a590cee16e0ce989a0a5891d0cec43e6319ac20a5833a47e8caa4dc447719f86be69a9b0a0a5833a18480864f682ed059c79e00582ea17680163bb879e3699bc2041a16e0ba825215784821d685b60a5891e67399f218480861ae8ab60594253157879e00584d613984e2094874211d87f622f8da66f0811e8fb95ee219c5ba1c1c706219844211499e9219dbae10e9a8d1fdc47a11d874209484e21358556157879e00582ea1cc9f3285ba2ea0e7836b19f836a219843a2bb44771d084e211da16e0c8436b229836a69a473385b91c911dc8be13987f61e784766a69fb60d79c160c48e5e1cc48bf1d085561e780163d083220178169219c5b60a5884a08991a5212d78611097a116dc5b61af47f71d0855e3d9474785ba2e91d0c252135855615780164bc85d24528c5e11e864b4f881e1174c0161558f7a12e44777cc809a0d7425311d864a1748251128cbc201982d9094c55e915890a23e88ce11d879e091965a155855e00586261288252) (ReplayFast.packedGroup 6 0x7801602888fa050813a24181720599b4208d835e008888e2fe42374728c228ba41874f89b4105cc01e1e8801600780a23788f6205c824a04ba4de0059b4210b965e061a28208d885504bc3326d08afe061a28204ba081092e21a1b581e62098e3a764918a0c841733d88172087c6960c841738baa1ae05bc29a489412f0268855047c90a97e40a3007847d009c91e4d682b23c0401f009801e1e7801604b817208782620478f5a028a16e7698a3a296816e1c1824a3ce815201294bd092dda6296825e2c488ae39a8f160a7416f096a455028cb2a028816e9158b1222b8142817894a3c58a3e202842a850416f10f87060da829647e91f625f8fb677891e9028c5762ca81127c689ea4e880a23c7880a0f88b1222b8e6a2fd84663c6856a238890d047c2d205b8262092821e05c812e009801e1e7801615d8df237682ea10f87360bb894e80c83560478da66f042ef04489ea4e8833905bc24a0878172009801e1e7801685ba00e7fb816e0b485766cc860237c843e0ce872d0b4c56e0e7426304b8e063d982d2005801e381857608781722ca812e009879e0bb82f20c98d42098813a915a06a15a84328528321098c0160bb85760f788fa15a863e0a0826283683210f7dbc236983210c9cf2e2959de684f89560c99bc10bcc9ea2498f2e6a683210bbe16e76989262978f2d0b4cac22b9828a0678ade381824a087817204b80261e782d23c582ee044813a8fb42ef3b68ae62b0828a01680166f088fa14680160baa0a20c882932b99f8a397424b087817204b801e88681e692c88262b78eea067824a0a482d33818f650a4c94a25388063768d51092c1123d98dda381a36d087c01e0058e2e34e8016046801e32c81722ca8d8e38b826a68983f604b879e0f78e060879c467c689ea8f78f1e31e8b125968a21087c6ea8fb4173005801e05c8f5a15d812e009879e0a483f638b96320878d7228d8a5e2c4828609282d21064293005801e0bba16e05c8f5a009879e0bc82910fec9be21942f30058ed292c9e86956417304b8026007879e0bc839e381856e00582ee85b83fa3638e2e0438b6a0c88da605c95562c484d21fa8a1d0fec0160ba83fa0d542ef0bb88450d5c43e85b836a0d5a2e90fec01610fa00e063836a0a5867a474439f04b8f650b4c84626f85ba85b87060e782d2140992275782865df83f9106c41a2118731106c2ee1cc42f304b8df23d9412f009801e3d88f5e0bc812d0fec29646942f300582f22c1a06612e899241a8ce642842f391586267b7906904bcf624bc8f5e009801e00584ba45282ee85b812e58c88fa3a3814a1b682f20fe843a1ed99110fed8aa6288d7a62742f363598ce35e98c90bbc25a063412f009801e005a16e04b82930528369087cf2e7ed8419052dfde47f40272c5802504ae16e0968f39009c79e00584a22f583b287a812a00986a26024027005801e1288bd60ec879e009a1ea04a814a5f485e239f97e9052c8c608780160ec83860cc829239f81490a4c0160bb8be61d68442611861212b86ba0bc8ff6417874e0a382965d9818e2c488ae98286121ae84ae2f982f23fd905e1d382965d982921d48ef23ff8fee41d9eba58d963a23198522438b8a356987a31c91023be8efe0fe80061f088322068f8217885b227342ef5f197b611097ad04ac79e1288bd600988c687a821e0e183b20ed833200582ee12f844216d85de089812a8979b19177c01611088c601f812a17784ae89d85e239f9d71177c64e1779d5916dc4422319af272b84ae982875d12fc2ee1e784a22f58026231a1ea087838600584be7269c8a6b884ae5a88b3e7238ffe23c90da9179c9112fe1ea128879e2f58026231821e0e1833208984be04aa25e6bf44bf08988c6005807e177a60a0058e7e3ab9d150bbc79e1288bd600988c687a821e0e180160bb9b5a6b09b7a01f8aa63fba60a41d8c826df42ef005a1ea128879e2f58026231821e0e182ee6db9abe12f9b6636492f112fdb5e23c9b625a89b1e1319b7224998c10bbe1ea128879e2f58026231821e0cc822612f807e0bb9ba616d9b9e23c9b9a177c83a320803a53445b7917957680544bf1288bd60e1801639f85e26b142ef0058be6184a33e3fb85de17890769828c826558d1a6ea421f0e183b20ed83320058ca208782ee6e19b6a1788e7e6ed42ef00584be7259b06184807e12b82ee0178fee41da60a0b88e7e7428b8274e803a39487c912fc0161109cce1788e7e760421f61a982e11097dd04ae60a005402787a8bd60e183b20ed8332128801e1e78016009821e346806604a84be110873a1979abe0678f3a16d98c1197c22617897e912fc4be722822660844bf34684be6b89c966029b5a12b96a29829c8d12fc22660b814b3ab983904ac64e04a814a726412b005812a12f822661f464f72b822661144bf00585e204adaf26db9cce3ce88a263e40272f583b2128879e0058026091812a9198cb60178f1e3ce9df6227828a2c1866104ac0163f18016)))) (q (q (q (ReplayFast.packedGroup 6 0x1568b723b7832a3c88a5622ea30a144811a14084677d5a145031c1b6376855202c8e0681b82b207d84663c7a00e3bc8dfe15682d60a9821615784823588f4a7ff87060788f222b79fbe8a8a30a0da8512616860a1638916344913644f8f9a3ee85be229883e01d88fe00180c516fc04a03e8a9e1fb8889119c26a1f38fbd07dc0b206d8e0681b82b237682a61198b1206d855202c8e0681b82b215682a615781f622c8ede3278f222908d560a0881107dc0b206d8e0681b82b20a981f6008835d07dc55215682d63d2856a7ff813a0508b2e3818dfe00a81f616f85ca17b8a9e22645ef05087ea2a490bd172c02a24f89362a487e916fc97a3c844673b58fbd0acc1b61578f6d06dc1b602ca176157846906dc5520a9855a0b5873e137833a13584da02c855e1208d6285da00e10b832e09a841206d8e0216f8062357a1fa7f988e60ac9d4a3dd9d2e7549a766459b125cb8c6a2459caa969887294f892a60f42b30cb84661149ab26a499d662b82b224584ae68d861a54f4467762992e75e89164a5846654f45bf1cf821616f8502010c5ca0669aae6209d8a64b9b3675d9d7a20b89160cf8041066c4526a19a9262b819a5ea45cb7529d2e7469916066983d16fd6ca09a8d62231897a1b797520949d4a74b9d526459b1231aa5a61a7a53d094cd6209484526ac9a866a499d662b8c6a2e58bea20042536ab85f676341b70a9855215682d61cf84de0ce80b2157a17610b8e0a12896ca1a78e5e1069ca609499d1060c48a0608452620992e6cd9d8606d9d75128c8f22f7418375281827469b125a8983d122daa26a199d65ea96a26ab442f6a0878a1149d6d0a9c55e156869e0a9442b203a3b90a9c0b21288dca37a8df2154855e15682d610a82a61df842e10c934d0a9cdf637ca4f902cc55e156930a1aa82a637c8df602c99621df40b3154855a157930a1aa82d602c82a610a8df63728df210b8b2210cddda182442f6dd843a695442b154855a0b58df63728df2157848235884da135a25a3218c8e03b89064d39cbe73298fe6bd9cd61229a550a9c55a15485ee13684de02c855e0b584320a98e0653f842a4d3877e0949ce110ace0603ba462016a26217242a717b82d604685be382842a22482a603ba46201694b217242a753c8f6e0a9a0d62978d9a3c8442b10a890203b842d16fc0fe30f80ee26a8b1210b40b3154855e1568dfe37a8dd238085ee13684d653f82d60c6843218082527389cda63e934e1d98ef624580b25694253094845216f9a55180cd621df9c9a6b89c9e63c80ee31a8c3e013a5a517bc2d60ba45e32459295177dbba0dc97ed0b0c4520b084d618a83720d097c50b0c45210e82c207883725f8435b135835916fc7667d9435b0d69a7916ec4da0a9435b670835a5e545b7157855a48345b30b18b09163cb621ee44fb1bd84fa2c244d3333875512fcfa653c44af3b886d23db934e1cf44a3157855a10644671c5871248044337229cae1149a3d10bc2ea04694f20a9933a018890e8228ccd10accd20188d5e0ba441b19d867a199943d0f7daa2675835a5ea439f37185110d5def60dc83425ed435374ca276743433b0468f267768d990c9e47a005832612e835291e833a0879dd62c080ee05190b60058536196a2628188b4e10fa01e0a6a4c60daa28a07843530ce821e051801611f8ab21ec421f017821d0ced6122649dd62c080ee799814691e90b60058b2e1eb8536196a262818a01e299829a28a8a3628e84e692080fe163833a078843e8a283690cee2620a6801601786c68504327105805e0c3c29a28941473298171039c14603942f347382ae26b42ef3bc939e03590350b4cb4653c41db1a381d90acd68a5a38ae90a7da520a79ab63ac9a9d0a7ceae3aa9aa1098d13a06885bd087c2e20054173005816605c879e087805a067a4623d1a5fa37d996208a86d6345824b1a3832108ac0329378015087c172005a5fa157963291980163d18fc687a8dce083c5aa171418701680163f1942505cc172016a1ea0058d5e1eb819e028417305c8c8687a80163d18c8e2ee8082061816605c962a32180163238bba0c3829a2eaa5fa3d1820e58ca1ea80887ae3708f1e087850e18b8329087c29a8088b0613b90f20879fee462a2e9087cd16005418705c85020054083020828905cc01687a8fc63d18dce17185a67fb80a21eb41671ea812f00787a1047ce968478c15028c166047822a028411f3978165028c01e00580a2059842e597811e2ee9e868589f623d1411f0078016028811e37b939a3788f620598bba387842e5978ac62b9842a05c88c62418cc2281985e22a9b4209a812e2bf9a6e697998e30641732ee903e005411f0078016028816697e88fa4e6890635d8c7e189811e387842e597842a06185ee59d9e5a76e9b4205c91c9061c01697e89060478a0617b417336a8d7a05c416700781661e841736d29c0610e9a19059c016028801e05c8bee05988ee4bc83520a68e8e061416702881722fb821e) (ReplayFast.packedGroup 6 0x16a984a8f841af02c932604782aa02b8df63728dea01080be154855e1568b823328bba2ef934e3c7895e46881ae02d862e04481b67d58b0a3f88fc260f9d521ef9b1106bc8921648b0a97440b3047855e15680b102bc11e157855a02b80b302c8b6e2ee826102bc55a154811e02b8dea15781ae2ee83e616c829d06bc1ae0aa8282156855204781fa02b8dea15787da07d83e60a786f21bd82c651441f70738e5d06bc11e0aa81fa02b804a154913a2ee80e638c81ae3c78fc677d87da79741af2ee890a2418a0639540af1568552371811e37280420aa80be157823a02b932602d934e650418301085c602dc62e14440af0478dca15480b202b8b6e3328bba77680b5047c0be01085521cf855e23280be01085521cf87a615780ae34d843102dcfc608140430aa821602f8552157855a13784da135811a04781f60608dfe380833a02b81fa4d3835610b80422ec806287e80b677d9f5600a827a09381ae16684d1093d4de8c640b78b280b62ffa495060c1f6047811a13584da13780be154855e1208d62093825209f8e0a128934e060427f04680be09f824d0a9c1fa851828a6128655094c4de09fa459093c11e04684d613684de0aa80b202b8b6a5a09fb6295a3ba11941f70aa84de1548df20ce80ae07e8dea04784d613681f63578f3e04682aa15484de13684d60478dea37c833a02b81fa07d8f1e7d58df602f855e1568fca224824e2ee934e3f082524848b0a2bc42530b183dd093cc86323855107dd62a09a811a33281427df85da3a59f7230586d22929f61047c4d613782aa154855a07d824e37a962a332890609a82a67df96ca0e7811d093c2520e082aa07e855215684d613781f60d696ca0e7a3c63a28a4e2909e7619184da7f98b12012855e093828214686d21bd8de616d867a0b1831a12c85e262542530e082aa154855a13584de07d835a5b282520e7c1fa2c4823a090835e0a2809e2b68ace09a8a623d28e6210042530e082aa07ea3c63a4835a5b2825202f855e3db8e5e0f943830aa835a5b282521c980b10d6c55215684d613781f62c4835a02c80ae2da8b2e5a08ee27ed826a2908db50d6c4de09484a2382811a02f827f154855e3db88da9658d99094c55215684d613781f613682aa02f855e1208dfe380833a094887689a9199094cb122318d625b2890e333950e4d397520949a767549d2e6459d4a6c482c609f42ab02f855e53c82aa7fb8aae02b42ab0aa855e02f94f27fb83810aac35a018855e02f839e136811a0aa94f10d6c35a157855a02e8e0637f8892194855202f8df212284da10e448b1c181e220f91ba0ae92b110ec55e02fa16e53c439f02f855e1e5432b13683290d6c55e15480be37c835a0128b990d6c4be0cb432b371832d02fc55e0ac832a02f8f320b0ceba47392a2262932e48040bf0ca855a15480ee0ac8f1e8208b06157906e6588df60b0832e1948a1602f92bd0cbc8a6212845210e97e102fd22a02f91cd0b0d9623808df603b85522c1906e89881760ca855a0ac8f1e820855e12084d60cb848a0d68652285922a0b082bd0d6d83e11498810cbc55e4a899623808df615480ee0ca855a0ac8f1e8208a1648a84d60af82c21d983590cac5520ac855e1568d364c88f561aa930a0ce82ea37d87790ace06e381a175081c5ae17140c72b08abe34d89462958f2102bc0ae3ae80c502bc0c6154855e15682b20ca832e02b8dfe0e084d616e82061a6930a2c2a082708438337c8552157855a1a6930a0ba40af02b9da603140af0ca82b2031855e0e0934e1568a462cc80b22d98a3a29780ae08185521578482358873e820811a136933a018805a0608bae1aa91390e0ca5a28e832a0ac80b2157855a37a8df62ef93b203f934e1aa930a164981e83a946d0cbc32a157855a1a6930a3db877d0acc55a157855202c82b2031432b80380c50accbc2803934e3db86aa4c28fa680640c713280c5098c69e09840c702c8b6e2d9855215680c63728bba3328f1e0ca82123578f3a14441f7140839d031c0c602c8b6e07d82630988a6d07dc2b2154855e156832e38181f638180b22f18bae154855e156848235884da135934e060850226a8fd203f43573dd968a11497410cbc0b22f18b6a154855e0e0897a0cb96820f68356008801a85043db7c782821b7432f10f81e60cb43833f183560168282357a10e0cb843d0d5df7a03942b302c8b66154855e15680ee0ac83da0d5a06e3c78c3e0ca930a1de82ea918805a44e8bae0e043570ac84fa37680b203b8b66154855a3f1a0e20178f3a43a835513ec2b265843db0ac855e156a06e1aa42b30ac8e06157855a85d86990acce063808df603b80b2154855e15684fa2f282b2135850285d83830e083d913ec9a23808dde37d80ee02c85521568b660d584a28388bd10d5cf1e8c2a0850accbca0baa1764c241f71cf82ea13e87a506dc95e0d583de10e85dd031c55e50740b306d8dda02c8e0681b82b207d85be7ff80c62b98f2116fc5523c7a00e)) (q (ReplayFast.packedGroup 6 0x76581ea24397ca37e8f6507ac8f21f78ce67808c363d941d306f806606d81d2039a23e0a641d301981b605e85c6082801506fc17a007806604681b606f81d205a805a171801e06f817a01981b604681d205a805a825801e06f817a01981b604681d20059daa3d29fda39841d3005856232c9da906fc21e06f817a028801e019811a00581b63c181ea3668ee68588e5e2eb81d208c8f620c8423300582364bc87fe0168d5e0b293e1087c1be04b86a60058066028801e093817a04681b63c181ea0a98d9a32c8ae62b08c4205082027dc9e0208787de878421f2438bd237ea34e31841bf05e80a2007806600581b63c181ea0a481be09341eb07a80a2019801e00585c252e81b6314858a17141eb05e8066005811a06d9ea2108406704b81ea05e8016087829a1a28496982855676d806628e85d21018cba80841eb04b81ea087c0161b1817a08782d507ac12e0a686961058321071c0b2024835d05ec01e1e8801e028847e017801605e826a1258a2505ec01e028847e05e8016017828a2c3830d05ec0160a086c60a6868a12581c64d8416f7009d3235f9d41028c172096816e87a80a105bc27a58c801e1e8a1ea58a811a05c88fa23a890a24181ea01682827b49ea22b58aca3b9829e40c9f8a462835e070888e08e823208f817a3d9866e37890f205b429f58a805a1558322007962a07a81721e888fa7a88eb632189060058f625f2a10239292f20a6816e14993e28789c31087c21e2da8b122098f49087c05e005821e2f295fa0c3427b05c890a209962907cc0a67c641eb87a81b707c811a07a8e32007801688994ba170827a612829e068912a7c7828601686d246287a218c825666a81b609f863620297b10a7c1ea38c984a213828909ec01e00581ea07ca22617094ba0608142005811a207816a2c481a244a9f1e0a0802a1b4918a1e8863218b932a94686361a289f63399d6645ba2ea40a90f107cc01e11f80a2096817107ac27a05c81ea09680a107ac01609e81f20a781722c481ea87b801609e81f205c8b1206882890a7c27a05c8b1200589d20a880a207c829e7eb8a2e0aad62a1b49f610a8c1722c48b320979fee23a86e6282429f241817107ac27a05c8b1209e82a20a78172007801624188fa07a82aa58a9632046a0a61b482b27d8a02e2cb94b634b918a0d7828a05087a233d8022764823a223998658692124dd896a48742b3007918a85342ab0a8a0a602842a300581f209780a107ccae62b38ada2b181f10a7c27a05c8b020a788fa40c41f31b381f10a7c27a0058f623b481722c088ee09fd84a0a281a287b424f0939e1909ec01e09f827a0738016093a1e286b8f0a0c8427b005801e09f824e17094ba11f863a0a7a1e2098a1ae3c282790a7c016007829e093427f005801e786847e04694ba09f81ce0a782a609882a2878a1ae0c842a73b88d990a7cb0e878427f005801e78685c252e847e18ea1e286b8b0e3c2826209ec6ce36d97ca0c8426333381ab06a8f49094c5fa17f9a69093cb76114844a702420b1628f49081ca3e2758f8907ecabe2c495ed07dc3c604541cf3d78325072cdfe0f2858106bcdfe24c41832c487e505dded23554137024809a13f8c92143411715c8042160406b3c482b201a9bde4a8406b3c480ee7b6a2c281b89a285d8dd60ac8eba397806a060826a7e681ca0709bea04d818e045814a5db4137880a3f24d84117045806a3c480ee7b6a2c2397817681b89a285d8dee37e82b23ae80ea1c681f620e9c327609d3a113811681ba1763c48dfa03b9eda8b08e5e01a80ea3ae871a268817607d883a0ac9c321dd818e6498dee060826a7e681c26fa81ae2c18b2604d9f5606d8ee60739e022f488b60b385a618b9b2a0d2936907dc18e052991d073cff210a41b75508ae906bcad6548973a58f973229f883a1c641830458eba03a81b5045cf1203b9eda8b082b2397806a7079cfe1e192a101acf1203b9eda8b08eba85d8f3203a8b366298116285806a4b440f323ea5f9031cc4e0c2844e1119a8d02fd55653c40b78df80f1010c4ca01040b30178f3902bc7ba163844211499f5010c0ae37c8042154855e15680b21a7841a0ba40b3157855202f804202b8df20478dfe0788e061c1855a37680b2144832a20f8dc6044843e0aaa00e07e80b606081ae8c281b62368fce38e80c60a9411f04786d506be0b63c741831578ae609a89e606d40b70739f5645692124a386f60af40b30aa80ae37c85520108e061c18dda3cc80be15784e20da843e80380b23f180b601690ea0a591624fa896247b40b715480b23f182aa15780be01080ae37c84e2803843e0c58dda06b818202d86d606d88da7ef8e5e2f196c906dc20a559843506bd13a0399e5e047c4ae07940b30aa83120d740af02c932604780ae37d8dca37a804202f8552157855a06b88c6241934e224895e06d948e60f9a767549d1a74b803630641b71bd8b0a30a959106bc1ae02c932604780be154855e3f1934e3238f4616291a2) (ReplayFast.packedGroup 6 0x19ca2fe150414f2eb985d04cc34a01f849e3fa411f75083327489d32950883e2f68b8e21f8c2e6c291120e58fa221b9c99031c37e0d89d3234c9a6902fc3a26c240af1dd9cf502add322b4a60a74340830889b09006cbe613c8c2d004c01202080c600880420068b1202a8e2e35c8f6d02ac0c60088e061c18dfe078801a04e8dda0108082004814e0da81ea04780aa22b9bd610fa00e02f8cc620f832d02ac01202080c600881163768dfe381801a2c4856a04e8042053836a07a8b32097a49287987c61c181e20cb883e4a880aa04c80ae069924a4a08d0218185864a29b4e36d87d27ef41a70048082031802237f8e06006814e0da8042924a1e602a8706078832e20f811604c8dda02b8bda0cc8d621bb81a64ac92562808cfe0fa92e23919b91069c14e0da802201080c63818dda006813a07a81870aea00e47341334b592964ab9e6e04c414f0318022381870637680ae006814e245a0324b7401b03180223818dda02080123f1801a9188f3a02b87060da90ea24592d64a582b647ba13604cc2ba470401b00480220318e0637f8042018804a224801a38b81e21c1832e20f843e02fd24e4a087024a3401b004802201685c6031808212b8f6e3f18019008c082004847e093811a00880be04c8b0e06941330048082093802202f8825008c47e046801203180823db82a617094ba333840a31485c600881b5031c082004846a04c80c611f811a18880c611f811a17094ba468863a06a8cce3248c520618e1506ac0c6093808200481aa02fc19e02fa1e106ac26a20d80c611f86d209a811a17094ba0048c522ba9a26069cb126f080624b89c124a84133031847e04685c252e80820048e2e3638d2a207841e32c8c523838fc6140913a04c86ae8f08a9e81541331c2826a1a4899d031c0420318e2e09a811a004811602081320d596422078fc66f0870a2678692369413301080c60fd808200481a64d340c7004808211a873d020c082659808206a80c6268813106acb062c9804206a87062d0811a28a825506aceba03b8f1e0109f1a2c18b26268814a0da811a3578256016964659485f259241332c1808203b8b2611f85c20468d5e04c825601685c6188863a2ba826a06a4083004806a3cc8f560b0401b8698f21004c0661eb820604680820108e0215b83f638b810e3638cb22dea3c28568166840820a004801a016818a171a08a084c322083c68e169420b9189ea22c48a02209827e1a39d91081c47e007873e06f808238087062ce92ed07ad8be22b818d020c08211f81e2007873e06f87a63a987d506fc0ee12e408301981be0fd8e0a0108e2e0468d8e32c810e2de84a205981da17186ce0209f8e07a88f60a241eb918824a08441db01682820a19ea29079d92068a24207641bf383a40e34a4023008801a8508fc506dc5ae2de8421061c11a1088b7a171826208388f63f1417b3268c5105dc04a5a7416b026a51d058c8f20188d5d057c0ee3f141472ee8475028c06689880a20059ef20398146058816a0a684ba03b815d05ac0160289ef20198499058c0661a0415f0059dd63178bfa078414700580a27bc8136019a2620fd8e5e0518f4a043a40e33d84d605984ba2c09dd6799a06231793ce6d38e3e2df41470598c962de806689880160468e5e0289ef204d8b260a6808215d841213584ba2c09e66818826241093cd020c01603b9bc20168b06020413701987ad03cc9b231640e70198145028c0a20058eca0398f79028c13605c8b662db80a20198b0200580f22d34137019815e8988b062dba04a09f8e5e2f4813603b8186171415f8988b062d2911e2d34137019a2622d28c5e039c29a05940a33a68171025c066025804a04685022c4828a09a8ace2b6881e8508ae604d81160ec83c609880e5025c502012811a2c480660a080a2121809637ca39223e815e28a82d1057d62a23e8b1201982aa7b4a5723dc4097046804a019848602594f1038ccce192409704682821408b2645280963338d9a6899511025c04a140914a03d8096028806603b857a046828204583ce0f183b20e68d222c480e205782a63da415f4528b269468ce654440e31048a2a2908ad62d1a3c608183da2e740a3012811a1408066121815e03880a203d415f04696321078cae04ad4ba170881d038c04a0468502121806653c80ee3da8502019811a012848653c8092026850e04a80e23c6851e4ca412b01980fe028d14a53c4067005801e028817a06f812a046804a140806652e85c2207816a05780fe4528321057c7a22c4801608e835e209813504bc15e002816104ac1be028801e04b83ba012817a046801652e81b60a689d21408b12095812a7b4817604d9df504ac01605e81be04b8502012812a358829a1a286963d9914a339851e2a288f24d4a24104ac1be04b804a005869604a81e9036c0da0d741eb6048321074c05236041bf06f817a028801e019811a00585c252e81b6074805a357881e0a182822a381762ba8d9a3b98cf68f58e36))) (q (q (ReplayFast.packedGroup 6 0x362807702b89ed008c51611f9a6a0d89d22362800e0209d22362851633a84ee00880731299cf5008dd22496920a3848c4a151892e493400f69a990e0039c0211f84aa008983200d836201c9d222458d8a01d9446408901a3f790d62d5a2d501ddc027488d8a643811a33a80760899c9a0239b0a9698c66143841d023dc027488d8a643891633a808e253a05e2af8ae2310408f4b6a3b648640777488d8a245807612a80c23e48fa23ea90d6409812e34485421c89cf501cd90e0039c02008983269a836200d807611f811a5c3971601c821604c80c26c28f963f6804205880967439c9a0b785ea74c9d4697185e63008bae666814e32f817901cd90e0039c02008983269a836200d807611f811a33a91ce01c816274382de74c822672680966c2808e3418fee2059076026805a047409b743999a06e92e288596762318c6e37e89c5025c00e700990e008983211f816274382de74c8c0269a83620e98096488801237e8bae03c8c6d025cd62361852e0199d4901cdc020d884aa0108fda407853202b9c01010e56e4459d3262c9d0d008c00e700990e69a804235880220269b0a0cd8bea01c9616012847e0469bc203b809631b407369a800e70080220269b0a0cd80720238fee3f6809e012847e0468cea0379f9e743811e44540230278042012800e11f811a6439c0269a802a04a9d322f6815e00880f5057c3662e3881626a886a8cb850225d9d0d008c04a77d9c0269a836611f811a00a9f56666a3be00f815e81080220609bc1057d70e5c58fd63dfa2de6c285e6054c426726412b358a46a37e85d60cc83d231b9d4a6c29c9a057878e912409f010800e11f9c026439a6a33a8e12054809e0d78129027d90e0039c027488cea69a847e0108e12054a05e24592523858d62026809e6c283362fa921a585a0360254153358811a140a29a054809a65d9b09054dd0e012802a77d812a5b29f564b8999a8ef89e25d49d4504ac04a03d8c4a8204043012800e700990e33a8042748891636292da77789528178152202a06e03d4043012800e6439c0212a9a6a33a80420cc816a0ea809a0e8816e726812a1518996743885a445412b11f811a5c397166f0812a77d8b120c0a51a0389cf649c86d21839c6105ac0420cc804a003847e0469c026439a6a33a9b0a021808e2fa8fee3f6811e700911674398b205b9615010c04a0039c026439a6a0109b0a02183360238fee3f6816a4459d0e21a9f9e03f416b003847e0468cea047dbc21438129010c00e7009a6a33a85d674c816e0d99221003d90e69a8cea5c397160039832012815a047845e6e2931a4028fde3e18042748816a06581926c285d68ff842674c886a7268b8e743836e7c841970cc839a07841938c983420759d3105ace061598c6e26c806a03f4043047990e1179b8a4c6901241884c231c800e60c89167109d320648d620108d0e05a8bea6c241930039832047845e6e2990e4c690124189c4274c83ce33a815a012970e5c5857e0648c028dea3fe21888860be979a674419333a8511047ccea003983205685166439a6a5c2971204581f604783320e683ce7269d229509b0a74ca5a61338c6631c95a26e284562a08ea23ab882a208810e3d290163e09d46743804209a81de1858bc61f69271056c01e0929d4a0f3856e74c871e4bc411f00398326439a6a34f811607d9d320cc839a7268b8e2f69b0a8c98fee7ae811e1408fc66e28c7241386b24348e2216aa5c5047c3326439b0a8c98fee41d9c9a0129a6a231813a23c9d0e01187c2885881627799d2179a5c666681a27de951200a9e76064400f02e823260c9a6a00d990e01d8cea093825e09881160cc800e056819615e8d9e37f811d065c4821359cf606d9b09056c03601d89122459d2238184a227089be74388162318159003c33269a803664380766e2827a231800e24489167488e0623c89c27438816056cba676c400f130810a0cc9a6a00d807607a815a6c28fb23eb83960039eba726819609f427b6439b8a130810a0cc80763f1827a07a815a6c28fae0e59eba726827f413a5c667486b2797427b24489160fe8e06748426311785466e2a2b224489167488e0626f425f3cc80762cd806a473825e045845e1519b8a04284c24c6900e3ee81560a382ae214425f01a91ce097833200d8cea0899c9a0f2839674c811e6c28b8e367a52e8c9425f0cc803601d8cea1208042152822672683ca0e59d320479b0a2cf8ffa3e880ca205883a743816223c9b8a26e810a24481e9093d90e33a8c6e01a91ce0978042098824e045426331b807611785466e2a2b2244891650a9d21097cc6e2c1806a097811615f845e41b8b5a6e2425f31b806a4738cea093dd4a31b9962827a262089911e7269d0e0f2839674c9b0a1c78ad1092c01e0c18c6d08fc11608cc01e088c0a231b421f03b8c6d082c07613182966378b3d081cf322d487a507ac086133a351078e3266c241b78c982963fe8fba04b41ab34c8461069d27220f866a) (ReplayFast.packedGroup 6 0x24803a70080426e2849231c800e014803e33a861e91a881621a9d3205b801b7438b8a0068a8623180b1013c00e00e804201281760248052700803e5c397160e3807a8fe84262a781ee2179c9a4578a621909cf61b586b61da9451012c03a0109b8a0038052700803e643810a0129b0a0e3a3fa2e1881621a9d327438b8a8cb91067a28e4e88a404b6439c026e2849231c803e0038cea0b98bea1419f0a4828d4e0ee9d327268eae39f9d45010c00e118800e3539d3201083ba726804a3ab9d45012c1d200340470038eae3609d45010ce82003403b003803a116804260c83b20928115010c232003803a79e9b0a01f845a00f81160eb83b67269d32089804212084da31d990e73d8ffa0828fa200180c1010c45a838857a367821d00edb8a003803a011401f00f801e31b9d4a0bb81ce48a403b003802260c803e0eb83b60e19c9a3159b0a089807e12d82f63fe8fa247380c20349c1600e88167a49d0d008c00e0ec802100fc03e0cc8046003403f0cc800e700803e60c837e0319d321188ebd00fc00e0179c0200f990e0cc8cea010807a03f9b0a0d39d3206a888202d9d220409251010c00e0cc8b920109c9a0908332003805e56a9c0200f8cea5c397166e2804a74c834e6c2850a50e404b0109c9a08e999a0908332003805e56aa436751803e643970e5c58bb634c892a4c6a4f2960900a74388161dc40430039c0200f833233a837a0dd834674c98326c281aa300850a610403f003803e60c83320109c02011c23e11b40430cc837e9309d3100fc00e0cc8022700811205d804200f9d31010c332014a47e07b809203e8a9e5c397160de834e7269b0a45781fe0be87fa8bb403f930800d008c24a045846d003da6a003802200f804260c80920cc970e5c5a46a74c83420db81526c240430dc83620cf808d00fc00e010804600f9b0a012813e412404b07f81f100fc03e01080460039c0273d87765aa983205d81fe27a4047010803e11f9c02003848213b83fe6c29cf61dd96aa60c817607f9c021dd801614c91e249f90221ca8f865214043003803e11f9c02008804213b9b0a73d8776011983227b8d86752806614a40470248176140804a07f835e8c2898e83d404369a800e008804e7438046044847e700970e5c58d9632c8c7a7c682767d0a51a33e8f3a1409b0a086813260c403f020803e60c80220039a6a0228016010845e3f59b8a11c9b0a02990561f181f274c80560e585667268eb275280625b79c9a0059832266848e08986764cc4063044881620e9d0e23c80621f883d6271405715f9e22015408b08c857a3678c6e03b89a2211408369a803e60c8022003848213884da6c29b8a2faa34a31c81123fb8fda010804e7438ba64348e2208c8082674811672683e297185e62eb999a0169d9244a984a08087d9020da6a120803e60c800e1389b0a8d28fee3f68022136804201382323ff90623fe8fa26e28c722fa9cf60209d4a4509d320f28dbd020dd0e41d807e00d8f3200781ca74c8b8e0d4883a13d8afa43480ce39b822d013c8f20188f3900fc00e00f804d015c9a231b403f33a815a008800e69aa52a0f181f6666803e0158d6215f84e21369b0a6e284720758fd68109d31015da6a003a52a666803e33a815a07d802201588162209d322e38bda87040570f1a2ad008c00e69a8cea748802260c8092020808a027815a94a83c602581f66669d32950803e2e38bda8108fe64368c2e205882a03e8056743409f33a800e0089832020808a7489c02362809e384922202f800e748802260c808233a808a7008d8a11f809e384922269a9d322e381760128112024970e5c5849e02ba0f620588966f09df6231952e2c480e2006a2ee743819e6d486d236d40af0129a6a08e86926668252173925a7519c620d7a202168409f0f496860819d4a019809b02b920d022da6a0269c0211f83660cd9d320229b09026c33269aa52a0259d320d09b0a138969218b826d025e52a666970e5c59686012892a0819d4a37f979a0949d45023dc0274c90566c24083003802260c804f7269a6a97185e666681a205d40230039a6a02e8022700808202590560239b0a726804e1e68b822e98ba27439d4697185e638c999a44a9d9227fa1c9025dd2233a9d329508b8e8ce408f0208022700800e69a90566c2808e1179b89023c33e005803602382164cf408374880227008082025971600384da5c38e2a33a812636398be09d854e3378b6a4159b0a01f9a6a0cf803631ea1da0629d0e856882e0269c9a08980ce3e48f7e1be9cf5026c3ca06b8222045409769a800e4159b0a0cf80366e2808e0899c9a0f2823d023c4b68d28ffa3e8807e03040830089c0269a9d220038cea74ca5422e38bda0dc883e30b910a44490763e8823204580826e287be6c283967268226805408308c9d325c3971604984da3378e2a15e8d8e2da8b7a00498be09d854e39989de27e84f67434023008800e145847e0209b0a1678e267d08cf9020da6a0d89d22)) (q (ReplayFast.packedGroup 5 0x6368016006811a05f841d006c01e1b581661a28019007c496059401b005a60a32e8f520a68b0e4a48a1235a82e1001c44a001400f0198229002c44e24e40070019d42003800a3ae801a4c78d36063801d006c00a0038022285875a0064023002800e03592a1002c00e00281ce4a8800e00280ea0bc400b00392f273d800a02892a1002c75a14f800a752401f052990d006c06a3ae8272473400f31b806631b92a273d800b0019d421dd876e7009c9a376800a15e857e0cc83ca0f183960eb9d3260c9b0a69a8be601f80368108b8e3f5a3663df870e0bd400b1dd9c020019d4212084ea13984de6439b0a6e28296021810a00281563ec8fae3e19eba40083ee2d786fe0bf400b0019d423768da2643857a1379b8a04284e66c2808612081160cc98e60558be63ec9d323e181ca9119c99001c022001800e0028386007400b700807200e801a7489c02362802200f800e33a802e002403b0088006006800e33a8e7a384402f0069d22362802200f800e488838e0e283920c0983272681a674c40230069d2200f9b0a0089c02362802e01d983100bdb0a00b8006003805235383ba74c8046726402f00380063349d0e0069d220089c02362803e33a92223848f8e35382da60c802e20b8d05008c006008801f0078115008c006003802260c801a74883b62a880a9002d20a96d9259001c01a748803e003846e1189c026e28d8a001a30e6434007003846e70084626e284920069d22362805e00f8cea00198320028e1200e838e6c284727b2403b91f854681b8479002de520034007003846e70084626e284920069d22362803e875853a001800a408901a3e684720329b0a20f83f274c401b010803a700803e026803e256803a0068042013805660c804a70040571e998327268782089929a473824670581b277b92e1013c01a60c80420139c9a089806a473404f010803e013920e01a91ce0ab8eba474404f006983200e9c0200f804b0038cea0ef838a74c816e6c2849e6058ad23df9d0e406806e2f382e214e404300e8135006c03a700800e33a801a1d680163539d3205b8042643804a01e9fd26c2404b019a17631b404333a800e0068016014811202c804254b84868bb40438ab80da83d401b003803a700803e0109b8a124804e6c280560f083ba74c9c9a006847240686768cc401b003804a014801a071a0f5006c03a33a800e01583c205b9d320139b0a0129c020109b8a1248c7200f881621a8019015c04e6c2804a) (ReplayFast.packedGroup 4 0x38006059801600295567c98e5e00881723b484762c48bbe20988ea00781d9008c16600280a200395563979f261a58006006801600096420d583f616580220098b120a181063f04027001801a02880160008536059800a003955639786967c996420d58022468863a165811a1a3821609a882636d805a070823a764888e00c8af60668bfa761402300183f6028800e09a801600a8c42007a519002c01a005800a00180a200083f60038026008802b00181660058b0e07e829a16540270068016002800602880020fd816600a8b122c3829a15d85963e981060099d7900ac0a20038023209819e0c8400b028800e0018166006801605c8ed205184762c48bbe20988ea29a81d9001c006039800a003826a1b88ee2148801a00181722c48016003826a00281663b488261b88aca2b58e1a096895e1b581a20839d921a28235002c006059817203b800e04e81422c488269038cca1b587ae07981a218d8dca37a856e780831e0998029001c1660018016006801206f800e88686d62098e3280181a2084400700680161cf8006028800d001e4b240d4003000800a0019a75002c00a6604003000800a70f401f00386d20038ee214883220068292468401b2f58066))))) (q (ReplayFast.packedGroup 2 0xc00201a40074a88003019800600580a20038002002801210387ae3489dda14840130028002028800e0018016148a0f277698627b48e868a38f9d002c00600680169039632004811a4118015000c0a2001801a005800a903963200480025908356046810e0958b6a2dea60d002c0a2) (ReplayFast.packedGroup 0 0x600092ee0619ff5000ceba00091ce0488005)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  intro h8 h16 h26 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u17 := (R (R (R (R (zp true [7,61] [16] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u60 := (R (R (R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u124 124) u126 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32153 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1072,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1072,Z1072⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 48 5 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1196 u95 95),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1987 70),(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1330 26),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,(zp false [17,23,27] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨Z967,(zp true [11,14,62] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1574,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1574,Z1574⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1104,(zp true [19,26,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1858,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z1858,Z1858⟩,⟨Z2667,(zp false [23,54,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 54 5 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1226 u8 8),(zp true [26,41,55] [] 0 0 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2038,(zp false [9,17,63] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2830,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z611,(R (R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),Z611,Z611⟩,⟨Z1401,(zp false [3,63] [46] 0 1 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z993,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1590,(zp false [53,63] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨Z2482,(zp false [20,23,51] [] 0 0 (by decide)),Z2482,Z2482⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 33 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1148,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1882,(zp false [3,53,63] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z347 u72 72),(m.conC 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2066,(zp false [9,27,53] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2848,(zp false [51,53,57] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u60 Z1431 60),(zp false [17,53] [46] 0 1 (by decide)),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z1009,(zp true [14,19,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u16 Z1637 16),(zp false [3,17,18] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2522,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 41 5 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1164,(zp true [22,26,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z1939 u97 97),(zp false [6,20,27] [] 0 0 (by decide)),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2763,(zp false [27,39,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2100 u72 72),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z883,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨Z1477,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1477,Z1477⟩,⟨bk109.2.1.1.1.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u60 (zl 59 0 [58,57,51,43,27] (by decide)) 60)⟩,⟨⟨Z1031,(zp true [14,26,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R Z1754 u33 33),(zp false [3,18,51] [] 0 0 (by decide)),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1083,(zp true [14,41,62] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R Z1833 u97 97),(zp false [3,27,39] [] 0 0 (by decide)),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 51 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1200 u95 95),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1996,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2811,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z2811,Z2811⟩⟩,⟨⟨Z559,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z559,Z559⟩,⟨Z1365,(zp false [3,17] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨Z2206,(zp false [17,23,51] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z979,(zp true [11,19,38] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1578,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 30 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1113,(zp true [19,28,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1864,(zp false [3,33,53] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z320,(m.conC 9 (by decide)),Z320,Z320⟩,⟨Z1231,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1231,Z1231⟩,⟨Z2047,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2047,Z2047⟩,⟨Z2835,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z2835,Z2835⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1411 u95 95),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u60 (R u26 (zu 57 0 [59,41,25] (by decide)) 26) 60)⟩,⟨⟨Z997,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨Z1594,(zp false [3,6,20] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R Z2486 u80 80),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zu 63 0 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1152,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨Z1886,(zp false [6,17,23] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 62 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1292,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1292,Z1292⟩,⟨Z2077,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1447,(zp false [18,23] [46] 0 1 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.2.1.1,(zp false [17,39,63] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z1019,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1019,Z1019⟩,⟨(R u16 Z1644 16),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 42 3 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1168,(zp true [22,28,31] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z1966 u6 6),(zp false [6,20,53] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2781 u126 126),(zp false [27,51,57] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z500,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z500,Z500⟩,⟨(R u26 Z1316 26),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,18,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1510,(zp false [23,53] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z1035,(zp true [14,28,31] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1769,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1769,Z1769⟩,⟨Z2574,(zp false [23,24,53] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1093 u81 81),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1843,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z1843,Z1843⟩,⟨(R u60 Z2646 60),(zp false [23,39,51] [] 0 0 (by decide)),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1212,(zp true [26,28,62] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2020,(zp false [6,39,53] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2817,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2817,Z2817⟩⟩,⟨⟨Z579,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨Z1378,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1378,Z1378⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,23,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z984 u81 81),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1582,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u70 Z1127 70),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1873,(zp false [3,39,57] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),(zb 59 0 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1238,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1238,Z1238⟩,⟨Z2051,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),Z2051,Z2051⟩,⟨Z2840,(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1416 26),(zp false [17,23] [40] 1 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2241 107),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨Z1001,(zp true [14,19,22] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u16 Z1628 16),(zp false [3,6,39] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(zp false [20,27,33] [] 0 0 (by decide)),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1156,(zp true [21,22,37] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk45.1.1.2.2.1,(zp false [6,17,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 62 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2083,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2083,Z2083⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [18,63] [46] 0 1 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk45.1.2.2.2.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(R u60 (zu 59 0 [58,51,27] (by decide)) 60)⟩,⟨⟨Z1023,(zp true [14,22,31] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(zp false [3,17,53] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 47 0 (by decide)),Z177,Z177⟩,⟨Z1180,(zp true [22,31,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1975,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(zp false [27,53,63] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1320 26),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1516 u94 94) u95 95),(zp false [24,57] [46] 0 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.1.2.1.1.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.2.2.1⟩,⟨⟨Z1039,(zp true [14,28,62] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨(R Z1779 u97 97),(zp false [3,20,53] [] 0 0 (by decide)),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨bk49.2.1.2.1.1,(zp false [23,27,39] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1851,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1851,Z1851⟩,⟨Z2660,(zp false [23,51,57] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1222 u8 8),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2028,(zp false [9,17,24] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2821,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z594,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z594,Z594⟩,⟨Z1389,(zp false [3,51] [46] 0 1 (by decide)),Z1389,Z1389⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,24,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z989,(zp true [11,31,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1586,(zp false [33,57] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 0 (by decide)),Z88,Z88⟩,⟨Z1134,(zp true [19,35,62] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1878,(zp false [3,51,57] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.2.1.2.1,(R (zp false [24,30,51] [] 0 0 (by decide)) u95 95),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z342,(zb 59 3 (by decide)),Z342,Z342⟩,⟨(R Z1248 u72 72),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2057,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2844,(zp false [33,53,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u60 Z1423 60),(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨Z1005,(zp true [14,19,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1632,(zp false [3,9,20] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 39 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1160,Z1160⟩,⟨bk109.1.1.2.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2756 u62 62),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z459,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R u26 Z1308 26),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2092,(zp false [17,18,20] [] 0 0 (by decide)),Z2092,Z2092⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1466,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u60 (zu 59 0 [63,51,27] (by decide)) 60)⟩,⟨⟨Z1027,(zp true [14,22,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R (R Z1676 u80 80) u95 95),(zp false [3,18,23] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(m.conC 10 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1187,(zp true [22,35,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u70 Z1982 70),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2796,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z2796,Z2796⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1324 26),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,(zp false [17,20,53] [] 0 0 (by decide)),Z2179,Z2179⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨(R Z958 u17 17),(R (R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u26 Z1524 26),(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z1064 u17 17),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1784,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1076,(zp true [14,35,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z194,(zb 51 0 (by decide)),Z194,Z194⟩,⟨Z1197,(zp true [22,47,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u70 Z1988 70),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2808,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2808,Z2808⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1331 26),(zp true [47,55,62] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2203,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨Z968,(zp true [11,19,26] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1575,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1106,(zp true [19,26,38] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1859,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),Z1859,Z1859⟩,⟨Z2670,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 55 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1227 u8 8),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2043,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z2831,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1407 u95 95),(zp false [6,9] [40] 1 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.1.2.2.1.1,(zp false [17,27,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u60 (zu 57 0 [56,59,41] (by decide)) 60)⟩,⟨⟨Z994,(zp true [11,37,62] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1591,(zp false [53,63] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨(R Z2483 u80 80),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u60 (zu 63 0 [59,55,47] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1149,(zp true [19,38,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1883,(zp false [6,9,23] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.1.1,(zp false [24,57,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z348 u72 72),(m.conC 7 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1255 26),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2849,(zp false [51,53,63] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u60 Z1433 60),(zp false [17,57] [40] 1 0 (by decide)),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [17,33,63] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z1016,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1016,Z1016⟩,⟨(R u16 Z1639 16),(zp false [3,17,20] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 42 0 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1165,(zp true [22,26,31] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1943,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨Z2764,(zp false [27,39,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1313 26),(zp true [35,37,55] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2101 u72 72),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1489,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z1489,Z1489⟩,⟨bk109.1.2.2.1.2,(zp false [18,20,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u60 (zl 59 0 [58,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z1032,(zp true [14,26,55] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R Z1755 u33 33),(zp false [3,18,53] [] 0 0 (by decide)),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨bk113.2.1.1.1.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 21 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1089 u81 81),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1837,(zp false [3,27,51] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2626,(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),Z2626,Z2626⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 51 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1201,(zp true [26,28,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2006,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨Z2812,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z2812,Z2812⟩⟩,⟨⟨Z565,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1368,(zp false [3,18] [46] 0 1 (by decide)),Z1368,Z1368⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z980,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z980,Z980⟩,⟨Z1579,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 30 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1119 u6 6),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1866,(zp false [3,39,51] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2677,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R Z321 u8 8),(zb 55 4 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,(zp true [26,55,62] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2048,(zp false [9,20,33] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2836,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z2836,Z2836⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1412 u95 95),(zp false [17,18] [46] 0 1 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,27,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨Z998,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1596,(zp false [3,6,23] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1153,(zp true [19,55,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1887,(zp false [6,17,27] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z406,(zb 62 2 (by decide)),Z406,Z406⟩,⟨Z1293,(zp true [31,35,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2078,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2078,Z2078⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1456,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1456,Z1456⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z1020,(zp true [14,21,62] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R u16 Z1645 16),(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 42 4 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1175,(zp true [22,28,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R Z1967 u6 6),(zp false [6,20,54] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2782 u126 126),(zp false [27,51,63] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1317 26),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,18,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),(zp false [23,53] [46] 0 1 (by decide)),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.1.2.2.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z1036,(zp true [14,28,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1771,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),Z1771,Z1771⟩,⟨Z2575,(zp false [23,24,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1094 u81 81),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1847,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1847,Z1847⟩,⟨Z2647,(zp false [23,39,53] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1214,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1214,Z1214⟩,⟨Z2023,(zp false [6,51,57] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2818,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,(zp false [3,33] [40] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(zp false [17,24,27] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1583,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [18,51,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1128,(zp true [19,31,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1875,(zp false [3,39,63] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2681,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z326,(zb 59 1 (by decide)),Z326,Z326⟩,⟨Z1240,(zp true [28,31,62] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z2052,(zp false [9,23,51] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2841,(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u60 (R u26 Z1417 26) 60),(zp false [17,23] [46] 0 1 (by decide)),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨Z2242,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨Z1002,(zp true [14,19,28] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1629,(zp false [3,6,53] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.1.2.1,(zp false [20,27,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1157,(zp true [21,22,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk45.1.1.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2744,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z2744,Z2744⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [31,38,62] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2086,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [20,23] [46] 0 1 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.1.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u60 (zu 59 0 [57,63,51] (by decide)) 60)⟩,⟨⟨Z1024,(zp true [14,22,35] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨(R (R Z1673 u94 94) u95 95),(zp false [3,17,54] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 47 1 (by decide)),Z181,Z181⟩,⟨Z1181,(zp true [22,31,55] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u70 Z1976 70),(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2786 u126 126),(zp false [27,57,63] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1321 26),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),Z2176,Z2176⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z936,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨(R Z1518 u95 95),(zp false [27,51] [40] 1 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.2.1.2.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z1041,(zp true [14,31,35] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R Z1780 u97 97),(zp false [3,20,54] [] 0 0 (by decide)),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,27,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1099,(zp true [19,22,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1852,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1852,Z1852⟩,⟨Z2661,(zp false [23,53,54] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 54 2 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1223,(zp true [26,37,47] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2032,(zp false [9,17,27] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2822,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2822,Z2822⟩⟩,⟨⟨Z599,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨Z1390,(zp false [3,53] [40] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.2.1.1.1.1,(zp false [17,24,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z990,(zp true [11,35,37] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1587,(zp false [51,54] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨Z2435,(zp false [18,53,63] [] 0 0 (by decide)),Z2435,Z2435⟩,(R u60 (zu 63 0 [62,59,55] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u70 Z1137 70),(zp true [19,37,47] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1879,(zp false [3,51,63] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.1.2.2.1,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z343,(zb 59 4 (by decide)),Z343,Z343⟩,⟨(R Z1250 u72 72),(zp true [28,41,47] [] 0 0 (by decide)),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2060,(zp false [9,24,57] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2845,(zp false [33,53,63] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u60 (R u26 Z1426 26) 60),(zp false [17,39] [46] 0 1 (by decide)),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨Z1006,(zp true [14,19,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R u16 Z1633 16),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.1,(zp false [20,27,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨Z139,(zb 41 0 (by decide)),Z139,Z139⟩,⟨Z1161,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨bk109.1.1.2.1.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2757,(zp false [27,33,51] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R u26 Z469 26),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1309 26),(zp true [31,47,62] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2097 u72 72),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1467,(zp false [20,53] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(zp false [17,57,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 (zl 59 0 [58,57,63,51,43] (by decide)) 60)⟩,⟨⟨Z1028,(zp true [14,26,28] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 6 3 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 48 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,(zp true [22,37,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u70 Z1984 70),(zp false [6,27,51] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2797,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1325 26),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(zp false [17,20,54] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨(R Z959 u17 17),(R (R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u26 Z1530 26),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk45.2.2.1.1.1,(zp false [18,27,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z1065 u17 17),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1077,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1077,Z1077⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1198 u95 95),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1989 70),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2809,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2809,Z2809⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1360,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2204,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z2204,Z2204⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨Z971,(zp true [11,19,31] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1576,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1576,Z1576⟩,⟨bk109.2.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 29 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1108,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1862,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),Z1862,Z1862⟩,⟨Z2673,(zp false [24,27,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 55 2 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1228,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1228,Z1228⟩,⟨Z2044,(zp false [9,20,23] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2833,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1408 u95 95),(zp false [6,17] [40] 1 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨Z995,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨Z1592,(zp false [54,57] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2484 u80 80),(zp false [20,23,54] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u60 (zu 63 0 [59,55,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 35 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1150,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1150,Z1150⟩,⟨Z1884,(zp false [6,17,18] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 62 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1258 26),(zp true [28,55,62] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2073 u8 8),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2850,(zp false [53,54,63] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1444,(zp false [17,63] [40] 1 0 (by decide)),Z1444,Z1444⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z1017,(zp true [14,19,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R u16 Z1642 16),(zp false [3,17,23] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 42 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1166,(zp true [22,26,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1955,(zp false [6,20,39] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2772,(zp false [27,39,63] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1314 26),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,18,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨(R Z906 u17 17),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1492,(zp false [23,39] [46] 0 1 (by decide)),Z1492,Z1492⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u60 (zl 59 0 [57,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z1033,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1033,Z1033⟩,⟨(R Z1756 u33 33),(zp false [3,18,54] [] 0 0 (by decide)),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1090 u81 81),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1840,(zp false [3,27,53] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2628,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z2628,Z2628⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 53 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1208,(zp true [26,28,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2017,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),Z2017,Z2017⟩,⟨Z2815,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1371,(zp false [3,23] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,23,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨Z982,(zp true [11,21,22] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1580,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,33,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 30 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1122,(zp true [19,31,47] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1869,(zp false [3,39,53] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z323 u8 8),(zb 56 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1234,Z1234⟩,⟨Z2049,(zp false [9,20,63] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2837,(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),Z2837,Z2837⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1413,(zp false [17,20] [40] 1 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z999,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨Z1625,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1625,Z1625⟩,⟨bk49.1.1.1.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1154,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1154,Z1154⟩,⟨Z1888,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1296,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨Z2080,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨Z750,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨(R Z1460 u90 90),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,51,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z1021,(zp true [14,22,26] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1647,(zp false [3,17,39] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 44 1 (by decide)),Z175,Z175⟩,⟨Z1177,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z1969 u6 6),(zp false [6,23,24] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2783,(zp false [27,53,54] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1318 26),(zp true [35,55,62] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R Z932 u81 81),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1514 u94 94) u95 95),(zp false [23,57] [40] 1 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z1037,(zp true [14,28,55] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1772,(zp false [3,20,39] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(zb 23 5 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(zp true [19,22,28] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1849,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,⟨(R u60 Z2648 60),(zp false [23,51,53] [] 0 0 (by decide)),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1216,(zp true [26,31,62] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z2025,(zp false [6,53,54] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2819,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z589,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨Z1385,(zp false [3,39] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z986 u81 81),(zp true [11,28,47] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1584,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [18,51,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u70 Z1131 70),(zp true [19,35,37] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1876,(zp false [3,51,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z340,(zb 59 2 (by decide)),Z340,Z340⟩,⟨Z1242,(zp true [28,35,55] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2054,(zp false [9,23,57] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2842,(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u60 Z1420 60),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z1003,(zp true [14,19,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1630,(zp false [3,6,54] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1158,(zp true [21,22,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk45.1.2.1.1.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2750,(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),Z2750,Z2750⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2087,(R (zp false [9,30,51] [] 0 0 (by decide)) u95 95),Z2087,Z2087⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1464 u124 124),(zp false [20,24] [40] 1 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk45.2.1.1.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u60 (zu 59 0 [57,63,27] (by decide)) 60)⟩,⟨⟨Z1025,(zp true [14,22,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(zp false [3,17,63] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.2.1.1,(zp false [20,33,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 47 3 (by decide)),Z182,Z182⟩,⟨Z1184,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1184,Z1184⟩,⟨(R u70 Z1979 70),(zp false [6,23,54] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2787,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1322 26),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,(zp false [17,20,39] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨Z941,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨(R u26 Z1520 26),(zp false [27,53] [40] 1 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2328 109),(zp false [18,27,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨Z1044,(zp true [14,31,55] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R Z1781 u97 97),(zp false [3,20,57] [] 0 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,27,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1100,(zp true [19,26,28] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1853,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2664,(zp false [23,53,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(m.conC 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1224 u8 8),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2034,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2034,Z2034⟩,⟨Z2823,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2823,Z2823⟩⟩,⟨⟨Z605,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨Z1394,(zp false [3,53] [46] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z991,(zp true [11,35,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1588,(zp false [51,57] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨(R u16 Z2455 16),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u60 (zu 63 0 [62,59,47] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 33 2 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨(R u70 Z1140 70),(zp true [19,37,55] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1880,(zp false [3,53,54] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.2.1,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z345,(zb 59 5 (by decide)),Z345,Z345⟩,⟨(R Z1251 u72 72),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2061,(zp false [9,24,63] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2846,(zp false [39,53,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u60 (R u26 Z1428 26) 60),(zp false [17,51] [46] 0 1 (by decide)),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk43.2.2.2.1.1⟩,⟨⟨Z1007,(zp true [14,19,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1634,(zp false [3,9,39] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 41 1 (by decide)),Z141,Z141⟩,⟨Z1162,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1162,Z1162⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2759 u62 62),(zp false [27,33,53] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1310 26),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2098 u72 72),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1468,(zp false [20,57] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u60 (zl 59 0 [58,57,63,51,27] (by decide)) 60)⟩,⟨⟨Z1029,(zp true [14,26,31] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1731,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),Z1731,Z1731⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,51,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 48 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1193,Z1193⟩,⟨(R u70 Z1985 70),(zp false [6,27,53] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2801,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z2801,Z2801⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1326 26),(zp true [41,55,62] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2198,(zp false [17,20,57] [] 0 0 (by decide)),Z2198,Z2198⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R Z960 u17 17),(zp true [11,14,35] [] 0 0 (by decide)),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 62 0 [60,54,30] (by decide))⟩,⟨⟨(R Z1068 u17 17),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(zb 20 4 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1082,Z1082⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u95 95),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 51 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R Z1199 u95 95),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1990,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z1990,Z1990⟩,⟨Z2810,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1361,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1361,Z1361⟩,⟨Z2205,(zp false [17,23,39] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z972,(zp true [11,19,35] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1577,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 29 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1110,(zp true [19,26,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1863,(zp false [3,33,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2675 u124 124),(zp false [24,27,57] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,(zb 55 3 (by decide)),Z300,Z300⟩,⟨Z1229,(zp true [26,47,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2046,(zp false [9,20,27] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2834,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1409 u95 95),(zp false [6,23] [40] 1 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,27,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u60 (zu 57 0 [59,49,41] (by decide)) 60)⟩,⟨⟨Z996,(zp true [11,41,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1593,(zp false [3,6,17] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R Z2485 u80 80),(zp false [20,23,63] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u60 (zu 63 0 [59,47,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 35 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1151,(zp true [19,47,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1885,(zp false [6,17,20] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(m.conC 6 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1267,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1267,Z1267⟩,⟨Z2076,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z2851,(zp false [53,57,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z724,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1445,(zp false [17,63] [46] 0 1 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z1018,(zp true [14,21,22] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1643,(zp false [3,17,27] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.2.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 42 2 (by decide)),Z165,Z165⟩,⟨Z1167,(zp true [22,26,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z1965 u6 6),(zp false [6,20,51] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2773,(zp false [27,51,53] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1315 26),(zp true [35,41,55] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,18,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z922,(R (R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),Z922,Z922⟩,⟨Z1509,(zp false [23,51] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.1.2,(zp false [18,23,33] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z1034,(zp true [14,26,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1768,(zp false [3,20,27] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1091 u81 81),(zp true [14,55,62] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1841,(zp false [3,27,63] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u60 Z2645 60),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 53 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1210,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1210,Z1210⟩,⟨Z2018,(zp false [6,33,57] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2816,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1377,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1377,Z1377⟩,⟨bk43.2.1.1.1.1,(zp false [17,23,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R Z983 u81 81),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1581,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 30 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u70 Z1124 70),(zp true [19,31,55] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1870,(zp false [3,39,54] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z324 u8 8),(m.conC 2 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,(zp true [28,31,55] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2050,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨Z2838,(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1415 26),(zp false [17,20] [46] 0 1 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z1000,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1000,Z1000⟩,⟨Z1627,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),Z1627,Z1627⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,27,30] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 37 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1155,(zp true [21,22,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1889,(zp false [6,17,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2731,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [31,38,55] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2081,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2081,Z2081⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp false [18,51] [46] 0 1 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u60 (zu 59 0 [58,57,63] (by decide)) 60)⟩,⟨⟨Z1022,(zp true [14,22,28] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1669,(zp false [3,17,51] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨Z176,(m.conC 4 (by decide)),Z176,Z176⟩,⟨Z1178,(zp true [22,28,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1973 70),(zp false [6,23,27] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2784 u126 126),(zp false [27,53,57] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨(R u26 Z1319 26),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,(zp false [17,20,27] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1515 u94 94) u95 95),(zp false [24,57] [40] 1 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z1038,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1038,Z1038⟩,⟨Z1774,(zp false [3,20,51] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 25 1 (by decide)),Z35,Z35⟩,⟨Z1096,(zp true [19,22,55] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1850,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨Z2651,(zp false [23,51,54] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1219,(zp true [26,35,55] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2026,(zp false [6,53,63] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2820,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z593,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z593,Z593⟩,⟨Z1388,(zp false [3,39] [46] 0 1 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1585,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,53,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u70 Z1133 70),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1877,(zp false [3,51,54] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(m.conC 8 (by decide)),Z341,Z341⟩,⟨Z1245,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1245,Z1245⟩,⟨Z2055,(zp false [9,24,27] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2843,(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u60 Z1422 60),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u60 bk43.2.2.2.2.1.1 60)⟩,⟨⟨Z1004,(zp true [14,19,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u16 Z1631 16),(zp false [3,6,57] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 39 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1159,(zp true [21,22,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk109.1.1.2.1.1,(zp false [6,17,63] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2755 u62 62),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z455,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z455,Z455⟩,⟨(R Z1306 u81 81),(zp true [31,47,55] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2089,(zp false [9,39,63] [] 0 0 (by decide)),Z2089,Z2089⟩,(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u60 (zu 59 0 [57,51,27] (by decide)) 60)⟩,⟨⟨Z1026,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1026,Z1026⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(zp false [3,18,20] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 47 4 (by decide)),Z187,Z187⟩,⟨Z1186,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨Z1981,(zp false [6,23,57] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2795,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z2795,Z2795⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1323 26),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,(zp false [17,20,51] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R Z957 u17 17),(R (R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1521,(zp false [27,54] [40] 1 0 (by decide)),Z1521,Z1521⟩,⟨Z2329,(zp false [18,27,51] [] 0 0 (by decide)),Z2329,Z2329⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R Z1063 u17 17),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z1782 u97 97),(zp false [3,20,63] [] 0 0 (by decide)),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨bk49.2.1.1.2.2.1,(zp false [23,27,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1102,(zp true [19,26,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1856,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨Z2666,(zp false [23,53,63] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 54 4 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1225 u8 8),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2035,(zp false [9,17,57] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2828,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨Z607,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),Z607,Z607⟩,⟨Z1395,(zp false [3,57] [40] 1 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z992,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1589,(zp false [53,57] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨Z2456,(zp false [20,23,39] [] 0 0 (by decide)),Z2456,Z2456⟩,(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1143 u94 94),(zp true [19,38,55] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1881,(zp false [3,53,57] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,33,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z346,(m.conC 0 (by decide)),Z346,Z346⟩,⟨(R Z1252 u72 72),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2063,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,⟨Z2847,(zp false [39,57,63] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u60 (R u26 Z1429 26) 60),(zp false [17,53] [40] 1 0 (by decide)),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u60 bk43.2.1.2.2.2.2 60),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),(R u60 bk43.2.1.2.2.2.2 60),(R u60 bk43.2.1.2.2.2.2 60)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z1008,(zp true [14,19,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u16 Z1635 16),(zp false [3,9,53] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 41 3 (by decide)),Z161,Z161⟩,⟨Z1163,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2760 u62 62),(zp false [27,33,63] [] 0 0 (by decide)),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z481 u14 14),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1311 26),(zp true [31,55,62] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2099 u72 72),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1471,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1471,Z1471⟩,⟨bk109.1.2.2.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u60 (zl 59 0 [58,57,63,43,27] (by decide)) 60)⟩,⟨⟨Z1030,(zp true [14,26,41] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1742,(zp false [3,18,39] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.1,(zp false [20,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(zb 48 2 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1195 u95 95),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1986,(zp false [6,27,63] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2803,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z2803,Z2803⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1327 26),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,(zp false [17,20,63] [] 0 0 (by decide)),Z2201,Z2201⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R Z962 u17 17),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1573,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1573,Z1573⟩,⟨bk109.2.2.1.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zu 62 0 [58,54,30] (by decide))⟩,⟨⟨Z1070,(zp true [14,35,55] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
