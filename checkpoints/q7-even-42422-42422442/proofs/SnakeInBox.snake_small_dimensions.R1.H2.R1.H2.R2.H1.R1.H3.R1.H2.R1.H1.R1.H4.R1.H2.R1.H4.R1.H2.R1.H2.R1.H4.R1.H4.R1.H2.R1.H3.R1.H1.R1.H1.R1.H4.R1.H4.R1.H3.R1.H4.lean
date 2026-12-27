import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s19674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94562295316508) (lf 90117) (lf 90117)) (node (lf 837764100167843978) (lf 7010555456314998652936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858284177) (lf 96764808724528) (lf 114912858284177) (lf 114912858284177)) (lf 3244331)) (node (node (lf 2885787659) (lf 1134993975837900830) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 792710507210866700) (lf 133603213598867) (lf 133603213598867)) (lf 2056395) (lf 3342709)) (node (node (lf 44533509398537) (lf 123153758814262) (lf 44533509398537) (lf 44533509398537)) (node (lf 69823216705591) (lf 87970863284244) (lf 69823216705591) (lf 69823216705591)) (lf 16040911047) (lf 1134996726899245086)) (node (node (lf 12550660251) (lf 950352990869733412) (lf 12550660251) (lf 12550660251)) (node (lf 1679437) (lf 765702103586127908) (lf 1679437) (lf 1679437)) (lf 68727329169461) (lf 954842291477331984))) (node (node (node (lf 1335443) (lf 138546787024924) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 1071931485487693832) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 1071971067906293840) (lf 64327135043605) (lf 64327135043605)) (lf 3195205)) (node (node (lf 24740957921293) (lf 900814488306450476) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 1062926485658894348) (lf 1531963) (lf 1531963)) (lf 15101305037) (lf 107212047826960)) (node (node (lf 97316510998665) (lf 1135019264605519936) (lf 97316510998665) (lf 97316510998665)) (node (lf 1630403) (lf 792723705108496420) (lf 1630403) (lf 1630403)) (lf 15772246187) (lf 138546787147830)) (node (node (lf 105014166282391) (lf 116009886089258) (lf 105014166282391) (lf 105014166282391)) (node (lf 114912724033677) (lf 8707800041680603316260) (lf 114912724033677) (lf 114912724033677)) (lf 16846250171) (lf 94560953008152))) (node (node (node (lf 13221568645) (lf 112155286831132) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 8707529812508821061644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 974871) (lf 3375445)) (node (node (lf 112711552835717) (lf 1008908577555300404) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362559541) (lf 747675610448707598) (lf 4362559541) (lf 4362559541)) (lf 1585320401457348688) (lf 138551552344088)) (node (node (lf 10134659219) (lf 1008922873220038740) (lf 10134659219) (lf 10134659219)) (node (lf 8412670170696942895236) (lf 801734202898137130) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135037413930401964) (lf 138551552344128)) (node (node (lf 319523) (lf 6493884492663606050824) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 8707655929791062081578) (lf 131405666967755) (lf 131405666967755)) (lf 3326211) (lf 102258474123288))) (node (node (node (lf 13355835527) (lf 954876376337989660) (lf 13355835527) (lf 13355835527)) (node (lf 7449600039) (lf 8781388846397831544844) (lf 7449600039) (lf 7449600039)) (lf 680011) (lf 3211625)) (node (node (lf 711647915559436422) (lf 138546921832500) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8389042221) (lf 8781532962685419290638) (lf 8389042221) (lf 8389042221)) (lf 1990891) (lf 116561319460892)) (node (node (lf 14228299908) (lf 1004399483322499084) (lf 14228299908) (lf 14228299908)) (node (lf 114912455614661) (lf 104464342908990) (lf 114912455614661) (lf 114912455614661)) (lf 7449976881) (lf 79169132363792)) (node (node (lf 126455045701766) (lf 792721504474628104) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535523123217) (lf 8707664940288851722288) (lf 44535523123217) (lf 44535523123217)) (lf 3408153) (lf 123151745286168)))) (node (node (node (node (lf 1106053) (lf 954857684640038940) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 8707655911099364409352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085556881) (lf 8781505960878864318514) (lf 123709085556881) (lf 123709085556881)) (lf 3162419)) (node (node (lf 10403029131) (lf 900806791725056030) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 801717707270930444) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1810525) (lf 3219847)) (node (node (lf 10035389090457605734408) (lf 1008908577555349562) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228309023) (lf 738671710534139924) (lf 4228309023) (lf 4228309023)) (lf 1621353597059760200) (lf 10939269172)) (node (node (lf 1946378253) (lf 1062965521542905892) (lf 1946378253) (lf 1946378253)) (node (lf 100344237589254090412032012) (lf 7674638258362913259556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13724936101521842143284) (lf 927820693310537744))) (node (node (node (lf 872488965) (lf 109955995058204) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 720654015100207116) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 1071971068308996176) (lf 121510330671253) (lf 121510330671253)) (lf 3342661)) (node (node (lf 80999653353768227677749252) (lf 1008900880973955116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911276715) (lf 666610817961197582) (lf 105015911276715) (lf 105015911276715)) (lf 16980353229) (lf 1134986279256612880)) (node (node (lf 114910844559501) (lf 113258154016832) (lf 114910844559501) (lf 114910844559501)) (node (lf 97926681079912863791333380) (lf 936838893184614436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389500973) (lf 927848738104918074)) (node (node (lf 8191210140627843104918) (lf 1004407182319927344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130305886822541) (lf 8781713118765142343716) (lf 130305886822541) (lf 130305886822541)) (lf 16980599021) (lf 109955994845208))) (node (node (node (lf 11074183301) (lf 138546787123228) (lf 11074183301) (lf 11074183301)) (node (lf 3288686631) (lf 792721504743063564) (lf 3288686631) (lf 3288686631)) (lf 1827015) (lf 3359063)) (node (node (lf 918828891447050372) (lf 112155286831156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857197) (lf 8781415869095107444750) (lf 3959857197) (lf 3959857197)) (lf 15101206689) (lf 10939170844)) (node (node (lf 12013756563) (lf 1004399483054063624) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 93469226631210) (lf 13893181639) (lf 13893181639)) (lf 8523735119) (lf 112163273293900)) (node (node (lf 1368227) (lf 8707493781512778776584) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 8707718980185845383210) (lf 131405532684431) (lf 131405532684431)) (lf 3211529) (lf 116553870114840))) (node (node (node (lf 40133852274697) (lf 1008922871206674460) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 8781397853597086302220) (lf 1450033) (lf 1450033)) (lf 104576584825608356753915930) (lf 3244397)) (node (node (lf 927828394321764486) (lf 109955995140150) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11658900736126495391788) (lf 8781587005880947834894) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 7047258181) (lf 138551552344092)) (node (node (lf 3691241495) (lf 950356287928270862) (lf 3691241495) (lf 3691241495)) (node (lf 936859236700815496) (lf 1062957274937262148) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315726417) (lf 79168327090192)) (node (node (lf 1450151) (lf 1071944681372106760) (lf 1450151) (lf 1450151)) (node (lf 44535388905489) (lf 855780694008774704) (lf 44535388905489) (lf 44535388905489)) (lf 3391773) (lf 116556688949272)))) (node (node (node (node (lf 1597573) (lf 3624304668) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7674701293364533772296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 8781587032269226901566) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277117)) (node (node (lf 11476787339) (lf 86869874835486) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 8781532961585907662860) (lf 64324987412517) (lf 64324987412517)) (lf 6510321693) (lf 3383707)) (node (node (lf 114908697059469) (lf 918844280247222336) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819316894) (lf 792714906062684180) (lf 12819316894) (lf 12819316894)) (lf 16040960235) (lf 10939269174)) (node (node (lf 10551960965571011592206) (lf 1004407181648838694) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114897932) (lf 792723702155706404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2056315) (lf 79173293441040))) (node (node (node (lf 2483134469) (lf 138546787041308) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 7010402336126691033100) (lf 130303739125925) (lf 130303739125925)) (lf 117112082825364) (lf 3375437)) (node (node (lf 81000834017453136196747268) (lf 8265060173910305767468) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001528610987) (lf 855771899660582926) (lf 138001528610987) (lf 138001528610987)) (lf 778271) (lf 107212987154456)) (node (node (lf 114910844690577) (lf 123153758814272) (lf 114910844690577) (lf 114910844690577)) (node (lf 125907840344261) (lf 90170691846180) (lf 125907840344261) (lf 125907840344261)) (lf 130307900154029) (lf 109964249595968)) (node (node (lf 123705863954577) (lf 122607358509104) (lf 123705863954577) (lf 123705863954577)) (node (lf 8707800064226900869260) (lf 1071947978162110502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 14093884496544902398014) (lf 123151744991256))) (node (node (node (lf 1006706695) (lf 954873077803057180) (lf 1006706695) (lf 1006706695)) (node (lf 3288653839) (lf 1071944681640542220) (lf 3288653839) (lf 3288653839)) (lf 5973385289) (lf 3375457)) (node (node (lf 43432789811215) (lf 138546787123252) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389091357) (lf 792711606722494478) (lf 8389091357) (lf 8389091357)) (lf 1925349) (lf 102265520603164)) (node (node (lf 46732801155093) (lf 116009215295500) (lf 46732801155093) (lf 46732801155093)) (node (lf 13893165191) (lf 936845490254381104) (lf 13893165191) (lf 13893165191)) (lf 131407344877774) (lf 113262784921678)) (node (node (lf 10773132750418740527108) (lf 7010402333927667777544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8781650092566125265038) (lf 8707800044979138199594) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195149) (lf 102258474139672))) (node (node (node (lf 110510650499207) (lf 123153758814236) (lf 110510650499207) (lf 110510650499207)) (node (lf 401425) (lf 7674611223571009454092) (lf 401425) (lf 401425)) (lf 2056413) (lf 3457393)) (node (node (lf 26939175854093) (lf 123151745286198) (lf 26939175854093) (lf 26939175854093)) (node (lf 69823350956091) (lf 8781713106670514438158) (lf 69823350956091) (lf 69823350956091)) (lf 7852564517) (lf 107212987351070)) (node (node (lf 1261056275853262868) (lf 116009886548010) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1663051) (lf 1071971071261786192) (lf 1663051) (lf 1663051)) (lf 1657385143260479568) (lf 954842291477118992)) (node (node (lf 11879620745) (lf 8707601867903835865096) (lf 11879620745) (lf 11879620745)) (node (lf 6510223433) (lf 8781532981377116962864) (lf 6510223433) (lf 6510223433)) (lf 3490079) (lf 86865042718748)))) (node (node (node (node (lf 1597575) (lf 112155286732828) (lf 1597575) (lf 1597575)) (node (lf 3288703013) (lf 936823496263729160) (lf 3288703013) (lf 3288703013)) (node (lf 1990867) (lf 8781587035567761784900) (lf 1990867) (lf 1990867)) (lf 3473729)) (node (node (lf 1155085) (lf 94562295382060) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 936825696092291084) (lf 64324987297813) (lf 64324987297813)) (lf 8389369933) (lf 3506559)) (node (node (lf 97317584773263) (lf 109959619084352) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362592305) (lf 1062930883705405460) (lf 4362592305) (lf 4362592305)) (lf 16846282987) (lf 113262784528438)) (node (node (lf 88521357615255) (lf 950363986388828202) (lf 88521357615255) (lf 88521357615255)) (node (lf 112713566560397) (lf 882795693897973796) (lf 112713566560397) (lf 112713566560397)) (lf 16980599027) (lf 8265096187314162008080))) (node (node (node (lf 4630814725) (lf 1008908577555300380) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 8781289767206029213708) (lf 130304007577741) (lf 130304007577741)) (lf 974931) (lf 3408207)) (node (node (lf 112711552835723) (lf 123151745204276) (lf 112711552835723) (lf 112711552835723)) (node (lf 1126004372998078634) (lf 1071944681774759950) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1843297) (lf 13086752792)) (node (node (lf 7674638256168252850316) (lf 8265060189303468556360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117111747289221) (lf 936839992696242214) (lf 117111747289221) (lf 117111747289221)) (lf 139104127393965) (lf 116561319460928)) (node (node (lf 123156108132496) (lf 950373883335802942) (lf 123156108132496) (lf 123156108132496)) (node (lf 100949364644900102929465414) (lf 7010555475006696325162) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2072801) (lf 1134993975837704216))) (node (node (node (lf 11208302727) (lf 927853678659469340) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 7231862344203410636812) (lf 4228210727) (lf 4228210727)) (lf 5973286937) (lf 3490145)) (node (node (lf 113809185431687) (lf 1008922871206674484) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362444829) (lf 801718806782558222) (lf 4362444829) (lf 4362444829)) (lf 1925351) (lf 109964249595932)) (node (node (lf 10000416900) (lf 950350790235832332) (lf 10000416900) (lf 10000416900)) (node (lf 57729259970569) (lf 96767761612848) (lf 57729259970569) (lf 57729259970569)) (lf 16040902862) (lf 1135030264486920288)) (node (node (lf 88255274414894044026257412) (lf 8781289765007005958152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436465229) (lf 8781713122063677227050) (lf 5436465229) (lf 5436465229)) (lf 3457297) (lf 109955995140120))) (node (node (node (lf 13490069641) (lf 86865713987614) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 765688910251900940) (lf 11879686289) (lf 11879686289)) (lf 1826971) (lf 3178869)) (node (node (lf 44533509398543) (lf 1135019264605519926) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362592287) (lf 801728704534691860) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 927848736225869854)) (node (node (lf 2080612379) (lf 116012436684880) (lf 2080612379) (lf 2080612379)) (node (lf 13758980235) (lf 1071986464424575084) (lf 13758980235) (lf 13758980235)) (lf 1990771) (lf 711647910256951312)) (node (node (lf 1400875) (lf 6494019600652427411464) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 8781587024572645507120) (lf 114912858317001) (lf 114912858317001)) (lf 3260709) (lf 1008893184392282140))))) (node (node (node (node (node (lf 90119) (lf 900814488306286620) (lf 90119) (lf 90119)) (node (lf 1053944578930204834) (lf 7231916385199915925512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085573265) (lf 8781713125362212110384) (lf 123709085573265) (lf 123709085573265)) (lf 3359023)) (node (node (lf 5033271307) (lf 86869874753566) (lf 5033271307) (lf 5033271307)) (node (lf 102266595197074) (lf 8707655913298387664908) (lf 102266595197074) (lf 102266595197074)) (lf 1663131) (lf 3252619)) (node (node (lf 82209907429028706310520840) (lf 138546921832502) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4228341791) (lf 6493992585651732906004) (lf 4228341791) (lf 4228341791)) (lf 16040911015) (lf 1134993975838007326)) (node (node (lf 12550627475) (lf 1004396186398179364) (lf 12550627475) (lf 12550627475)) (node (lf 44535388872717) (lf 8707628904894762926116) (lf 44535388872717) (lf 44535388872717)) (lf 13724936101522781798452) (lf 1134986279256506384))) (node (node (node (lf 1597587) (lf 8456142876) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 8781713103371979554824) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632900) (lf 114356994768976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227973)) (node (node (lf 42333143965709) (lf 918828887084367916) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341811) (lf 1071933684913651724) (lf 4228341811) (lf 4228341811)) (lf 16980386013) (lf 107212047908880)) (node (node (lf 114908697043081) (lf 112158642372672) (lf 114908697043081) (lf 114908697043081)) (node (lf 1663171) (lf 801730904363253796) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 138551552344118)) (node (node (lf 105014166282383) (lf 1062965521945559082) (lf 105014166282383) (lf 105014166282383)) (node (lf 130306155323533) (lf 8781587017975575740452) (lf 130306155323533) (lf 130306155323533)) (lf 2072701) (lf 3489890328))) (node (node (node (lf 10000375941) (lf 113254932676636) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 666609718449569804) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 103367511432038938879508502) (lf 3391829)) (node (node (lf 774698310208405636) (lf 1135009369000722484) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362559533) (lf 6494019603950962294798) (lf 4362559533) (lf 4362559533)) (lf 1585320401457315920) (lf 13087260696)) (node (node (lf 10403094675) (lf 116009215262728) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172895966150788) (lf 855777398426681386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298226494919463764140) (lf 13087260736)) (node (node (lf 352291) (lf 7010393326728413020168) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 8781442906086034505770) (lf 114912858300559) (lf 114912858300559)) (lf 3350935) (lf 4295393304))) (node (node (node (lf 13356032135) (lf 1008919572671741980) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 7010510422517748121612) (lf 7449403407) (lf 7449403407)) (lf 1007691) (lf 3309929)) (node (node (lf 7600770206283894702214) (lf 102258876825654) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8389042205) (lf 882783600075374606) (lf 8389042205) (lf 8389042205)) (lf 1925315) (lf 123156241842204)) (node (node (lf 1237015) (lf 1062965519932293132) (lf 1237015) (lf 1237015)) (node (lf 110514274869385) (lf 1062953976402378814) (lf 110514274869385) (lf 110514274869385)) (lf 7449944145) (lf 954842291477086224)) (node (node (lf 11879637157) (lf 855771899257929736) (lf 11879637157) (lf 11879637157)) (node (lf 6510223439) (lf 801737498480230448) (lf 6510223439) (lf 6510223439)) (lf 3424537) (lf 138546787123224)))) (node (node (node (node (lf 1138821) (lf 1008900880973791260) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8781442887394336833544) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 97864320352306) (lf 123709085524113) (lf 123709085524113)) (lf 3359031)) (node (node (lf 11476770955) (lf 918821190502973470) (lf 11476770955) (lf 11476770955)) (node (lf 3557187621) (lf 7674701295563557027852) (lf 3557187621) (lf 3557187621)) (lf 6510321749) (lf 3391869)) (node (node (lf 79724190736521) (lf 1135009369000771642) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341879) (lf 6494019607249497178132) (lf 8523341879) (lf 8523341879)) (lf 1925227) (lf 13086752820)) (node (node (lf 1946329101) (lf 1062972118612672548) (lf 1946329101) (lf 1946329101)) (node (lf 100344827885064449117683724) (lf 792723701350400036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523800691) (lf 954842291477413904))) (node (node (node (lf 2483101701) (lf 112155286749212) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 6124958620587021942796) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960574963908) (lf 1071986461069115496) (lf 120960574963908) (lf 120960574963908)) (lf 3375433)) (node (node (lf 81000833945388945089052676) (lf 1135001672419377196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911276699) (lf 738678309348737038) (lf 105015911276699) (lf 105015911276699)) (lf 794719) (lf 1135014318145765392)) (node (node (lf 97317584773257) (lf 1008922871206674496) (lf 97317584773257) (lf 97317584773257)) (node (lf 97926681115941660810297348) (lf 90170691747876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315497005) (lf 954870335869190202)) (node (node (lf 8191210140627843104910) (lf 950367285326413872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130306960629901) (lf 765703203903062054) (lf 130306960629901) (lf 130306960629901)) (lf 16980484317) (lf 112155286536216))) (node (node (node (lf 13221666949) (lf 8456241180) (lf 13221666949) (lf 13221666949)) (node (lf 3288686607) (lf 882793497290637324) (lf 3288686607) (lf 3288686607)) (lf 1630359) (lf 3490135)) (node (node (lf 918828891648401540) (lf 113254932676660) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857181) (lf 7010555459613533536270) (lf 3959857181) (lf 3959857181)) (lf 1013431976714698912) (lf 13086654492)) (node (node (lf 1220629) (lf 950373879711924232) (lf 1220629) (lf 1220629)) (node (lf 15503794375) (lf 1062942981286101034) (lf 15503794375) (lf 15503794375)) (lf 1040495) (lf 954876383787122766)) (node (node (lf 1400995) (lf 8781280757807751200776) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 7674728333653995716650) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227913) (lf 123151745187864))) (node (node (node (lf 9740205138888510980100) (lf 1135023662652096540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 401453) (lf 6494019602851450667020) (lf 401453) (lf 401453)) (lf 1827037) (lf 3285391)) (node (node (lf 927828394254614662) (lf 112155286831158) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11658900732827557789724) (lf 936826795603918862) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 7047258149) (lf 10939777052)) (node (node (lf 10671546515) (lf 950349691261059092) (lf 10671546515) (lf 10671546515)) (node (lf 110514207752328) (lf 1071964474192019524) (lf 110514207752328) (lf 110514207752328)) (lf 7315726385) (lf 79168461307920)) (node (node (lf 11879637129) (lf 6493992579054663139336) (lf 11879637129) (lf 11879637129)) (node (lf 6510223437) (lf 7674728336952530599984) (lf 6510223437) (lf 6510223437)) (lf 3359007) (lf 138546921832472)))) (node (node (node (node (lf 1138823) (lf 102258474123292) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 7674728314962298044424) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 1071961172301643838) (lf 696403) (lf 696403)) (lf 3350935)) (node (node (lf 11476885643) (lf 7527172388865490616350) (lf 11476885643) (lf 11476885643)) (node (lf 3557072917) (lf 936825695286984716) (lf 3557072917) (lf 3557072917)) (lf 6241820749) (lf 3408255)) (node (node (lf 88520417992841) (lf 927851479636181056) (lf 88520417992841) (lf 88520417992841)) (node (lf 1564858) (lf 801722105317441556) (lf 1564858) (lf 1564858)) (lf 16846266603) (lf 13086752822)) (node (node (lf 10551960982613777399830) (lf 950356289807319082) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724082885) (lf 801730901410463780) (lf 114912724082885) (lf 114912724082885)) (lf 8523849851) (lf 7600977371862391160848))) (node (node (node (lf 4630618117) (lf 8456159260) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 7231763265011608305676) (lf 130303739125901) (lf 130303739125901)) (lf 729159) (lf 3391821)) (node (node (lf 81000834017453136398098436) (lf 102258474139700) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816351084699) (lf 936836692953399310) (lf 102816351084699) (lf 102816351084699)) (lf 1843423) (lf 13086670872)) (node (node (lf 6493974569610265067656) (lf 138546921832512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 112713432342661) (lf 765703206855852070) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590605) (lf 112163272884288)) (node (node (lf 10805821584) (lf 1062965522348212272) (lf 10805821584) (lf 10805821584)) (node (lf 8707854109071898132620) (lf 91267250585638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14093884496544365527102) (lf 8455946264))) (node (node (node (lf 2617319431) (lf 1008916274136809500) (lf 2617319431) (lf 2617319431)) (node (lf 7449485351) (lf 87970326413324) (lf 7449485351) (lf 7449485351)) (lf 5973385241) (lf 3408225)) (node (node (lf 5301739535) (lf 8456241204) (lf 5301739535) (lf 5301739535)) (node (lf 4362510381) (lf 8707655914397899292686) (lf 4362510381) (lf 4362510381)) (lf 1990885) (lf 107214866432028)) (node (node (lf 46732801187861) (lf 122606285062156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646665) (lf 96767761514544) (lf 1646665) (lf 1646665)) (lf 16040935654) (lf 1008922877850550356)) (node (node (lf 10773348927599370608674) (lf 7231763262812585050120) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8781650092016033906830) (lf 8781587021274110623786) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3244301) (lf 4295409688))) (node (node (node (lf 13490004103) (lf 138546921832476) (lf 13490004103) (lf 13490004103)) (node (lf 4362477613) (lf 765688909446594572) (lf 4362477613) (lf 4362477613)) (lf 1810587) (lf 3482023)) (node (node (lf 44531361898509) (lf 138546787123254) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362592311) (lf 738678309751390228) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 89620801388574)) (node (node (lf 10330573011789929414664) (lf 116010289201200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302231115) (lf 114359947657296) (lf 5302231115) (lf 5302231115)) (lf 1657385143260282928) (lf 1008885487810871312)) (node (node (lf 1351817) (lf 8781388844198808289288) (lf 1351817) (lf 1351817)) (node (lf 53331750363153) (lf 882802291773046832) (lf 53331750363153) (lf 53331750363153)) (lf 3522847) (lf 86865713807388)))) (node (node (node (node (lf 1204363) (lf 113254932578332) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8707800026287440527368) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 936856482417868868) (lf 1728659) (lf 1728659)) (lf 3506497)) (node (node (lf 24740957888523) (lf 1135001672419278892) (lf 24740957888523) (lf 24740957888523)) (node (lf 34638307680295) (lf 1062926485121990668) (lf 34638307680295) (lf 34638307680295)) (lf 6241755165) (lf 3539327)) (node (node (lf 114909770817679) (lf 927853678659469376) (lf 114909770817679) (lf 114909770817679)) (node (lf 175926223028272) (lf 1071938082960162836) (lf 175926223028272) (lf 175926223028272)) (lf 16040943819) (lf 116561319460918)) (node (node (lf 88521357615247) (lf 1004407181917274154) (lf 88521357615247) (lf 88521357615247)) (node (lf 130305886871693) (lf 8707745998485074772004) (lf 130305886871693) (lf 130305886871693)) (lf 16980599019) (lf 9298113855443775946768))) (node (node (node (lf 9463472261) (lf 1135009369000722460) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 720657313635139596) (lf 130303739076749) (lf 130303739076749)) (lf 778263) (lf 3457359)) (node (node (lf 95117487743109) (lf 138546787041332) (lf 95117487743109) (lf 95117487743109)) (node (lf 1126004372998078618) (lf 6493992582353198022670) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 12986944728738600517712) (lf 109964249595928)) (node (node (lf 7674638256168252850312) (lf 918844283602698312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8412670172896167502018) (lf 1062940782262845478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413930598604) (lf 123156241842240)) (node (node (lf 123156108132496) (lf 5239505895649074839560) (lf 123156108132496) (lf 123156108132496)) (node (lf 100949364644900102929465358) (lf 7231916403891613597738) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2064608) (lf 94561490010136))) (node (node (node (lf 13355786375) (lf 954875276826345500) (lf 13355786375) (lf 13355786375)) (node (lf 2886000655) (lf 7674584201973245181964) (lf 2886000655) (lf 2886000655)) (lf 761931) (lf 3514795)) (node (node (lf 113810124972175) (lf 1135023662652096564) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389140525) (lf 7674701296663068655630) (lf 8389140525) (lf 8389140525)) (lf 1990887) (lf 112163272884252)) (node (node (lf 116558232961156) (lf 950352989259120652) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729796874249) (lf 855781796473192498) (lf 57729796874249) (lf 57729796874249)) (lf 131407344877774) (lf 123158389571680)) (node (node (lf 11611185285) (lf 639585921662042120) (lf 11611185285) (lf 11611185285)) (node (lf 44535523155985) (lf 1071950177588068394) (lf 44535523155985) (lf 44535523155985)) (lf 3522833) (lf 112155286831128))) (node (node (node (lf 900799099506311300) (lf 954849988058710046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879678096) (lf 7010555458514021908492) (lf 11879678096) (lf 11879678096)) (lf 1728715) (lf 3195253)) (node (node (lf 26939175837705) (lf 1135020364117164086) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523358271) (lf 882793497827508244) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 954870333990141982)) (node (node (lf 3959676955) (lf 122609506451536) (lf 3959676955) (lf 3959676955)) (node (lf 15772278987) (lf 7674593222366639472676) (lf 15772278987) (lf 15772278987)) (lf 7852679219) (lf 774698305040252944)) (node (node (lf 90068884532266470469812234) (lf 7231889363602151653384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573325) (lf 936845487301591088) (lf 123709085573325) (lf 123709085573325)) (lf 3309861) (lf 86869874556956))))) (node (node (node (node (node (lf 155659) (lf 918828887084204060) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 7674638242969750470664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085556937) (lf 1062946276868194352) (lf 123709085556937) (lf 123709085556937)) (lf 3457327)) (node (node (lf 2885804043) (lf 837756396404949022) (lf 2885804043) (lf 2885804043)) (node (lf 133053390676130) (lf 8781442889593360089100) (lf 133053390676130) (lf 133053390676130)) (lf 2056347) (lf 3449251)) (node (node (lf 10035389090457605750796) (lf 900822184887844922) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8523341883) (lf 6567779561946705330196) (lf 8523341883) (lf 8523341883)) (lf 130857387475110) (lf 1135014319085289502)) (node (node (lf 12550627467) (lf 950356289404665892) (lf 12550627467) (lf 12550627467)) (node (lf 59928820162573) (lf 8781415881189735350308) (lf 59928820162573) (lf 59928820162573)) (lf 13724904574675183108148) (lf 900799095143661584))) (node (node (node (lf 7158066364012550996100) (lf 102258474139676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1062924286635638792) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 8781713142954398154832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3260741)) (node (node (lf 42334217707533) (lf 927836086473326636) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341803) (lf 720657313769357326) (lf 4228341803) (lf 4228341803)) (lf 14832804045) (lf 1008913528579162128)) (node (node (lf 97317584773261) (lf 1008919572671742016) (lf 97317584773261) (lf 97317584773261)) (node (lf 1613893) (lf 855774099891798052) (lf 1613893) (lf 1613893)) (lf 8389501035) (lf 13087260726)) (node (node (lf 105014032031887) (lf 1071972721200316458) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306960629957) (lf 1062939679261524004) (lf 130306960629957) (lf 130306960629957)) (lf 8389566573) (lf 3624108056))) (node (node (node (lf 11074117765) (lf 116553870213148) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 738678309214519308) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728711) (lf 3473749)) (node (node (lf 918813498284261508) (lf 102263037575220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362559517) (lf 7674611224670521081870) (lf 4362559517) (lf 4362559517)) (lf 15101305041) (lf 89620801110044)) (node (node (lf 12013707411) (lf 950352988990685192) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 882798996190953514) (lf 1630279) (lf 1630279)) (lf 1135037413527748780) (lf 1008918479804039244)) (node (node (lf 417827) (lf 7674476113383164837896) (lf 417827) (lf 417827)) (node (lf 131405666967695) (lf 792727000690589738) (lf 131405666967695) (lf 131405666967695)) (lf 3514795) (lf 112155286732824))) (node (node (node (lf 1122313) (lf 1135020364117164060) (lf 1122313) (lf 1122313)) (node (lf 11142328850567661961254) (lf 7674593209172499939340) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 614427) (lf 3342697)) (node (node (lf 927820697673220230) (lf 1008908577555300406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8388976669) (lf 936826794798612494) (lf 8388976669) (lf 8388976669)) (lf 1925283) (lf 123158389325852)) (node (node (lf 2080579607) (lf 1071979316256817164) (lf 2080579607) (lf 2080579607)) (node (lf 114912455598217) (lf 1071961175657136190) (lf 114912455598217) (lf 114912455598217)) (lf 7449944113) (lf 1134986279256260624)) (node (node (lf 1368229) (lf 936836692550746120) (lf 1368229) (lf 1368229)) (node (lf 5436465169) (lf 8707718983484380266544) (lf 5436465169) (lf 5436465169)) (lf 3473689) (lf 8456241176)))) (node (node (node (node (lf 1204357) (lf 1135001672419213340) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 7674647250169005228040) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322190992) (lf 936853183077679166) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522871)) (node (node (lf 13624254603) (lf 1008893184392560670) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 7674728317161321299980) (lf 3557187605) (lf 3557187605)) (lf 6510321741) (lf 3416479)) (node (node (lf 88520417992845) (lf 102263037624378) (lf 88520417992845) (lf 88520417992845)) (node (lf 69823216672799) (lf 7674638249566820237332) (lf 69823216672799) (lf 69823216672799)) (lf 7315742763) (lf 138551552344116)) (node (node (lf 10478164980977407000588) (lf 1071979317867429924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947084) (lf 8707655926492527198244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523800679) (lf 1008885487811166224))) (node (node (node (lf 4630585349) (lf 116553870131228) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 6272532573176966791180) (lf 130304007577771) (lf 130304007577771)) (node (lf 990909030104334484) (lf 129750157590632) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408201)) (node (node (lf 81000834017446539126980612) (lf 94566456229932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 138001528610995) (lf 765699907113009166) (lf 138001528610995) (lf 138001528610995)) (lf 778319) (lf 10938974232)) (node (node (lf 114909770817673) (lf 116556688949312) (lf 114909770817673) (lf 114909770817673)) (node (lf 97926681115943859833552900) (lf 1062939682751217700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110016824868412175078228012) (lf 1008913531397734458)) (node (node (lf 8191210140627843072142) (lf 950373882396278832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707854109071898132676) (lf 792724801667334182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139105000063196) (lf 113254932381720))) (node (node (node (lf 13221798021) (lf 918844280247222300) (lf 13221798021) (lf 13221798021)) (node (lf 7449485355) (lf 936836692819181580) (lf 7449485355) (lf 7449485355)) (lf 122059885166742) (lf 3391835)) (node (node (lf 1171471) (lf 116553870213172) (lf 1171471) (lf 1171471)) (node (lf 8389091381) (lf 7231916388498450808846) (lf 8389091381) (lf 8389091381)) (lf 106994141370981130044981282) (lf 10939187228)) (node (node (lf 29139004497941) (lf 1004417075240370184) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490512007) (lf 1071950180540858410) (lf 13490512007) (lf 13490512007)) (lf 909391) (lf 1008919579315667022)) (node (node (lf 1466531) (lf 720654014831771656) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 882798992432857130) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3293449) (lf 138546787024920))) (node (node (node (lf 9740205143286557491204) (lf 116556688949276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477585) (lf 7010528436916257636364) (lf 4362477585) (lf 4362477585)) (lf 1810643) (lf 3375473)) (node (node (lf 1187857) (lf 113254932676662) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1062927584633618446) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 13087260700)) (node (node (lf 10671546503) (lf 950352989795991572) (lf 10671546503) (lf 10671546503)) (node (lf 114362699792520) (lf 114359947558992) (lf 114362699792520) (lf 114362699792520)) (lf 7315529777) (lf 79169132396560)) (node (node (lf 1368201) (lf 6567779555349635563528) (lf 1368201) (lf 1368201)) (node (lf 53331750395921) (lf 882802290967740464) (lf 53331750395921) (lf 53331750395921)) (lf 3408159) (lf 774706000279355420)))) (node (node (node (node (lf 1204359) (lf 4295393308) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 8707745983091911983112) (lf 3020251149) (lf 3020251149)) (node (lf 1745107) (lf 8781713133058793504830) (lf 1745107) (lf 1745107)) (lf 3375425)) (node (node (lf 13624500363) (lf 1134993975972691998) (lf 13624500363) (lf 13624500363)) (node (lf 7852171301) (lf 8707800028486463782924) (lf 7852171301) (lf 7852171301)) (lf 8389369941) (lf 3441023)) (node (node (lf 97316511015049) (lf 1008916274136809536) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819316894) (lf 8781587009179482718228) (lf 12819316894) (lf 12819316894)) (lf 15906726091) (lf 109964249595958)) (node (node (lf 10551960982613777399822) (lf 1004399485335765034) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323595) (lf 7674701308757696561188) (lf 130306155323595) (lf 130306155323595)) (lf 8523833451) (lf 8265060158517142978576))) (node (node (node (lf 2483200005) (lf 102258876825628) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 7674485122781442850828) (lf 97318390243469) (lf 97318390243469)) (lf 974937) (lf 3457357)) (node (node (lf 95117487743115) (lf 4295409716) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001260109995) (lf 87970460532750) (lf 138001260109995) (lf 138001260109995)) (lf 1827023) (lf 107214866432024)) (node (node (lf 7674566190327676371080) (lf 7600977402648716738632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 117111478853765) (lf 792724804620124198) (lf 117111478853765) (lf 117111478853765)) (lf 139104127590573) (lf 113262784528448)) (node (node (lf 123156108132496) (lf 1062972119417978928) (lf 123156108132496) (lf 123156108132496)) (node (lf 8707854107422429315212) (lf 8781713119864653971494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14093884494345342271550) (lf 86864908501016))) (node (node (node (lf 9597689991) (lf 1135017065582231580) (lf 9597689991) (lf 9597689991)) (node (lf 4228259855) (lf 6272631652368769122316) (lf 4228259855) (lf 4228259855)) (lf 6510288969) (lf 3440993)) (node (node (lf 5301854223) (lf 954875276826345524) (lf 5301854223) (lf 5301854223)) (node (lf 4362510365) (lf 8781442890692871716878) (lf 4362510365) (lf 4362510365)) (lf 1876163) (lf 10939269148)) (node (node (lf 83418980840616371454885892) (lf 950349690724188172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57729796874309) (lf 1062946279820984368) (lf 57729796874309) (lf 57729796874309)) (lf 131407344877774) (lf 1135023667417153620)) (node (node (lf 10773348923200854310916) (lf 7674485120582419595272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 1062942977796407338) (lf 1712209) (lf 1712209)) (lf 3293453) (lf 138546787041304))) (node (node (node (lf 9731907717) (lf 774706001621647390) (lf 9731907717) (lf 9731907717)) (node (lf 3288702993) (lf 8707628891700623392780) (lf 3288702993) (lf 3288702993)) (lf 1827019) (lf 3506545)) (node (node (lf 26939175854089) (lf 8456241206) (lf 26939175854089) (lf 26939175854089)) (node (lf 35738356211743) (lf 747685509006147604) (lf 35738356211743) (lf 35738356211743)) (lf 15906676933) (lf 107212987432990)) (node (node (lf 1261056275853262856) (lf 122607358967856) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13893214411) (lf 129753110380648) (lf 13893214411) (lf 13893214411)) (lf 1657385142991847472) (lf 1134986279256293392)) (node (node (lf 1450121) (lf 738665113464373256) (lf 1450121) (lf 1450121)) (node (lf 5436416017) (lf 936845486496284720) (lf 5436416017) (lf 5436416017)) (lf 3178789) (lf 900806791724777500)))) (node (node (node (node (lf 1335435) (lf 116553870114844) (lf 1335435) (lf 1335435)) (node (lf 3288702989) (lf 8781587002582412951560) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 8781713136357328388164) (lf 1744981) (lf 1744981)) (lf 3522881)) (node (node (lf 42333143932939) (lf 94562295398444) (lf 42333143932939) (lf 42333143932939)) (node (lf 11437512784544503578646) (lf 1071933684510949388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8389369885) (lf 107212047581200)) (node (node (lf 114910844559503) (lf 954875276826345536) (lf 114910844559503) (lf 114910844559503)) (node (lf 565315) (lf 747687708834709540) (lf 565315) (lf 565315)) (lf 16040943787) (lf 123158389325878)) (node (node (lf 105014166282395) (lf 950367284923760682) (lf 105014166282395) (lf 105014166282395)) (node (lf 121510062301381) (lf 8781532974780047196196) (lf 121510062301381) (lf 121510062301381)) (lf 16980598971) (lf 954842294296150032))) (node (node (node (lf 10000343173) (lf 102263037575196) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 6272559594774731063308) (lf 792728653582860428) (lf 792728653582860428)) (lf 974919) (lf 3490127)) (node (node (lf 112709673787525) (lf 8456159284) (lf 112709673787525) (lf 112709673787525)) (node (lf 1126004372998013082) (lf 7674584203072756809742) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 12986944728738600517712) (lf 113262784528408)) (node (node (lf 7674638256168252833928) (lf 8265069198701746569292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7822338331541218279556) (lf 1071947981517602854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1135037413930598572) (lf 123158389325888)) (node (node (lf 15033704592) (lf 720652915320127496) (lf 15033704592) (lf 15033704592)) (node (lf 100949364644900102929432590) (lf 7674638261661448142890) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3162371) (lf 94562295316504))) (node (node (node (lf 10134610055) (lf 1008918473160097820) (lf 10134610055) (lf 10134610055)) (node (lf 7449436199) (lf 738667311682322444) (lf 7449436199) (lf 7449436199)) (lf 1007709) (lf 3539297)) (node (node (lf 113810124955787) (lf 116556688949300) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389140509) (lf 8781505941087655018510) (lf 8389140509) (lf 8389140509)) (lf 1892547) (lf 113262784528412)) (node (node (lf 14228299922) (lf 1004396184787566604) (lf 14228299922) (lf 14228299922)) (node (lf 99135754527527676485877828) (lf 936846589766008882) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976937) (lf 138551552360572)) (node (node (lf 15369347237) (lf 7231790284410349322248) (lf 15369347237) (lf 15369347237)) (node (lf 53331750412361) (lf 7010564485504485965872) (lf 53331750412361) (lf 53331750412361)) (lf 3277077) (lf 113254932676632))) (node (node (node (lf 1138699) (lf 837756396002263070) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 7231916387398939181068) (lf 32439284441139) (lf 32439284441139)) (lf 2056403) (lf 3228021)) (node (node (lf 44531361882121) (lf 1135023662652096566) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823350956063) (lf 936836693356052500) (lf 69823350956063) (lf 69823350956063)) (lf 7047274535) (lf 1008913529518686238)) (node (node (lf 10671579283) (lf 14161281128) (lf 10671579283) (lf 10671579283)) (node (lf 13893197963) (lf 6494019616045590200356) (lf 13893197963) (lf 13893197963)) (lf 16846315699) (lf 79169132593168)) (node (node (lf 102815948431499) (lf 7674611221371986198536) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858316945) (lf 1062946276331290672) (lf 114912858316945) (lf 114912858316945)) (lf 3326245) (lf 94561490010140))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927836086473162780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 792708308187611144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724066449) (lf 1071953476122951728) (lf 114912724066449) (lf 114912724066449)) (lf 3522863)) (node (node (lf 9597722763) (lf 837756400565698590) (lf 9597722763) (lf 9597722763)) (node (lf 133052920774802) (lf 792710508016173068) (lf 133052920774802) (lf 133052920774802)) (lf 9224371956932425629850) (lf 3187075)) (node (node (lf 10035389090457605750792) (lf 927843783054721082) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 69823216705567) (lf 738671709728833556) (lf 69823216705567) (lf 69823216705567)) (lf 7047258185) (lf 107212987940894)) (node (node (lf 837756402512576650) (lf 1004399484933111844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100344827939109294114947140) (lf 7231916400593078714404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 112434676543674628493180980) (lf 918813493921579024))) (node (node (node (lf 1089541) (lf 4295409692) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 1071931485890396168) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632852) (lf 1062963869054238800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293509)) (node (node (lf 42334217805837) (lf 954857684640202796) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840811) (lf 7674512145478718750734) (lf 3959840811) (lf 3959840811)) (lf 16980353237) (lf 1134986279256350736)) (node (node (lf 114909770817677) (lf 1135020364117164096) (lf 114909770817677) (lf 114909770817677)) (node (lf 46734412161093) (lf 882795697656070180) (lf 46734412161093) (lf 46734412161093)) (lf 8389501005) (lf 918841538850160698)) (node (node (lf 8191075032088930599054) (lf 116009886187562) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 121509793800333) (lf 90167738957860) (lf 121509793800333) (lf 121509793800333)) (lf 14020088513050675347548) (lf 4295196696))) (node (node (node (lf 13221601413) (lf 123151745286172) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 765699906978791436) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728663) (lf 3539285)) (node (node (lf 918828891648401546) (lf 109955995140148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389140539) (lf 765690008958222350) (lf 8389140539) (lf 8389140539)) (lf 15101304993) (lf 107212987154460)) (node (node (lf 12013723795) (lf 950356287525617672) (lf 12013723795) (lf 12013723795)) (node (lf 5302198343) (lf 936842191719497770) (lf 5302198343) (lf 5302198343)) (lf 1957999) (lf 1135019269370642508)) (node (node (lf 1351843) (lf 630578721601978376) (lf 1351843) (lf 1351843)) (node (lf 131405532717199) (lf 7674701312056231444522) (lf 131405532717199) (lf 131405532717199)) (lf 3547567) (lf 113254932578328))) (node (node (node (lf 40133315338247) (lf 113258154016796) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567661961230) (lf 747674510937079820) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 1007643) (lf 3178861)) (node (node (lf 927828394321764490) (lf 102263037575222) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11658630516849915559964) (lf 8707800029585975410702) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 8929278100447367282850) (lf 138549404860444)) (node (node (lf 3691192343) (lf 950352989393338382) (lf 3691192343) (lf 3691192343)) (node (lf 114362699792580) (lf 936856485370658884) (lf 114362699792580) (lf 114362699792580)) (lf 7449747505) (lf 774698303697944592)) (node (node (lf 11208532105) (lf 1062937482117349384) (lf 11208532105) (lf 11208532105)) (node (lf 5436448841) (lf 8781505959779352690736) (lf 5436448841) (lf 5436448841)) (lf 3522841) (lf 1135023662652096536)))) (node (node (node (node (lf 1335429) (lf 94566456066076) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 801715508247674888) (lf 3020251173) (lf 3020251173)) (node (lf 1008921229322158224) (lf 8707800055974254477374) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244349)) (node (node (lf 10403045515) (lf 1134993975837982750) (lf 10403045515) (lf 10403045515)) (node (lf 7852171315) (lf 8707745985290935238668) (lf 7852171315) (lf 7852171315)) (lf 8389402717) (lf 3359103)) (node (node (lf 97316511015053) (lf 1008908579568877626) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341855) (lf 8707655917696434176020) (lf 8523341855) (lf 8523341855)) (lf 8255299691) (lf 107214866432054)) (node (node (lf 1302559) (lf 950352991003951142) (lf 1302559) (lf 1302559)) (node (lf 100344827939107644646129676) (lf 8781442902787499622436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523800631) (lf 1134986279256588304))) (node (node (node (lf 1409392645) (lf 123151745204252) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 6493893502061884063756) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963860) (lf 130849669234792) (lf 120960574963860) (lf 120960574963860)) (lf 3424585)) (node (node (lf 81000834017453136398098442) (lf 7822338316140471222316) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015911211163) (lf 792721504877281294) (lf 105015911211163) (lf 105015911211163)) (lf 1040479) (lf 13086457880)) (node (node (lf 114910844559497) (lf 1135030259721961536) (lf 114910844559497) (lf 114910844559497)) (node (lf 117111747322053) (lf 1071946882005975076) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639725) (lf 107214866989114)) (node (node (lf 8191210140077751713934) (lf 116010288742448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8117504253868195217548) (lf 1062940778773151782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14093884496544902529118) (lf 116553869918232))) (node (node (node (lf 7231862348606289805445) (lf 927851479636181020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259879) (lf 1062937482385784844) (lf 4228259879) (lf 4228259879)) (lf 6510288981) (lf 3318163)) (node (node (lf 2080514063) (lf 123151745286196) (lf 2080514063) (lf 2080514063)) (node (lf 3959791645) (lf 7674638246268285353998) (lf 3959791645) (lf 3959791645)) (lf 1892581) (lf 13086670876)) (node (node (lf 46731190542357) (lf 950340894631034892) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503843527) (lf 882802294725836848) (lf 15503843527) (lf 15503843527)) (lf 8523735119) (lf 1135020368882270286)) (node (node (lf 1351717) (lf 6493893499862860808200) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297806) (lf 936842187961401386) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3326217) (lf 8456142872))) (node (node (node (lf 9731907719) (lf 1135030259721961500) (lf 9731907719) (lf 9731907719)) (node (lf 532529) (lf 7231889365801174908940) (lf 532529) (lf 532529)) (lf 1810635) (lf 3408241)) (node (node (lf 9346855575561) (lf 116553870213174) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592315) (lf 1071934784022577166) (lf 4362592315) (lf 4362592315)) (lf 7852564549) (lf 89620801306654)) (node (node (lf 10330573011789929414664) (lf 116009483894820) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114362699776136) (lf 1062963872007028816) (lf 114362699776136) (lf 114362699776136)) (lf 7047094321) (lf 918813493921284112)) (node (node (lf 1450149) (lf 7674584199774221926408) (lf 1450149) (lf 1450149)) (node (lf 5436448785) (lf 8707746005082144538672) (lf 5436448785) (lf 5436448785)) (lf 3473695) (lf 86864908501020)))) (node (node (node (node (lf 1335431) (lf 109955995041820) (lf 1335431) (lf 1335431)) (node (lf 7315234859) (lf 882780301540491272) (lf 7315234859) (lf 7315234859)) (node (lf 1728707) (lf 8707800059272789360708) (lf 1728707) (lf 1728707)) (lf 3440961)) (node (node (lf 7453250302387237781643) (lf 837764092583641132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 8781587004781436207116) (lf 7852171285) (lf 7852171285)) (lf 6241820701) (lf 3473791)) (node (node (lf 114908697059465) (lf 1135017065582231616) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564830) (lf 81371645935636) (lf 1564830) (lf 1564830)) (lf 15906726059) (lf 112163272884278)) (node (node (lf 10551960982613777367054) (lf 950357389318963242) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130305886871749) (lf 8781505953182282924068) (lf 130305886871749) (lf 130305886871749)) (lf 8523833403) (lf 8265069165716397735952))) (node (node (node (lf 4630683653) (lf 927843783054671900) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 639588119879991308) (lf 130304007577765) (lf 130304007577765)) (lf 729111) (lf 3359055)) (node (node (lf 112709673787531) (lf 116553870131252) (lf 112709673787531) (lf 112709673787531)) (node (lf 855786745484361882) (lf 1062937482520002574) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826975) (lf 10939269144)) (node (node (lf 7674638247921714299016) (lf 7822338331533634011208) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 125908377247941) (lf 855775199403425830) (lf 125908377247941) (lf 125908377247941)) (lf 130307497500845) (lf 116559171977280)) (node (node (lf 15033704606) (lf 1071972721602969648) (lf 15033704606) (lf 15033704606)) (node (lf 8707854109071898083468) (lf 1071947978564812838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 115457101795695841518534718) (lf 86865713807384))) (node (node (node (lf 10134560903) (lf 109959619084316) (lf 10134560903) (lf 10134560903)) (node (lf 7449600049) (lf 6493992581253686394892) (lf 7449600049) (lf 7449600049)) (lf 6510288921) (lf 3473761)) (node (node (lf 113809185431691) (lf 1135020364117164084) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389140533) (lf 7674647253467540111374) (lf 8389140533) (lf 8389140533)) (lf 1876131) (lf 13086752796)) (node (node (lf 83418980840616371656237060) (lf 1004392886252634124) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 44535120437257) (lf 1071953479075741744) (lf 44535120437257) (lf 44535120437257)) (lf 16040935630) (lf 116561319805012)) (node (node (lf 10773348927598900822020) (lf 639585920856735752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53331750412365) (lf 1071950177185366058) (lf 53331750412365) (lf 53331750412365)) (lf 3375377) (lf 102258876825624))) (node (node (node (lf 13490004101) (lf 86865042898974) (lf 13490004101) (lf 13490004101)) (node (lf 4362477585) (lf 8781415867995595816972) (lf 4362477585) (lf 4362477585)) (lf 2056415) (lf 3539313)) (node (node (lf 44531361898505) (lf 1135017065582231606) (lf 44531361898505) (lf 44531361898505)) (node (lf 69823350956087) (lf 792721505279934484) (lf 69823350956087) (lf 69823350956087)) (lf 15906676901) (lf 918841536971112478)) (node (node (lf 1269787) (lf 116011631378500) (lf 1269787) (lf 1269787)) (node (lf 15772262603) (lf 130852622024808) (lf 15772262603) (lf 15772262603)) (lf 1657384043480219696) (lf 79173293146128)) (node (node (lf 96768164659336) (lf 7674593206973476683784) (lf 96768164659336) (lf 96768164659336)) (node (lf 6510223377) (lf 8707800048277673082928) (lf 6510223377) (lf 6510223377)) (lf 3227941) (lf 918821190502694940)))) (node (node (node (node (lf 1597579) (lf 123151745187868) (lf 1597579) (lf 1597579)) (node (lf 7315267629) (lf 936823497069035528) (lf 7315267629) (lf 7315267629)) (node (lf 64327403610181) (lf 1062963868517335120) (lf 64327403610181) (lf 64327403610181)) (lf 3547567)) (node (node (lf 42334217674763) (lf 8264979109117012951084) (lf 42334217674763) (lf 42334217674763)) (node (lf 11437512784544503480342) (lf 8781713105571002810380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101305045) (lf 107212047613968)) (node (node (lf 88520417976457) (lf 1008918473160097856) (lf 88520417976457) (lf 88520417976457)) (node (lf 1614019) (lf 765702107344224292) (lf 1614019) (lf 1614019)) (lf 16846250155) (lf 138546787041315)) (node (node (lf 88521357582479) (lf 950373881993625642) (lf 88521357582479) (lf 88521357582479)) (node (lf 130306155323589) (lf 936838889426518052) (lf 130306155323589) (lf 130306155323589)) (lf 16846315707) (lf 86863432089624))) (node (node (node (lf 11074084997) (lf 109955995140124) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 6493920523659648335884) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 581655) (lf 3539279)) (node (node (lf 112711552868493) (lf 102258876825652) (lf 112711552868493) (lf 112711552868493)) (node (lf 1126002723126591642) (lf 8781388847497343172622) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1585320401457348696) (lf 123158389325848)) (node (node (lf 1204243) (lf 1135020364251758670) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 792727003643379754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1067481769849749676) (lf 138549404860480)) (node (node (lf 303139) (lf 6272523563778688778248) (lf 303139) (lf 303139)) (node (lf 100949364644899552838074382) (lf 792726999885283370) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3260675) (lf 3624304664))) (node (node (node (lf 11208351879) (lf 112158642372636) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 8707601870102859120652) (lf 7449436175) (lf 7449436175)) (lf 761883) (lf 3162467)) (node (node (lf 113810124955783) (lf 123153758814260) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557138461) (lf 7674728318260832927758) (lf 3557138461) (lf 3557138461)) (lf 1892515) (lf 116559171977244)) (node (node (lf 116558232961156) (lf 950356287794053132) (lf 116558232961156) (lf 116558232961156)) (node (lf 99135164195684672269221896) (lf 97867273240626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449976913) (lf 79166716444688)) (node (node (lf 1026915284114751620) (lf 7674512142180183867400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465225) (lf 7674647272159237783600) (lf 5436465225) (lf 5436465225)) (lf 3375385) (lf 116553870213144))) (node (node (node (lf 1006739467) (lf 86865714003998) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 7674638245168773726220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1728667) (lf 3277173)) (node (node (lf 44533509398541) (lf 116556688949302) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228341815) (lf 1071944682177413140) (lf 4228341815) (lf 4228341815)) (lf 6912794663) (lf 1134993975837745182)) (node (node (lf 10671579275) (lf 129756533358700) (lf 10671579275) (lf 10671579275)) (node (lf 8634004080183119200394) (lf 7674611236765148987428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 137455262646450) (lf 79169132609552)) (node (node (lf 129205167038635) (lf 765686710423339016) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573321) (lf 1071953475720249392) (lf 123709085573321) (lf 123709085573321)) (lf 3162411) (lf 94561624227868))))))
set_option maxRecDepth 524288 in
private def p19674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c2f845e98d1a17a233ec6910c291516259854483ab00e40ea466986fa311a313c08b18e1184628e85528c1f043c06145ff8a2e022c11982068197024c24340c7818e002c06545f7994617da296c51704050ede28882448687140c2a942ad81c20aae02e844c84b319ac30841d1837e0742127c1a3062104fe24f842e816302441024027990e27bc0588a1b0446321c4f78027138a00c40588a1b027e287c2788681054207340df8ca70b4a07642fb85f90d0619ac307867f05d6062c4fb89df083a30cc2bc8586804f02c450d8c8713de287c27886810542093c0df8027045627f465385a50a1a0aac0ec85f50bee1a1c34185ff0cd207ec296825900fa02141c08a1113aa043c062800919420382155c0b11436093c013822b13fa143450f85a5194e321c4f784f10d020a840e681bf000200d40fd89df0c0230cc34185790cf9009e0588a1b143e073464389ef0556009c01c80351426277c18f8c3309a615f465385a5113616b425484a706850aae6538c8713de287c278824f037e07642fd864f0c4e0aac4fe808b13ca049462e80c7008e010c1db42ab8bea1a1c2ff80b11436321c4f786810542093c0df850d03f602144ea810f04f502c6340824f055a02c415982ab12950ab6340824f056a0ab44a5c9fd04b228421dbc3811426285c50c40b1849e073464389ef129625341db8381192e31b450989c509e600e46588cbf016232fc64389ef007213cc18e813f037e329c4fb81d9083a17ec1968cc18c9e189a65fcc87044227ba058cc8713de06fc05885d30d0617dc65381d8996301f404089fd045a31ca4fbc18b02ba277a1dbc681049e0edc11682bd13fa07a413c89f704b627544f281a30365329e64389ef052a287a1dbc1cd129625341db8517040a025424385ab0a810ede4fe824f03d20edc4fb4c7789d630c209fc01b18ee04fa642cc6d019131de10581cd190e27bc1078223190931b61cd83ab090d04fe643814513be1a041408149027e008c006801b049e07346368c77143632c450f8c8713de00d40df84f103b217e433585dd02aa10742108ca71426144c27a834109ce32f61a5836c9963062c4f289c5024a08e40614c77828a321c63689df001a006c34082a1049e27bc0df84ed18ee17dc34186690c1e287c2d282eb031627944e2812518ba03144fe83811965329e4a5894d083a108450984f5194d096612c81e913ed1a061278c8713de07341428a1f050605144ef829919621a0265dc1451973010c0ac4cb789fa1422658cc8713de07341278221041e088c4e289fd1436022c28b8cb0996b0e9c2434cb38a1a14b2658c22b040d32be1a680248d0315e427084d3190e27bc0df84f1006a07642fc866b0cfe17dc34185d30b0616142d185a50842286c509853b0a7a0e041d4822d138a27f40c58257810202c2127ca05049e1a040e68caf03c2140c50e824d13fa0aa412b8a10995f017c4ea824b13fa0aa412a8a108d03093c3408a0498ff073426c84e103c200541444c65839a3192340c1cd0d023196009801b03c2136c1444681839a31940f0801500be0a244ea84e104961a02632c4d90a06082450e824d13f9093e50281cd13ee09446328253049e275450e8a11012231fa656c1bf09e20a540e94cab80fe03c40544ca7992e0d0a340c20913f9170e2e18680993f144429e4c87994e327c4fe81ef140a093450e8503143215ac6438552995306140c18024994f327c0f78c648ba31a242e845bd8b7a001a652c4f70a79328e341860e9943068c4f24c9f83ca27dc50c81ef140a071c128825313aa2874048851d040a08c42b58a1a993b147c2434c9b863e0ea41a14c99863a13bc210832c992f0e941cb84868c131a1c30445e782ea171e2e385e6992b12041d94c93863e0d0a33ec67d0b053246335867e991f0f242264c8d8a76322e2898515090d32262888552990f144450d4c85943627f4639c51704090ede1db8c7299070c7c02684f9067d320618f804d09f20d0263fc2a90ab10ede1db89e498fb1a1c2ff43b7823209ea1d8c3b708de0ec263dc3790765175632785d48c47174c341862298f31a0c2fb4c7789da00d40ec4c758a4202541034c7384b62752638c51d0409199e2ff86870ccd151624f84ca8a831504268854498df175c074c6910bd5039e073801301d131b64f7829313bd2c1e14a8297160d285e18e8039065a0ca450b83550842277a50bca1f06aa285a635c095090d31a604885170411319e288855a98cb27dc502824913f9318e259840b0995318620a844c98bf12cc1fd83750799312625a8c4898bb022c11580c298b714742aa4c598a3e081262acc550aa1168615f859f8b42167c2734c57913e06bc0bfc17f0049315628d8519090d314e3468642812f05fc04b4c518922063425e8c4f8bd21a34329463d86e60e222e2c5c50c7910ee220843b0b61313625a834906ea0fe41e64c4b89660ffc624c34907a1311e1a484b307fe0f32622c59d0b59156628e82088aaf156426c8556988717ac34885de988316c415cc5f10cb61a6215bc2b9090a0ada44fc16b02fa06ba41cc89f10720b0c405489f858a0b6444f4c3b896205e461d4c3f8a5e14d42734c3d830206a261dc2f5186d30e6255844f091612fa61bc169032530d624684ab07da115c25d408d811202342434c33828a0a1a618c1bf03a9) (ReplayFast.packedGroup 6 0xed26a2c04100f5171e2e38ce29a87015403d4d418b36121a69fc5930b5d0e2624d85e90c52063423283889a7b010c0614d3b88c616ba69cc4670b6127be0748c3d13de187a15ac2b5090d34ce0c081ae9a63006c0ac45c78b8e1a6a696c03b075d22ae0488c36914b10bc0a58cc702de0c9421f835e913b153c2da487586920f32348c377090d17b62f688a30d220f9c1ec8d308bdb34cc2f68cc28d0f17c40cb45ed8f7a17b445084591a6606c443a88010f7a34b444e45ed914a34cc34883df114206c443a880102f21ef40b280d5032217b46298d3300f21a441ea87bd0d0e34b41b785b9114e0c944558453092a109269bc30f19b534d632880e9032134ce454869107e20f8c698c8a1114b2294697c0791a2534b60a788a7094a1a0a695cce5077119161938425070e18ce319864486bb124c193835d084917162e286749a5305ac0124d27835a069c0c083129a4b149c2b94d2388ae09fa57dc32715f51a46316869099a30dd41e5462d8b7222ac31688008d2322a43488800913322643de84570916054466884bc9a43314c2124d1f9a0217c434c8d1d8a9616d2682c55d0771336604580c899af013427c81de98af0dcc1dc48ad8922336244ec17918ae22742ef80e911591a4634887bd08ae124466c8cd18caa178c62bcd050f793146025833e8d231ef40a688988d1b0dd41e646898a960c2c2da4687865e0dba341c14b199519ee0b38ce28ce715241dc466b8b26337a332c34906cd197e01e80410859196e02d844c866f0cdc663464f8a9a15ca326c5110a7d12ae2558cd68c9712ac66845eb895617aa296c4b718ad130e2558c5083ab13cc0ea44b1839614b20cac4b1032909fe25584c2838b071413f41fb838607ea194c31d06510cae18e832a865b0c7419641d3837e074a0ecc1bf03b1109e20984268847104c21144c1895613022d8c4af0b6106462588190832f12c40cb45b3895e16ca2d7c4af0b5d16de25785b6877f12b41df43bd895a0ef21dcc4ad07710eee25683ba83af06fc0eb44438cb6110a2e5c6830b9518d6344867a8c431a2431046338ce618d22ecc6730bb111a634684688c531a3431946038d22180a309c6130cc9177630986288b9b193c2e645c18cd61772266c687099916f634385bc899b197c26644698c9a11a2221c64b0885001e2e080068b7f16fc0034ceb8b2e05ec67544bb895612ea68dc169032712c40c94cd988ae12f625584bc8857129421545b5895e16d2661c4b319b132660e68cc2806f00dc64c40b1839602c2313c1cb0c4d31a60e58c689a33140c62d4c59839631622acc1cb0ab1077e0e381de86770c7c19d4341863e0d022bfc4190afd07860e481e08403072c10044cb8966132a216c41508590dfe191837e867b0c7c19e433f863e0cfa1e6c4b5079908260e582088407072c10142078396081a102c1cb04090f3e25a83ce879712d41e543d1896a0f421e9c4b507a528360138a0c851307341444287839a0a1a141c1cd05050a160e682849867073461941ad896e06b20d3c4b7034d06a625b81a8835712dc0d545ff839617fa63ac1cb18e9227e25b889e9a2f026408441af896e06ba682cd0502e134561a5844c9a270d24200836c9a230dd41d945e78bce1972687c4b506921132686c30b19c1342e032832506d134261b880990765341e25984a1080a132a682c167113918b6171889886bb18b41ae46598956196225fc4ab097d340e1ba84a107f60eb2680c4b102ca064a67fc67d0635166e2cd859909cd1a1623984850b5918be342862e8d1f1a44257868f0b6133f625586590ca21a443478cfb8b2e0c144a6c4af129933e62cb84af0602163c2d8467f8cfe10dc21a8c4099ef02f40124425882610924a5c14f129531262a38c4899eb19b42ba4cf38c6e175a456c61f1159336e248817918e312c466d4c37839631c230fc4b1061a30da2edc61f0bb518de348863698e7072c6394cf1987a19b2217c415085d10ae20a842a99df028c1ed81048ce319cc3384ced8c2a0c6a671c45319c5181e30f86068c0b19cc3024ceb860e31062578c4099d30dd42434ce18956123c2c98ce0988331040c9460b8d22182a324c6910c92110a673cca1063527be23389ee8c3b187c30e4ce58d2e18ee339863a99c7053c0b84ce18b62317425f4cdf895e0c3c4a644bb88aa0fc425d4cdd81b63132658c419090d2756034816e885f129c2174659892227522f5c6150c361a4432d85eb0cb232c40c9413f882a04fa66dc9d502ca19740c985f38c3e17ca66cc4a10812132a66bc49108ae275466ac17119a719542f1c6850bc5334630a861b0d22196c2f586590326117c25f467d8cfa1a3a651cca30bd5333e1e28554886310542184ccd882a12942174ccb882a10ba215c32f085533261fe8375075d2cd65ab8b3f04ba2cd2663c4150855331632d8658998705141414c43988605c265fc4b1019e065a658c437097d329e137831a8cff12bc33f4ca38d22194233fc4bf0ca21a442f5868f0cfd252e22984131295183630f860c9943196432d861a98bb194461ec6910d1d285e257858f05ee16c2509c181096e30f415d816b050d27de3288c3893df12bc2c7830d0b61275622b84be929b152c2d9468b86920db2321c68d0d1518b6321868d0c59252e21381710d03190c34685e08cff064c22085b08be3)) (q (ReplayFast.packedGroup 6 0x1b8401246cd8d9e1b3401246ef8dde1bc401247018e021c140124875880221d2720c3ff099538fe2a483d90ae538f620184ca9b23124c6c8468f82ce1a3a344c58f0d1137d62c98a1686fb0df46fa4de78116379a24ac453092907560df81d49b7f15246df85b29c7712ec1f886570ce215da1eec3dd068e0ee271cc181096e167425484869c6f2f441068bf69c6b127c6634e318646138c19084dd080638c2719cc1f17ea15846104e318aa60f2a6eec55307a5376e6ee8dda9c5f0c1c6ccc5b1032711040c94d25839e088c6ec42af855e121a64dc151029a1b82322c733064e1ce206bc0d706fa0f321aec34709361164193814f084a0d7432086370c8931c61f78d248a5309d4294857298bb196462e8cf8836b12cc25b81b4936b13046518194931717cc34d889c930f11742338c70930717cc34d85b292eb25d41068219130525d64c3820f1329254e4a98219044626d24a9c987043e262a441c04709ea326a43ec975043a254a181c4b710fa220c6cc830311cd2636004800b01d525964b282211319220e25b8d9910fa220a6c5c08b1b1538b600780c89c57113c6b84e2981160802713c3170575255e71389610432255a713c221043a261a70ec0311c39170e2e185fc9c4b01ac711c5cd0bf5388625985ba9bdf0dcc2c98dee9c3f00c403f8e1d9c2a076263cc30f1219074663c81d09c3737b42d94e199a3207da70bc4f10af6160a70acda10151384e25b83169c2313441044e0f86060c144484e0d81da039a705c0ed0189180630084ed18f2074a43ec4b710f938260488558831b05e4248818c9ad7113c6b54e07896a155a0e8c03103a1381625a84b70c47024402f80ea815700cc19486230155380e28b822d0161333e2888503199d38060188c309bff0d946414dfd80d617742e74dfb8a9e16ca6e3c03b0216371a49ac3eb07c60fc449a4df98a2214ea6fbc4a7198d37d606e80969a8312a46a0442388a2108a6f9c4551b8137c622a827e9bdf0f8c2a48ded0b5e10d421e84bd0ef60ee26f6c6970d3218ec66283b9086612f26f5c5490ce6163c4524de98a2e13dc118853e96ef2de45ab856b16ed379e11780450191379608f812d075d378e33886569bc3129c2548c92971700340624b819716083410c8b8097172e2c1078bbe9bbf377c540821914b9377e110821d1715377610a820f14b5376e538822116fd37666ec821504422e0a6ecca75041e297a6ebc10f02520f326e8c00b1ba1375605181089ba7291c1078a449a7b023469e4dd18036057a450c5031141373e1dd845b0979373624684bc9b9712341f584bc81bf037c06e80249b93011c6e3c0870189371604580c49b8707240e381f6885b0124026842c9ae335c425f4dc1891e12f26dfc463077136f624f8d67998e359c6654dbb9996331c0a28d678096056230fc30d1ace187a6a6c349078a0db244fc89f02da06bc296848306a20f320b6c44b02da0f341be80249a570c2c69540438086011c2164d2b8a9e0d1c1b98d2b0b6d06b615e8d4d056d05fe0d481ad035605b40bf4d8f808a363a6dcc08701c936de22b84be9b6b184c2fe4db387c605826d8c481075935a60c081aa9a3735a468d4da386a203641e64b2396460a346d14b2395f20a4c5914ce18b1e33820d4c17d02d606a26b0cd61065136be1e2840c9b5b059c2554dab80760312694c373077534160b68d288ce70f9c1b983470ce519161f383731a0a19126d4c54f1571252e24b81671295369e0bc8d009a170d146854da586fe121a211c493064e108a6d1c28b15e5368663c85d29b3f08f463482469b3b367410c820f044229aa6cecd9d14ae08545be4d9d841a087452a4d9b950e08545e2487d9b320c3c182887c9b330c2417f830b110d310e0b28c431a01365e0258c929b2b117425f4d8d8b6a317425e45f78bee074a5afcd8d16bd364e2c7816182c212f26c6c28f1b19363e27b823b03bd30d666a8c3482e3059c0b84b5f9b1e2d7a6c8c3270849363e1458b309b1b0a545914d8b846631ca6c4c45f08ba31026c3c1ff09cd1836306869a9b0b28a44e680fb155d360e1fb84c09adf35bc1b34d81829a12aa347c14d02e10586347865082bb0584006815c9aff053c2554d7d8ef60ef268fc30f1a3d35ee005807a9af3187c2f88699061a163c68e4d7788a219126bac3c5081d329628b8ca49ae7022c1024d7193de19426b7c041192535b61918486997f0c3c65f4d6b891612f26b4cca31871359e15c85b49a1b163c6864d658a4202541024d63808a077a6a8c17b1aa135862ee85fc9abf13d419f461f82f2187a319c1790325108e2118633072135761bc83b4989f313c25f4d5b998a12fa6acc0870185355e2008d5586920f2a456c463071922a666284c0914f011c19e48a3868213d41d948a180be078244ccd470b59200626784d10aa51ef627c8c928ef718ec32b468387ae315a317c349081918b661e86370b2615242d7843d077917b63168899114e16ec25387bd100217b43bd88a907ee22b432a865308ae1a0c66383250712228c21588a100d218ba1c4c0a30711226645485ed0ef60fdc44c4d53890216b2452c63b0d2e16d2317c62f0bc622926a8c3071a01353e023833e9a9b15f46194443895e059c2c784430d3216ba6a5c3b919ca16ba6a4c38d08c6169a24ac49502a216042134d478902) (q (ReplayFast.packedGroup 6 0xdfa589c5e31cf1192e24683d70c952c26254853911312c161e28556865313a41944a5595de2b841ac89d893fb2f2c1ac89fc8c670c3c66f82b90c65081e63a85170196081a216c0d30859253652480ef13c10f0e2678e8e834b06941e1479d824a043c0d3479b88a605e40a98c428f3312a429c8c448f1713b41128e008f0315241f2859318e219b42d7c637187a315c21e85ae8ee30fac26047638a7e1e2a348c5931299192e2a783731c3514fe3b1853f0f3a1e043b887990cb217ae73586508b7f1a4427345bd87f63ada29fc5b90f360b743b8432d8c2a192c2f58c3d086a34e214cc54b032506fe105853e813f0a8c1538b42813b0274149829505162c4a04ec09d051a0a5c5c9409d960a0a3c584409b81e6292201bcdd9044e085c52a4007853210840df84ef063a02740ec809b000e16fc2ee85c1006e029c0aa409b8136027c1968154813b108418e85f50bf217ec2de85c11982055404e80368bd300b42f4806a8c4b37246e3836888d330442648b64887301546dc41898a4e0dcc24e85490b2612bc1a386731a9618e421c862908d206241c641978806065a109c21319650cb6312832c9dc318bc20848a587b222920c3c143030d3b7e2a48ed89c47122c246849110b534d60bc8d35098117a671181d4831b12440c685e90ca613024dac1791369318e0d88c6282bf106c20a815e9dbb014401480ef00d533be048820894bf33bc52f4edb8a3e081a4bdc97912f6121a76cc637187a1102680c2fd0b2616cc15c8d009daf00bc0c580a899df086411182211505297e52f821f044e295a52fcb8d043a297a14fc58f053d199628f820287f30fe433243ed891a0fb426043db86e60f6c06983bb19e633ba76ac14302b138be17d8d1c8b6f0bcc6534441877a0eec21e8d3a832f036c71781b108de11cc1e6844b034d06560cb8195087e11042328467077e33942db432986b20ca2769c2311cb122a645486889cd303b43c283f51229399e28b80b088770bf461e80e90875373e2f78dcf0c7610cc1de4e3d891e1302717c1b11c7936461cb8e669a5711446c84c7f8a4239a2632c2a918ca31fc104416d8b1e34aa0b5c16b02d9284e74c8a1286bb0f641ae4cbf861e32fa0bdc17b187a03a42cb8e2e9b2b0c3c2a58d949da30bf42a48192981f3044607855d1819393e28186109b130fdc6c18d8904fd32fe0748cbf019e393a765c9ef1d95362621b84351b1110ee0ca819708ce10ea767c3f31be1335666a827e9d9b0f8c2604d958ca2064e0748c3d0b6616d423381928c970bf430a861b0c9630f46628d95087532fe61e80e9061e10ec65f4ecb8ca21302651cca30981334e669816e9d9328d407d8ace8d0f0c3c3434ec78836106414344cd899a160a762c5b51d8710f46df4e3b86b238ea343c5931bf61a1c34c8437198a3a1a343cdfb0d3203543434ec18b2616ca75fc34f0799395e1ba8e569ae33134465491387e2244a4c3c30f0a96261c2d98699198a17c46db845f1a01310622b8165061a163c6b8898708be3102454c8a90d313af61878dfa9d7705940cb4e738a4639ca73fc0cf1cfd035e20080d69adb105c6b64eb987ee09fa736ce6d0ca11e161f883f70f093ade1ba83ce9d6b14e42d646258b821892674c4b519d13ace1ba83f91aa932c6273859f1961373e2f780e90c7619446e74eb1859e2422627c491189e0632489c3e312253abe1a7844c914b15244528c569d5b1a2445a4eab80960da26f6c48d1bd93a467488650884f053c2134c4988023122754c08d01913a9e1f883eb12213a9627a8c929d470514750c04902bd3a7e2a58b569d370fc474d4e9d87e209fa74dc6511be1356e6ad861a8b8b12a405f85390b8936a6075855b01aa36a274cc1cd03960ada74bcda319513a5618781949d2713d46634e918c6e34a2346c3fd0d193a3e26c853c9d1b153413342ab80c20aaa745c055004939d60b281690fa9228e45183ae914f0e84453467988121512266c4cd0cf131be63781948b8b0dd41fe83b2885b15342e243359cea0e1a021c3350cbe010c216804e9d1312841fd84ca9d0f123c25f483b85aa20ea2e2c5750b8a0ef2323c5db0c8d3a1627a833a9d0709cc7214e818a420dfa73fc26d020932be1a483ff06d1169e1908cae871f169c231838e9a9318a43218d489cfb2ba42648ab89adf0ffc1a48d6f1c9139ee27a83668ba317442e44e798c2e0c6a73bc52b071931be63781049ceb0c9471a4e73864a0e1a738c5350b5934a61ec80d51a5139be03c836c9cc7133c7314ddd89ba0c8427183231bb939b661e85b48f7b01343de44e589ae139429f4e6b987a1a22734c09504110e460e381cb04790e2e1c5845b07210f0e1e184869ccf13d428a853a9ccb145c29d4e6389b214ea730c2370a81397e11c85409cbb134c270853a9bdb0dcc1eb854f1bda16d272dc34d06d9396627b81de9caf0d441e94e55896a0d246304c3582ce30d2317c36b0c5e0dba729c4f51b2d035e1a480d69ca30f3c1e983490821016602c81e080e301c41b74e4f88ce0652726c54d1a5217142b94e4b87de153469485c518e134a62a68d289c930ffc3454e4796b213245fd48ad8cda19bc61e86290b6211744564e45971a083c5e04e438a5615ca51fca87084228fa3cbcb8704462fba378c3ef07d60f643cb46e18826124c23446df8dbe) (ReplayFast.packedGroup 6 0x192c35986af05ee33cc2eb80d303160412325cced0d9e053c38d44d58e5e1bb416e875d09461b72262c18902da16e4262875d05ba1bb2262c4c50b721af427184dd0aa21354676872289ab09dc00880190f021354683807b0a9209dc1f2831f16d627a432586b30d760bdc1ac8cf319e9192e0348ced0e2913566768716898b16e435582dd0d3d06260b68189098a1ae435180110046007c00c86d70df21ce40ad814f0d61131635186bd07ca004401186b90df2056c36b8739029e1af427184dd09921d0c2a88549162906260b0873c82db0584262873d0e8606c466186bd09c613742a8873307b2153c0d885b909aa138c661853b02da102c61285270e8105b60b687230d9e062438a416d8e6205b42c98740898b058417886bd09c61374262864b0d6a1a0c2a8854f0d7d1b0639182dd0d9d1afe2dc801100461be40ad86bf0d821ba42c983d904de149c2d7866d1c7d1b062dc8aff029e1d5235fc6af05ba1b02341c6bd02c21a0c26246b58d7a058426281b10d071afc372871d0b1e0bdc0b3868305ba1cd2341cce30bbe30f444e464b8646105c32581b10d05192e19184170c961a0e39687451c721d6416e86e48c9716e4661874705ba1b6a262c161098a1d6c3a68748898b0e040b082f10d7a138c26e84d500321d6c39787250aa216e40f083d90eba14ec2a6852704de0bcc6128e4d176a3054262825b1ada0ac45ec416182c21a0c35a864b0e861c9436186d388ae16dc6508dca8d6b0584341864b0d7a153c1eb8b651bda0c2c38943d787ae123421a843d097a1dec62b464b8c960f8c35e464b8e920bc439386bd0e660bec32588a90e2d192e25c848908ba123c36e864a8d07058434186b50d7a0f8c36946b582c21af41eb848d0d063a4426046838d7a1bdc37a83d70e0e1ad42a487011ad6194431b86828da71b4c3a4470d9be2372432846ef85e60c6a369c0d50a9e0c3c6e781948d6b12346f746838d0610f45b246878b1e1a1a358c0e50d7a034c55246878a9232ca0b0c16105e21c3c369816105e21ad40b38d251afe1caa186c2f71b7d05a606a8e9482c312e435e80110046007c00c848b0d6205a41f186ed0d9a0c342c786870b2636cc0b046878972122c715872882d31ac435e81690d0e05e4392874b1a360bd43a146878972122c18f86870e4615246fb871313ee1c6a343c9ef0ca23b320b4c6b10972122c35e868707c61c940b480d51a691ac638680110046007c00c86b10ddd1bee16e86f48d631b1c3588d2502ce35fc37d4d25863e12946634ca398760f8c651470d8d7a1c3469287129b270f8c76c4d258646105c71c870d0dae1d0c3a08593061637ec34c8cc50cb21ae2386c4b909160c8c20b8e390022008c00f80190e1a34941f186ed0d9a0bdc2c98d931b67115c3574d258646105c71c82dd0e1b1ba436087230972059c3864ce1829e05c23aac2dd0ea92e161858ce096b72bfc3abc4c91629192e3ac87470c961d723a9cbc304322e123a8cbbd04322dfa33cc1b10cf11d3e2a68ae88e330c7c190806500d20dac39845978c6e3302180c09f16b50bc618082f10e850c0638c82f10d7a165c39e86b908ae1c4c2c78301091636ca01bcd25006d1c0618f80110046007c00c86fb1bee1c02245c48b0dca127424b87348917123c245471985e21c6436b474d8362330a38cc5b905a21d0231fc6f90e71122e248848b0e510bc635e82c7058a1ba439486ed05e218fc34c85b90e311d2e18f87571bee1d7239ac31f0eb237dc3a94729863e0044011801f00321b7c6fb86e88e3333141628c390dc91c363868d810eb11be618f8e348d7b3a3c35e46dd8b3a35b235ec6bd0e6a1d3422b87510dba1d3c7438651187a37d438c46dd8ea21af439a874d08ae1b7432c8c430caa1be42f18ee90e5216746b684a70e96053c0b887189dd30b1439a4e8f8b721d3c39a82dd0db935b625b81811ad939fe73f8e8e9dcf11f423b844c88a31534494417388a205cc6954ec581e226f2670c45719c133e62548ce884fb0c042c7827d19f1185e30b85b6819f0fbc0674ced84ee0bdc6798cec899b16e44064427884e31d427784cc8c1b120c1d6427d8c1a059c13e829c93ef37244fb489b82ce115c13f86510caa182c2f1829d051a05c2406c89b101911061f28440913717b416a889a99e730f431b854907ca3b12220c2fd0a921104068819498df163c2da49d588b22752323c14f00d234ac3238dd4819f05e40678c6e865300b41944c6f84e2028c63743e180d20d1c06983e1020e33cc1de4ee588ae1a3a0b9c68102e53b8e136854f07b5183e10b860f163e07bc10f8b3e8c1f148c73f45dd8026030a2e7c0870c1d01b62ee85cf00d939ae7358a47042e293a747cb1f042e2cb273fc223041e2d2a73cc0411abd39b610a8221163d150610585409cd7089c10a8b4a9bb3199c6ec821d1c3708345234dd98cce2cfc10a8a488ccf082c06344ed86a601ea109c1fb09da199c1094dc985fa064a60cca1d06b2306269dcb6d0aba2dc2220c5f30d3617bc31d80d10a92110269cc05f01c9337e682844c99830d1c1f083bc8c7f153c2cb85b28c0f181c31f4cb39a760f7263ac14f0849310e17e8cda979739b432c42b58302121a159c2b30569109e24b8426818b00ec03d801301892e4e253848696cb0bec6f6451b997e175c73f437f8a36)))) (q (q (ReplayFast.packedGroup 6 0x2572359c6b3041a087c10e8a748e27006c00680c88e1f10545c94707860a0bfe17f890087170f9c193838a8e0b183c5a545c38b8616220a4c00d02923212380c03d02b11bf6134810101ea3b2237dc6bd1daa369237bc557100235ba1edc54d07b51ba61f780a3152d1aee00d8b8a8c2f32fc2a584bf8cda15ca180c4a91d69027e180809f054a2d021c2ccf118e1080e2af856716a906161028d6504060614243422582e2178c30b40b1816203e408089cc8163278407b8aae815b2d444f280fb149900be22686e90dee113408e810f022a02c4017804b0d7500be20a811d022a00bc1b68c80805f0464236810f023a11ec1d98e03039e0e04076802f010225f44b78211015a31da058c6f70232113408e80b112f20e14144897e83af15343d640b18232113437b84150f7a02c44b78211044a075c701897e816312fc08e8115082a0db419d84d104f202c235dc36d0d7512fe08c811d021e10543de832508da132c1448245116222bc4028e23089e12fc329818b1a411bde08c811d089a25e422686e9021e047423d846d075e04541b48119099611ec20a894312ee0d5c1c18937122224e449a83cb01b6151c44989f712751ba6087811912a11b8625483b28dbb043c6dc46c7894a3442361cd6702b902b66d080ac8d83054c0a687de8d7b002c69846a182a22112325c2cb121513c616288c28833106400a81e08833056400481e086330b0441d429185ba0b1c409428d854231a2017c031005e25aa144c415088a3a94742804106d9093e27881d88483068c08981b2839f106c20c847d08fe073c14382be839f075c4c9841908360a244cb824113320c64151828d049e25140e789811342192c1488904851b106c0e78981082a3a844ad841908360a244cb824113320a8c4b6818b051a204a325c415088a0dac1b683a10f79093e0eb8993039e26040e386b512ce079c128898e8483073c4c0824103ca263a120c1d71326093c4b841d7839e07bc4c041cf8c9607d432581cf12ce264c12886bc839f268432581d7039e1114350824112e21b044c9823d0076350c1a983670aca1ba44d284c91b5d1b060fa864a8483192c0fa864b04821af60f6898e8d430454085823c89af010475242419342192c02081d7039e10544c9825112ce09041a083650ade267a120c4d709ea1ad412044fb89f61422325c9a10d4203b432581bd12e11a864a2802b0d8217ec2e685d50d42264c32581d704161b844cf86bd134a1b744a283530522256c3618381015a01fc4b3811d1ae91b0e1a986c308211af64a2802b0d42264c36085fb0b9a1b844cf86dd0d8e1af2370c35b0dbb01ac02986dc8d431b844a282690dee1a844d046f7928a00ac36085fb0b9a09a435f89670df6256c07d806b00a6263c37b89a08df7251437d89a08dd3075c10586e88df700ac36085fb0b9a1afc4b38565134a0cb44c7805304e201aa37bc99303ae073c1208ccf0aca2692350c1d7039e0a4436382408c971a8432546e987020e840ea899c8c97264c32586e1933e15bc4d046a1928a00ac0eb81e90d8226844c785fb00a61734325899f06b615a435089a30472256a363c41506a60d644ce839f1d091b060eb820b186213c44d3464b899225c2148c4150d81075e32581e9131e26843708945134e13c4015829103ae17ec2e6805304f603b4035835b0d8d1b860fa864a8dbb07a44c7429185223b1c4cb464b932611fc23e8419083608644d084eb0bda1b740e985f919220a1c4d38997057e192c16388968dbb0a544d3424f84a2093a363c99f0d8704c44b846c186a60d641ad899d114e267a35fc05101ea01aa35ec55d1345093e12789668d7711ec20a846d11460cf235ac03b082e106c0438e8a8d671acc113821714d51ace541821517811ac60d183168d57082c13d46a5863619f42d943b78aa618441db42b186a6357a157c2b1055d1a8601480fd00d51a7651f8a7c8d230d6450d432b86b20caa196c08702220f1469c403585fa0cb2003c035000d14fe138853e83ab00e40ea468388a631d2325c2911c2d086e10d8e008c7f08c465246399bba03422adce3101a1025604a8e80866f129419b455188ae30d229fc0d31c95124e2498d7688ab115474e44f399ca3302262ccc51b0512b601d8d5883ab13cc6b081d485eb011c1d4836d1abd0bc65bb82f10ac215945ba42f196aa15745a9418983122cf41268b328313094c1248b4c82db12444da416185f61a42071c1bd1ad103460b680d102c21b1c37d85b90e0903460c4874302c2034425081890d7a1ccc1ec818902c2034424f87390dae05e435e84ad09461d042c984a10e660dcc37086930c72152462b843d1a7d03460c4816102da1af4271801f09ba00642a8854905e2038c35180d107ca39f2178c2f5063e0c8c19083d507b20f7c265873305e21cc217ac5490c7e1ae436b841d0022008c0a7815b16b50bc66f28368831305840c485b90d81062635e80d5003e05b400c80eb05ea138c26e855b062e153456e416182c21d6c0c4816102da1bf435e84e3003e137400c8da8831306dc0b6c16105e21af4191841702da0624262872d0d4a1d6c37282dd0eb238e4771874489ab183c5aa44c5898a1be40c4816d05e21af427184dd0aa213542a4864b0d4214fc34e869f05ee163c0b385c70b69192e2a480110046056c1f282770eae) (ReplayFast.packedGroup 6 0xa4035471f86a60cfa381c0ed01c11bfe28e86fe84af095c6d08e0084af00c412b46ff845635ca37dc02b1c2a12b2063c1290472031a354c00300d51a9e27a8d4e815301fc07780a8878b0f1462d4683923e24ac19389148cff034c42146498c920bbc17988248cfb09c4137876c8cf7152c33d42ff85fe243a33dc54d10cd192641a8305109518ce319892e8c8f31fc64e464190de149c42e46338a4e247a318ca3b1496108452944e189a6138429e461f87fa0dd474b8ce88c170c3c4c581688143064c05080a70f0d180e0a98d2a8633167c18c446187be11822f0c1411acd118622c858f08c10cd61ec833488c315241a384608bbf1a3c47145bf832617b22c5c58f0a4e0fbc05188a689ff357c12344bf864a0b6218ccd8705790a4618c8290865713a419544ad805631da24bc10b09590b6624b8682843713ac10d41a5896a069216acd85129a03d4762429f85f60a7a162c54f1161070665482d8832707040c9426580f20dba0e1c8810b2a22520c9c1c30b76064c25f84ff085e37dc02584910296129c20a8ed50bbe05e4162826505fa310c33f85910b161f442ce8c430b160b543df458b9886124416a8ecb0b7e0fac67487c484cb09942c58dad1179177e2ef82d510ed177e16a8dad0f6913fe2178df70096129c6dd8ed509fe167471344bf897e12443b1882d07d6130432880e91876216a2dfc4910f8e328c3df458b82ca36020e1c1c3038316e40e042dd85ee1d5a0e0c1c105ba09bc46a84f18b1e0bdc2c5831a85b3105419b84a50b3e16fa0ffcce91d5e167a0e1c1c30326177c27887c1082a12dc0c085bb0b3a129c2178df7090e012c6b38dbb02820b5416c872d188a1eec0ff8e93072e1bec72a833e89e3070c2f082c505aa13fc27888b28bc3064c0e185df082a12dc0c085bb0b3a129c2178df71ace36ec2d6804b02820aec3968c971abe395431843d78a9e0f5c5b245df8b2a216a2dbc3eb1151165617b858f0b6e162e33e8d1c897f0b5446c41c3838616e40e041c3832616ec25f858b085e052c2ca81c28b1723fc3f486d30b1516d6026836e8b630f3406845959b5a09922c6cc8b0a79162e3b18940884f230c265431d87d2191a14fc2f305de239a14ec47f035d070616e829c8327064c2dc81c0844b163c30f41c1844a07043e58c390cba187417d8ca6838308940c985a3092e114c14f8427187219443298603187a314c341831d05f609bc2a58e2f0b660b540e0442785aa22e2112c22504cb0b543e74225844a070e16a88bc838316342c58595084e07040e18264853f09bc14f450f8a02315227fc2c505aa230225fc2d511bd12be2548cc886bb0f942a48cf3097d0a7616a88e083270b740c982d50f99064e0c982dd0fd60a7413b82d511760a7e17b8b130cf50a76257849708261d9435486a70f06114c33d816712960bdc2c7829c832716ec16e87eb092e0a7c38f87210faa114c17d854b06ba22040bc8e750f36347c0c986330b1a162c32088dc86bb065c0d8855711f6330c47c835d07b223f447b429f8b1e16ec27f875b053d13fe0cb81b10aae1d5416c880d04de09e45ab429f8b1e0bdc257849708261bfc38187b908a6059c4a58ce1053b177c2f082d50c1630f43248c53053e0a742d885b509fe15ec28784268fd7240c11287ea91fb102c5b848dd8b2a109a46dc4a107f6344246ac2d51175230e23981a68f830b1416a87c08d1b036c346422588a6053c11247cb85aa1f2a45bc54d1163034c66043db84e20f6a1ddc54d07ca034c2b983bb020a148c6844161987a0582457c5270c2d22b66e2823e8c2f09c430b48a784e2152c18588ad0ae522765a8889796de15ac5b640cf861e033a449c3d916e121ee728840c89e7029c73b44358a9e034c279442d868e09c4216417b82f6194475c8437086a33aa435c4911b0520ee2388481075d20b616a887a8fcf153c6c947c9816e33da3d7c65d0c3a16da3c0c3a1048d1d8e3b187810f5e21ac41684571a1a21b23d7c7810ec61ebc47e82e3116d1ebe32c86550bc63b9446d86590caa178c7728b8511b91e063b187af0fce0b8c3e4477b85ee115c3bd44f185ee13c23b1c7590f0220ec40e8845105a21b42c782f711360b4c1fb83e310121d8c2e2886090771e0441d88ef10b70b5445b483b8cb2197430e86550bc63b942db88cc8f031ebc3ef82d50f910a6618782988eb3216c3ac891c8ef71d5c18d875d88ba356a3adc54b0c3d1d6616a88d48eaf33fc50b4631812a0aba2d7ce2914bd11866a5846108850cd62a485930932149c1b985af0c620cd23aac54b0a9a24fa3a8c4a119d11d2e5f381a315a91b0636086e7058a1cfa360c2c705a21b522bec2910e9513c632c865d0c3a194430581670b1e0a7c18d825317950ad625b828705063b1c2be82b486330b5c18c4291852213c441046a18d821a843d3474b917e234416888148e93368c1ba87348e8f11cc15f474596060a5c5c847278ea2083c3934741841e2eea39ac00900260322397c20f04320a4c585472d8b3a0afa395cbbf042a2a02394ca7d042a2eea393c751041a2e22392c725041e086459f47259642083458f43cb86420c8c1e580d08e471c8c392820d043e2e0a392cb8d042e2df2391c2190446391238ec59d0cc91c6e00e8e2c8e2f366c10e820d14f11c5638a8961042a265238ac20d043a)) (q (ReplayFast.packedGroup 6 0x64c16b85b90dcd08fe171873e82e7072c0e383911b3a09b20b8c23f0e4609b20b7c79904d9056e377875d05b903462388db0803f16e44678193103d004600880d1003e0ff41e5401f82de007c0c9801109c61374376868d0aa609bc74f401f863e056c6fb801f0dca1ccc36b873907d60dc46b586f50ca20a643a1416f8796004408e863882b7007c2dd402384f209b200fc55b0023004435c81930d5d00662c9898280230064008801f0296008c64d86ca80470c7c218401f8326053438540198d3e064c351401181a212d400884170642006400f806500f60c641ea83ff0dca122c22b84bd0caa178c0b781630899007e00f81930e32008c372848b06e21a3c37a402381a20c7c00880230df232bc0ad873113ba0fd432283fb13bd007e068831f0022008c00f801902e206f437c8caf02b61b7c36c86cf00d20fd40b389df02e60fec36d417181a20c7c0088023003e00640b886f91d1232bc0ad86df0db62bec36c41718dca122c22b8d830caa178c0b886ce84871acc121826c8b7f388c26042458466336201bc245006e09b2266c4cd05f231e2266c88705f6221215cc2fd0b260ae21dccc4d1d6603342a389831d750ae62a483470b66340434b84650c760ee2136c5bf0bda09b417d880e84db09b440584cd101e164c2f6826f05ba1ffa136c5ed05720f541f183eb07e209b4403880510061fb41ba8d550856151c40489f7101d09b613683e307d60fc4403880519ba200a15cc80f0ffe1ff42c7889b0f4109b63ff880f0bd609b4405876707ee0ae2136c5ed101e1ffc3b3826d099a0fb62c982dc857335ac76783ed1012200c2158804832b3af415c8194877710141dd48098bda064c404488184d2220444448958a56217648f819310b922460c98858911f129c73846c98e12064c36442cb919e0b2c48442c985be0b24169883486f302dc1bc86e0911b0ef45fa8bfd0abe2ffa1dec3bd0ad2158c60143bd877a2fda444ce330ace15b461548818aca15bc612487790960c3c3f9487390e6088c1108a4e90e729141138b2c90df083451e842114dd1c1610e8215161610845dd44d589aa0834382486b90d608641118b5490d72c8410f8b2c90b708545dc483d94920864522482f8b4a307a2d7c5af0e451fa67368dd28fcf115c6e047df85323a6a3c0c32f080e09923a4c82306e2237a323c64704110c66190831f06cd01ce0398e5a8503167c654802505760a0418c46818d02275239ec6691b550bfe18582fe8dc7120c23983af04760eb2308c3cd079e0d3c30846a7873e1e022f3c45702ca179c6db468f88ae05946698db68d1b18e408d83ca8c5f0eb46c583ae8797137427185530795181e17188d28bbf0fdc3714411915a091a0c4c18916690ef62ae8bf886e3177c1de814d08ae0dc40c986590596194c32a85e30d1e1dfc47183f705be17b420882e311e616746fb8301064a0e2447544118326177c1de86590ca612e41b8814d08ae19542f1868f0efe0b7c2f683f70596238c62981bd02ba23bc57e82d90b760c943cc841104e218bc0fa8af68bbf064c3e186590ca2234c61e8eac8b6f09ac7214371877a115c32c86550bc60dc40c988d30d1e23d21b8c3bd0cb219542f18651187a115c0c98cfd0bbe3ab40a6868f05c60dc447944ab9a26155a1b8c59d0326060432c865318a618a425b8491095623b406d85b70c0e23ac34688ef094e1c3c6fb8c4506e239ca346c1931a5634bc474460789521a342228ce88b6f0fc41f588e9189a23aa255c6590ca230f431b83e30fce16dc06682ed1a66058c25545df8cb219542f184570326177c30345b79d8634721dec1930fca12441de87d30d121a6466284bb0fb210ac2db87da8c0f19643288c3d0d4e317430346a799f622ca303c689118913fe64184fe877b12440c987d30fbe1f9422786890616163c2a586991b1a33141f883bc864709c4303416b864605aa054c323113d00a601480a88bbb1d242ee459987521a9a2bfc5990afd07fe25a81fe877709c41dd414980360522216c3f50859181e0698e8c877b372c3f4426784ce181c1de403585fa00d2372c6e503261cf2416c8f1032620ba3fdc7fb03262242406c19310791fe622b8d0d104d03a644681930ff100d630a803501d230f422f845d1b311fd6499819310e51fa63ed87e90fb11fae5878bef084230123f4c86b097a1d841f18cdd0fb91f5607789688c57052c21786a08b2f21940c989268387070c44743e184e215341f0435f86be18ac069854d0b2d1f466a28d2c80b7016c62f47cf88a6053c0b747cd8a4631ea3e5c88903261fd23e3c55713d11f1654c8a1f01f62fea0a8c151163111462a5845084f70fd4034827b14091f0607c80ff13751efe07e8a2e8f771ed451c80fd15d11ee6015835b1c4a12b23dac0f701de2a5a371c3eb0f0d031e1d180c6868714441a145b1833a06da195c02d065510e62d886e28217042c21c473b8b3615fc61f45b183261cea191c321064616c2258c5170f6a12c2009c0131af51ed62ce81848bbb00242ee4205841608123c1c2351ac51d961a984108cb7015c32d40c38416030a306c4730c191d8e02987208eb711c464a475788e2351a0d5c1bd03550e661cc8cb48a3314642a942ad8eaa0ab2363cc830d8e32023aac4b719bd02ce1ac86be815f011402683b4800302bc00080b28e43) (q (ReplayFast.packedGroup 6 0x1d1e6ce823c8c6714d43194149883605220cac0d50a9e0652123ca5f048d1d0e2388746835b0c5c0d646078fea181c425473b83260b9416f88d08977064c25d407b86ea128403d46078326181a39cc8550326245a385c70b130a087c4c4470b8432088c4d945df907e0b8c48b44bb85c621e204dc5df013628a407f8aae813703e404d40b181622d4455980f513c90b3e25d8c87059e1c2c4e7473585f20bec3fd47098e6a2fda25dc4bb0e111cde39b821f044627aa39bca09043227c239ac22317111cce399821d10791cce41e822116411bf654a821f14fd0b3e16786fd190d1cc64a48947090d1c8e4d789b1090d0b3e37e87c085870b2417582cf0586205238ec8f106e2209a1e0c78d06e21db21bfc3c106fd0ece36283b28e3729341108b2884f709d4250835301da0dd41fd827b00f7016c3e8807a80b7015402d47199756094c5ed4717973a0d644f94713978a301c12e8bac8e23212c3d388490ff2211a385c0f901e6270225dc0f709751c2676481010f7d1c1626682ef1c1d1be670a8c308bbf2d4452680f115650b7637a85df05b91bd61f583ef0f19177e37a84d91d66177a37ac91f1d66136234fc3eb07c6224434f44d989b224941f2878c89b30fdc1f1878886330c640c984d88d3f0fac1f1891a8d0f064c419467983262092322c1930f650ed636683b48aef30e440e42eb9026064c45f42e985d6064c17444bb8dfa3b240778a7e895f13dc29e445b88b62f941068bc888b7087c32243dd84de210a186cc0517f615a460041a78d3e3ac4423415989ee1baa088c1590b7204440d383710326076c16f88ce834f056408881a7009a37dc02284af09b20c3425288471096210c41f8d6b0ca218dc61e8687104d0c360ac8111009a01142578df7034e0c34137804d008a12bc0ed84d907ba116c2a482d31035116e169874887bb12a42b9852311310c3626c866d0c6e30f41ee884710e2218c4298347061a20b21eec675198a19b431b8d6b10da218442885490976116c1ee44d989b2218c1ef885289b30fc41f1884e84cb15dc6f1827e834f0444026803f080e0dba088c1590222101c0d386cd04c9069e2038539017e1d6c18041598e9a16ea088c1590952044429c80bf113104460ac81c70d7212a42d6868501a21d5c0888127016e17ac0d344a5908a0dde1b8892a82b3320433c85bb199a0ddc00d815886ef32041bb84a5002a359a1bbc1c7190219e42dd841509f212dc01286cd02fa008c1bb84d88b3f2234440856b1111136633c85bb02de02fc29c820904850b2e0c9837105950dde26c83770b3d09f6413884b0f4e205413e88348de7064c1b8892e8de31b341d644dd9d26150a1c8c55b09ba16b2105c20b07211bb6105871c8dd7082c64f45af841616ba136c88f04d90046008826c8dc71b8c13646e59b3e09b2208c41104d91a9e353826c89ff13fc13643c384160f0a13dc20b04f518ce319826c8963082c25844e1841613822c6c20b0b191b7e1058c728db7082c75446d984161c4a36bc20b0e35177610585dc8dab082c39a46d1841634f20c2c20b0309125e10584968b8b1714136414984160522103c20b040d0ede1db826c8d9f082c73345cf8416173a366c20b19ad1b2e584826c8d93082c76d466584161992362c20b1ac91ae61058e5889cb082c27246b3841622aa357c20b186d189e10586268c9b082c32646a38416316226ec4dd04d914c6298826c8a5f14bc136423b847609b211bc23704d9076e0ed826c83bf082c0ef422f845e09b211ac23504d908e611c826c846708cc13640c1818209b2118c23104d908a6114826c845b08b4136422b845609b234fc20b107102e605c826c8403082c10045438416150a064c20b0191091e123826c8a6f14dc13645358a6a09b20eec1dd04d908f611e826c8a7b082c29e40b5816a09b205dc0bb04d907f60fe826c86030c0413645398a7209b225fc4bf06dd02fe05f826c8d3b073c106820f13091a3e10f8a9a8d1b292410f8a4e8cab195410e820d137d19564e0821513f1191610b8bb8850319141408bfc8c8b083410f8bd48c83190410e821f151e2a842108a408c7318e438b46418fd6089c34e46398e0a21bc34e4281842e2efa008c0110501037e00880de8c67004439d42ad80220ab230fc0110c3d183e0088754838300440e041ff802207fa2f6c0110f9117ae0088d048b430044658459f802235022cdc011195105fe008817e8ab700442cd452d8022167a273c0110a59138e00885a089bb004461f44b98022139a012c0110049122e6c589fe85370a6c111822714b510e65fe82271501105e71b8217043e2ef20acc15902ba012c6fb43cb85c20b4c4244391986e00da190c88b03261fda18fc641032618ca18cc913122a0f7c49242dd8f0a39a43c6429b9742088454a4279844e293211fc6f1047e0f8c1f28794847f1bc43c983f71279072601e8eaa8043183c5b74017802e008439f870905c61b52010c0170daa08fc1b886f30e221c2425c8021001e07240e681590c5606dc16e8af905362bd200bc6c905ae005c0c986e6802f09e40c9823f0042003c00e80170dd61b14366819318821ab213cc1930396073418c82790da10c6616086c884f30604396423f84f21b5438484390b7208fa16ec6d50e12008400781590d6e0b8c3cd873f085e1cda13cc4390d92) (ReplayFast.packedGroup 6 0xb7c1648847017a210c1f18542817b02f46eb84450c3d05ee00f80e10952084c2d4817b04fe1c24397874484ff09fc3a3421382f605c200fc0e1003e1aac00f85b901c21d1c0b883a30e4e059446783f70ef9007e2dc80e1003e1d1c0b883a30e4e059446783f107c61c9446388cb021a313200fc0e10426043c0928e7f01c20e8c00f8542842703843f481190262007c6ed41498292050c04e401f803e05941f883e31ae2231a0bdc6ab01c305bc0708539006e133405f85b90372084c0b2877d05d621e4469817b119d13360b780e10a7200dc05f85b9037a16e40d48213802e2c8c351828481c314e401b8cb90b7203820d4c2b902ca0dc446740e18286168c1c08539006e02fc05c8015028a1cb407081bd028a050c3968313035103860dc80e1062a027c2668b43164a2d8c558850d010a084a1e2c4eb196d0cb6281832d078a00da3bac19310a5173e02285ce8e331b146aa46d18326213216ec1231bfe091a166c5b90ee90a4616e8219043a296a13fc9750d3a1b420efc57d05220b320bac04503be13440ba827e877706e443542238776088c113895489c7138c15b8181062d1c4e38c87128df300c437c464b836e04440de42cd859a192c42446a389b6134c2ad830083072ba43588b708197006c36280cb0d46060c24347b38a2e14f211fc23f044e085c538478d844e1e323d7c21d13911e8e10f822713811e8610b8bbc8ee31dc410a8ac28e572ef410a8a7e8403080410e872a8de308743784089808a13dc044479b8f36087410a8b3e8f37386c524479992a208744b9468d8d1a2d5410e8a4e8d1b089c34646ef8f7a341c64045f1872e0e7c64b870f0eae228a274c5f10ddd0ca601f86b8860b13a4194429f853e0c123cac45719a91e4e54a8a930aba2a5a3c8cab51572157455b478f86e221123c6c55d15091e2605f82468e331c641268249176d1cee1fd85568207175c08145098a12210a1e5c73b07960ae2182c7d7060a1f92194c35906511dfe0498c6a8ef3322c0df476d82ce27523b1c0030bd11ca61478bdc8e1b1c344fa828f13d91c361458295141d1c2613a827304491b260e381cb02e1186642083d910850f06384821f04322e8216ec61914fd08961e087790d921e343b684910f221dfc76582250a8e0b72364c5b90d91065618781948d931db43c782e30ef90f063b6877d05c61e3c2dc83c08cc71ca438645b5807e16d2310c0a10c4119862ce86c8840f121410346218eda0294420450983260b5c43244fd81da1aaa194c4fd0a120d6433086630c42173419480a50ec51e1604580c88ee328bc1068a2c8e7f04a433346658cca08741108984877f18ec1df46e78dce064c39f42cd859a0b8c41a47618ca2095a3afc76103261d7a3b7c2d702c91d9e09886aa8eaf07cc3b384150f7a11141b68405080e0e7c0f787568ed311142038e6e8ecf11140f9836a8eaf06f44bf89730ad625f23aac1cf042a08344af475382ca1f0a3a4c3eb07ee1dba394c21d0e5117c62f8885a8e1b1ca41068a6e8e0f1c1c53b4201840229ca383c20d15091bc61068a770aca29ca377c5f114f519964af821912a918661108b888c2f086452c43cf8c4e0f3a30ac6b90de117c610e820d14d9083e2b78563041e1d4a2c6c5b3191616340df85a918d9083e1078b8e8b6716ac1d585408aef2b245638563158905fe0d480df02fd0ed6400864c80db0d64194802d00d90bfe38382ff11c905de36281770769150e5a3820f1651146e594822316dd117e22f821704462dfa22fcbd1041e2e8211fca95042a2f42061c23f12f5022633380c30756022404684418b52163221dca9f04422ea21ddc963044226221dcc51709ee150a100c20d1501032e36286650196080215cc165102909fe26a827f043a08641068b1f1b1e291a13fcb3f042a083c5248d8f1641081607680c282ef1b7c0058ed282eb022c1024165832609fc3f7882302ca05d440b83f10a961c320bac27f02ca064c41187ef02ea1da46ca82fd1b1105d60b2819302ea19442bb819302ca05d43288257085620620bac27f0326208c3f7843b1da237240668c49103505960c987a302ca064c411827f0fde05d4220881b077620842c982fd0772206429383ef0c2d05d60c9816510460eec410859304fe1fbc17e87691a5e065440d416582ca09fc0c9881f10461fbc3b48441103605d440b83f502ee148c46d80990a3505de0c9882304fe185c3f74175832609fc3f781650ed2208c1dd8821102e0fd4457881882cb064c411854b0326205c3d1819310460eec410859304fe1fbc17e85b30d3217c434b86710d2a178c3498629103e005c0b28d011aa23aec16d817708be119440980cd02ea206405f861510360f7c15c46158942317c46d844b088a14dc0ff417588b2149c1f38571070e0d640ba43bb832616e440f427f832620443d183bb103e115c30a87af04fd18561f583f707e20f8c40c87490ed10eee1dd8193102218543b481970e9a206c1ec88188c2b09dc30a43bb83260eec40d81970ed209dc4088615832616e441183ed10410eee0c9875510321d340c987a310221da43aa881904ee12840c986ef07c2185430c88170c6e176433883ba8eab15341378193102216e441085270ae619b461e8df510451d2640b8cdd1035095e24687708423084412b47358e6a21da1e5c2df0795))))) (q (q (q (ReplayFast.packedGroup 6 0x374384818f0b560634090879d00e6112c2958369086e305a0c7c4a90cce049c39f85ab0952063a0cfcde709a903762d584a900ae199c0cf818d024a03720e1c1250041067e2d584a90cce128c093873f09aa1cfc6f38462831f13546f3886a831b0f046f3841680e7199c09487bd008e1e1422f4057831a1aac0c6826902ca128c25384a9091211bc02b88451082211c6b5852b0ca6195c3148671071a0e2c2b9837302f6151c6ab884280af063413480730946129c25488950a561d6425384a90912113c0c785ab0296015c31887bd10e506360b284a3094e12a42d582470f7a15ac0b5826b150622542958709064221043ac84210319063e1b88d6b189e130c329832108ca18a4279416b94fa087c5474169951a2714549814786de1cf206ec51b1bce0082067c7a11c6d01ce03985ab150604c454a40738b56293a02bc4a3094e015c067807303260dda039c4a70952015c3ac84a310d2211424484c10cae19c413980731d05033e25181b680e7151c2d587930262177202bc057026216ac0f7829a80af129c25485ab048e1ef4320404389e2064c021892f0c36070c3fa8d370fc5010e278819300e62484021859700ae0f6c0ad40578086165c2ab84f1032601cc49083d90fea1524162840b16e205a40d881c280870b141ff834909e2064c03989210fea152c0218c4b1aaa11bc720836d0226371c374815a80870b141ff80730dce010c3348c4708de11ec240848306f6154c6878cbd00ae1bdc32f816b004a077c18b81470575010e2788193058a0ffc1a48073124212cc3fa86e70dee392420a849f0a8a010c089815b019e070c06e82ac80e70b1425986e709421014352818f038601cc7598c4d0336067c3d4841b01be0ccc1fc40738bae056c162840509421fd42cb854907ca09c406985571dbe2ba4039866d01ca36e43e68572831f063c16284050d4a06cc2ebc2c5080a1a942ef85971d6631340898d4c858b0b142cb85d7032e070c27881930fc619cc6d385f30d361eac3fa4673858a165c2eb819703860c3c3fa45d78bae13c40c987f5187a1eaa2ebc15b04e21fd42a5817b07ea0b142cb84f10326175c33685730a4619cc08480690fc519ce0c980990146236c49042c582f61fd427881930ce60b140ad46738fea13c40c985df12421efc33945df8fea15243a685de858b0b143dfc63b0d2e1eae34488f28d030ffc0bd44f190622124137884909e21fd2212c4590d0210923d4c44d1a1e143a110c21d04422e1a008ce9900211e7e3e182b9029e23323cbc3ef07ca21623c7c7f1032621fa3c6c1930f3d15865b78b710ac22d421ddc18107751e1e3cb821f0f2e08645cd46918d22305a10bc35b06aa285410b89fa8efb2fac1ac8bf48ef709bc173455b8116156a3bbc13110e519ee33d819308a1110623e847708811dd61b5817a8d3f1a7c42e83d90ee724940c988628e33362c00f461588ea18522adc6610b751376359871881d70aac075447188e2144c2ad84dc88831214220476b8b5619923afc4a90ebb19842d6469d837a1a3209cca0114f603bc565409b8272026c0ad45b3848e31a43a3413382660b540ad4245848a03242d9854112ea1a742d4808c849f0a5412746ef8a8a1bba39ec35902f519963a389570cca12c239cc1cf054a26e2397c2471cca1d1a396ce4902f51bd611b83b08cfb082401b42cd8836183a112c34902f5056e112819302b61dbc166415b844a064c3bb87730ebe115c3b5867d02b5189637a891f07ee1e1a305c7ab03261f6a2f7c867032624a22efc169038512f61a486250e79124632a83590cc5119e36483a902e5118e0db886a887f10543ab8c80887b10f4598829715e510f614a829316010c165278b3b13ce2da41828b7482eb21ac0ba868c886f1c242ef817a877f212c1b8893083930dbc0bd4195906e064c4834169832a119c0b441919a0e05ea0bcc1790922373c0c88437087e35f425e416981aa06540b4860b08c617bc21e83be80870724021472986ea1bce6aa817a8d4b1284265416585a60592151ca1105462832341c15d0139177e34183270f1d03860708842865b090c3a384f70a750bf6667832c82f70bf4379817a88a7339c691430786361d7435242fd82f60c1c2dc82fd02c90c1e0bd819304de114c3d4877b105100666a88307003105ee0bd88c70b72177a0bdc91908a605ec3e5883f1a6e1f62379c19310ad114e3ba891488870a545c444138d261a5462985e302ce104c22982d90f9e342c221464f84de193a30dc6f3109113161f2884285fb177c16b8738806b0bf401a831a88bb09dc17d854b06361a9430d845d09891c26420837110b91bf60388c891d6d1b4675383eb07e21b4230fc1b90f3517b60db879a8bbb10e43c68a828b1b1ca45f4456b9542087c543450d929e08844b544cd842a2f0a175c30d184615ac61342c98f46282213fc27f044e1bf213fcbf7043a2a52109c1250a8505ee48a8371107d05260db87e881c3064c1b8892480e30dd475f401f8b7205ec07080710e8e007c05ecddb02621fa200fc0710e8e05ec00f80e105a60b7c42383f107c620fc4218d13022a3132038c0e100e21674161407180e212a42d6407182f6007c00b80e10a6616a41d183a9017a25d434e87270b1a05242f685dd00e20c6205ec39b074616a40bd801f002e0384254812505a6) (ReplayFast.packedGroup 6 0x6e409986cf0d1902ae3678132814f02ac05380a1005e37a438a875500ae13dc0df8c8b0a2a16a4326802d018e0604064840d10f6069c0d280ca8193029c050802f1bd202dc05540c7814e02840178de9005a187c05bc4c90f3502ae05380a1005e37a438a875500ae13dc0df8c8b005a056c1678dd9033616e430f40a780ae02840178243014e02443ae40a7814200b40ad802f059e0b5426486cd1dc102866c780a0812f11ec21f83ac809f199c016c0a7009e00b4093811f012e16641d48883008e13d417a828908920d2c36b805708e21b6a04bc04f005a047c0178127009208341b7817b014e025c05580b706ae362c5e740b79b162f32055c11f041a122a04bc11f041a049c1b7817b012e0d541ad8d8b13f5025e08f81271b1627f2024c36f02f6012404b877d1409025e1aa835b140501261b780b702f500fe110861714f900b6017802d00ae1994053402d807e01e4053803f09ee013c01780970236101c3268de90caa1b34331802d04020d4c07686f10ee2014435c80490c7237f41954097814e00fc2da86b8807f029c017804f018e16e401f812d0c9605ec6418de9092100fe2dc80a709ee00bc0b9804f00ae032438a8755012e00fc03780ab0bda1de405ec199017902ae01785b9022217b204bc0c7019200bc38a80a70b5205ec0278057026e19541ad8097009a320c2f8819b015503260538de90b72032205bcbf5016e281a063c02f0402015c0bb80c68193013c08881b6818f029c0178de9040102de1ab8bec814f00bc05b80a7048502de063802f016e05c402b8c450222032205bc0c7016e1d7a063c057018e022c3ae40c7805e013c06b80c70362032618a870508b5031e0178171008a013c0648127018e063206bc0571889031e03980d70d3d013e05080c7009e0524097801e82930524063802f019201143924149818e00bc00580b7048a04be6c780c682430864593411d965608645a9410f965208645a840dd8e4e2e041aa8741170d031e017868d005e015c063879b0f3212c2065c3710c9213a2063c02f10f9025e1b780cb02f5013e04586de805f1aac02780dd005e025c0e1823e812f013c06e8129026239aa027c0dd012e07bc02740bd83360674273404f81ba013c01785b9021e02f40638212817b00bc02780dd0b7202f4087c667081a376a071c4b701c606ac103810d888e0a7206ec0dd00ae1bb46c585ac81bb015c05380dd02ee37a206ec0570dda029c36286df0126002c28b80dd009e04340c2870f02be059428686a10f3d04364b2816508a103762ab804f80ae12d4355804f0dda037408683fd021e14740c281ef076a088a087c6ab021a047402786ed0d8a12d402b83d3088a12c42d6410d8d56013c06e802f021a046408a8e0309ba0a6c3638169044e2dba086c6c50c210376362810f02520f3a027c1ef009e1aac0948125005e150a027c6ab01ba0ff4200811d025e04c420181ef006e13940a4837d021a013c025842f1d09013e6fb804e821b17ac693404f82ba013a06ec02f03de376a065c0cb02d208544fe40cb952608545e740a180ae3114161402f814205ec01783f502b500be01780a10b7201ca053c0570dda16b2017c3d5005e0de43af809783de007a017c53300ae110404b80a107aa029c2dc831919f20dd42238445005e0f3204bc05708fe11e404b81f10962007a04bc09703de1b7c00f4097890611e423f805707aa023c0468093012e04d4055c5b9036d028605080ab003e1aac03c83d50d9a0dba055c0a10d561da405083d500ae1b1431783330d5601e405380ab019612c41bc85a706d9029e25984b5014d02ae0e381cb003d029e0b280a705be232c1f188ce814f210c1f188468143028435540a587ca0fbc3cb8193123502862dc8d2f0d3d015e23784a90946015c1ea80a501421a7c0398875069204541b640a18b56129c25480a10f7a015c06e80ab02f604341aa80a6821b10e410e868e815712a402b80a1094e1ef42d580ab00f2029206ec5ab0952015c05084a70f7a02ac0528de7023e1352055c3d506de05ec0558de7042e0a02055c0a706ae0b243d187ae814f05ac10e822717dd02962d584a70952028402b84a302b602940bd866707aa1ef434e81f106dd02961f983e910b902862d58057094612a4050815b0c4a0fbc0c9874910b902860528057094612a423780a1048e1b240b886d90daa043408f808b004a1cdc023878706ae05ec43a869e814b02942d5886a814b16ac02b84a3095211bc35580a187aa1a7c0398d5510ea035c087820a80e705ec36883e710b9015e02b809900e616ac05082470eee1aaa050c07301421d9c05085ab00ae07c411384a7095202643de81e30609028602b85ab00e6128c05080dd025a026434640a180ae02642d580a501421a32052c21d044e3014587818b052e0ae2050c4a90946015c0508193014e1c240db40a180ae026425185ab043a089c60284a71d462f8403984a90142046c569807f0592014407687bd17de13bc24485a3014a21a471d80aa814b03b42778057044e087425184a90b46107c0528327015715ec14787210b9218d42c140a590ba02ac1ac82648143056c0508621014a0b4c40c40dd81321a72039c5ab00ae026413f829b03e2129c254805701320a6c3de8c87044e305c1b7873d183d015e25184a7095211cc0b280570cce)) (q (ReplayFast.packedGroup 6 0x63e01683c2831b00b42704185805a14ba0bdc02d0a7105e61a9840e82ef0d4c19d416d86a60d020b5c353067905a61b6817a82c70d9c0bd415386ca05ea0a7c32f02f50536203817a829310040bd414186c205ea03cc07902f501de03b817a82730cc40bd4137869a05ea097c34b02f504464758193105504263e981930f4904163c687b681f719e447140f58fba064c3d640f19246064c42f40e98c8a1f92073c68711e9038e406890c81c31adc0c986ac81af381c62a40c982f6102c0ad40c78a9e31ba03dc13f028236f2039c073008601ec06381930c0e35e425d40738b7201ca03dc07300f6028e2dc804280f703240ad827100e6031c24e80d702ce01ec051817b00d20fd41f080e10d121a5434b85e30bb2039c4ea40e180d2064c49685ef029e0c743e784251246179419284a107f60dd42ec8d17075d028e03d80c902b6035c039819301c2038c49180a30a7e17bc1ff83491cf635ba071c271018e1a242a586970ce231c4071875881c301ec06b8073018e0b8c20280e081c7059c2e340e18326234c46686890a96164c209407b81ae032403980c701c201ec21582e301c6056a051c15b0326248c293853f07de028c2f783ff0d1612f454a407b85c6056c03d80e38326234c2c588c880f7056c0bd83e10302127c20a827103260cdc00b88d31196152c74481ff034201ea070c5a305c615f206bc2e30ea5032603980d718c6128c0d8840b0e9a065c0c984510aae032402182e30326224c46440d780e61d340cb80c7032605ec2dc80430192181c1858deb0b26118430540c980860b8c0c988ca80e7031c0648193077e1a2434b86710c0a17643498c530616152c2c780d701c21c2403985b703261c240bd837103520b2c17180430b3a180c4958df7085e09b462840e18192031c0c983bf0b1e0c2c34486930d2e1764302867101ae05ec34a85e301c2038c0ad40e783160422071c371032606a43f0814d0ed903860bd8193077e0dc408887e101c6010c2c982e508c2008c05f80e1047a036c1ba83fd0c21038e016853900461e2206bcc530c52064c1df837101ae01e43f080e30e121e0420384bf0949038e697877300f20e0424d83d9114a0dcc1a284f306d6008c192863d070e0264291831f005e091a06bcc5303260efc2a5815b04e2035c384862507b631c46ea80e1008601943458ee1064a0e240a5842f094a054c0d440d782b609c40c983bf06e2035c3b984d901a60d7419181050a4607e404c803703de090a06bc37103260fe4192832f0fc20b6425240c9818e03243fd819301d21a2434c8cc50cb21eda064c0c71af20c240c9893119b61f92063c19311ea039c416871d018e1e3c47582990ec1031e0c9882d0e3a1e3c06388ed01c6035c01685c5189a056c06683f70191039e2dc80d681c7038c3c7819311ea05ec06b87df0b7220b2071c19301ae16e438e40d78326010c17188b480f70fec0ad817b00f60fd4034827b004e287450282b705761bfc116875a81ab10140bd40c9832605b418788f4818f0f8c2a680d502f1031606289c301e62742062c0f701fa28c2061cadb151603bc50840ab9b6a0f12017c013005a071c02684f9087e1ef46418de103ca07bc21785b9029602ac64c857f018a32f41a5850507aa00bc704822f046204cc2d68ee702c612ac0ad81bb0342031c09c80c301ea03ec51840c7853e1e5417f40c3938603c44e8402f83ca07bc061802f1a290316016839081870c0c7098991135209244cd40ab8f7a013427c8de1085e00b46228231015612dc23c81ac8157013427c8de10f7a3114641801301560d840178c60815700b40e38cbd1b7618ca050c2cf00af04dc0ad404f973e0a546114013808200b40f980570026028419e4013894e015c622805703e602ac253801306ca013c01b86bb1acd013e253804f094e10543428ccb016f1af4323401380ae07cc020833f018a004c2688c450cf902ae02b8041005a01e401184ff05ba047c2a280731139028603c81f50821015e73c836306ca010401685351bc2135c6658079009e1784630404f896611d423b8479096a06d4061402f8bc2332a016c02f005a013c02b85b90d39015e2dc8057009e16b42ad802d005e06f426a404f81420ca402740898e5608741068a70809f00bc3b58d8b014200ec016802f00ae013c00f83a307520e6c30a8089014f1d5c0e7817b041a11fc23e89ab135a0d5439140a18b72029c050802d01561c6433340ab81561674050802d005e015c385817112a602dc29083bb090d02de050802f02e2254c38580ab00ae16740c240ab814200bc2d780a7014200b42ff801f0ccd029e050802f00ae199412340a1814200b40ad802f04ea02ac12186550b5202dc06b80a7059e032c39580c703460f9407e82bd09d206541528a6a814f02dc050802f0156090c3aa80a7072a032206bc0b7014200bc05580a70eaa0dd4064ce390585031e167819b019502de055802f0142029c016815b04ea187c05b83fb0366032a05bc61f016e056c07382ce8157015c06380ab019216b2055c0c7005a056c050802f01ae132405540d78d9e0b3a065c9e1015a03f452440c9814e0284017875b0cc213240488132818f0284016802f0d3a031c25b802d02b609d405380a1005e015c2d486cf059e0b540718395033a121c39887d512bd031e050802f005a) (q (ReplayFast.packedGroup 6 0xea4052413d89fa07ac09a822b027a15a45d8825b17ad04f65da825b17b103fe11d81d5171d03f607c80f307aa157c2b180fd01fe04d627e823881ff362c12f8bbe81fb167c27e81eb04562ebc12d8bd481e703f409a80ff01f203cc09e855f0ac62a6c54084fd03d608b4533825b14e504f607980f9150a13f40f58a69153a15a412d8a9f045a29da07fc3d500e603f409a83ef027a28e407f8ad509fa07c455f8aef0ad213ac5788211045a15da09ec55f0ac62bb42b1856707aa03f409a8ad109fa07ac116857704ba2b0207ec3d501fa03dc3dd8563146d04d609a8563027a03cc4e3413d8ac6275a09ac9cb01e62762062c2c705a219fc3a78842818703140614125825e05a208ec11d05b60b84465411d805a249c16988d6820313f409240ef85421b92065c42f02ed02b605680ef019604040c4810789ee06d4118410185e202b60568b05026503be0f280ca819b0e7c38f40cb82661ccc3a3809103ee017c37280e50e06078426784db048e1d1c06585bb0b52284c0d48c6516bd032e74485b90e5d02b600482810196040409e4081887a05145af404580f204f2010c073108d007e27a81628013002404d80210a862d1c0228b51004603bc0668b3904b62acc00f80ad00ca371c08380370bb6148c33b8572803f007c04040cd80120332077c00901362d1c12e8b39019b07ac05640818d4a16ea022c09b168e092c126824915662dc44508b38801705c41d487468013026c010854316522db4275800916a205c43a3888309ea0ea4023871f01de15940e98b710bf237e464880131b8605d2004c02116522db4275809b0a862d1c022811d006e293427a8081006204d407781d90bf617540a38c931b2e135c004800b15fa279476b80cd1566082c072414781362d1c0108543006e29340408b2916da13ac01881d90bea31f42fc8259028e0a240e68c9102ae05d620e802116522db427585a3030a09945b9812f0b0e15e425c4157813600842a18b2909d600c40ec85fd0c2637e427d8b70828f07ec174850b0b4614ea09ac11d0042026c01b8b6d008a007c1d28134823b2db4022809b0042047400f83a7026b09142dd4121826e196c0b4411d813600842a1823916de2db42ae8b711002011c0228c930a8a155c2dd822504c903be0108174808b008459484eb0136150c022804704722dbc077816b083a2dcc2d282950b8632b2077c09b0042150c11c8b6f003e03ba022c09b0042150c5948b47006e293427a8e010bf217ec2e085d5008a0e04058c073042101160108b290062026c5a380810a861c7c0bb804b0082107457e89e50526062c76b806902ad008604d8b47008a02c40168021042a07c452680ad07523982058c04503e2011411b8b6f046a29344f280cd15662db405686ef0aba2dc42ab85bb078e069401740ad96da27940a38b66808b2d4402280b1015a08ec44e40b196a2026c5a381e704922ce204dc0b1149a0474594871b026a08b45a8809b0dca06ec2fc825902420a84039877a83c701cc17341bb84362db209ac11d165202c45268b6f0f16047405881bb13ca29340668ab316de17e412c813503c6382469d41e38b461c6c59482a102420ba209acb6f01df010c2d28b72819b033407781348377047405881f5048d047608e82290462227208ec11d016302c45a880450466225a0cfc073108102c6058822b1c06173c28d41759652048614a8b7281632acc0908b51016209440f68b388243362c11586ff0a362dc40f182631671047601682790c7e2dba087c073057102b6056813c808b043c0228203023a1e6c1d481c900f2125c1068b4701f22ab208ecd8b0d9e026a087c175021e067c346410f82ea04840874045823a01140bac19510d501160ba811d021e00b40dd84f70f36011438f820d168a0d545a4410f805a043c10f820d16de06ec5a3411d823a087c106821d16de2d1c6c58a4c823b0474101c68d09aa022c3578202823b0474090c4f7036a05642b3820d16990476399886b075204741aa812085132d1c1538b5c840715841018b570ada2de2140c9bd13c204f407f89e48197032c09e413b8116382a058c0b1027509ee0a2870084e701cc39a409f813e09b615b80e284cb058c0098168848b0354265423f85ae010a11ec375040d03ee020816a81c7038c03988350b2a03ea113c49f00d2053c66340c7886a031a111c14f1bed088601680bf034908663b78042842f08941e842138192132a105c22502d1081e11283cc81db03b4276420181da1d920bcc0ed02f106f6076840c81cb03b407241b381da06f20adc0ed036504f609e815a826b04d40ad413b8276056a0a6c14d02b505260a4815a80f301e40ad40bf817e056a0ffc40902b507e6201815a8237046c0ad4127824e056a098c13102b50496092815a825304a40ad41198232056a095c12b02b5045e08b815a825b04b40ad41238246056a03ac07502b506c60d8815a8047008c0ad406f80de056a06cc0d902b5036e06d815a816b02d40ad40bb8176056a08fc11f02b5044e089815a822b04540ad41cf893235220e1c4490a1d031e18580c6837f11ac30a409788da025a0ddc3b9046106e601686a2836b00b43d94159805a05620d6c02d095d06ae01686ca834f00b437541a582f61b820d0c02d0a79065e01683ca82df00b40b74195805a15020c9c02d0601) (ReplayFast.packedGroup 6 0x2d40dd816f021e027c0c2862b0aa2067a05ac45308ba03a202ec5eb00b9020604a80b5002206cc0878081087902d604a81b3073e394c09140818852043c04086c2811f023c00a817d0e05025600681530022008c0fb80b5029205340878095087a043c65d8b5e812b1d1c1238133012a13d46348e050c46017c397859d0302078438784db1b2e04d404e40b5801a054c008813103ee06dc00681490022049c0988747048e053409085ab0b52025408d8141096e02d408785b118ca1c3c34140b5821a11340cc8486801b004405a800d024e04c412380cd00961a9c065400d816a00340d940cb848e13d406581b8816b02d4091c011087a043a05ac1290246004402580cd016a0e8401b81fd013e077a05ac1290246012c066800d0022080405a81d68253012c1ce842902d5048e00681290402012c094871f099e03340088023048e048c20c81f68253012c0668129001a00441d083930d4e008c0bc84b5006e050c0af82b282872d7c08741298022012c066800d025208041d08037039608242ac84d10a3e05b420a817919d2050c0c3802501be395a063c0110d4e031a094c04b019a004410183a102521c7c70881708407012c066801103af008c12340cd89ea033209dc54b027900362dc800c818f091c0b8804702750036021800d03fe0fec0eb876f027a031c0c241d78ede064a0e3c091027f0154072408b916e064a006c08b00960034008813f02ee134c08782870139022e021876f0116008c021819f0a4e004438f84f5011607d40b78069144a27c40e1c295021d022e00886a7037213d41238171008e022c70581f90242048c0fb8d1905e106e638f80470e5d04860938131048e13d439740d384ee069407a834701a6099c017c2fb01d1004619284f9009a00bc10a801107aa048438f81ff07f6010c08782d702de064c22c8069068e0d7a090c011042a00bc08780d50d0204843de412f833e14fc0c9412180860b5c03dc13d033e0cd40c9401189f2013410a84b3005e10fc37784c70022056c03d8dbd003605f4090814f1c1632340f98125041607bc10b4121842a01ec6de8015002200bc021810f009a13e438f80ed07ea321c11380bd85ae05ba03dc04d002213e40b682150f7a1bbc0ad84c7096600bc02684f9087e071c0f781f3024a05a41058121017a070c2cf81df0a5a325a008c1f3042a1bbc26381b1004613e402684b3087e071c008820b0e3e05b405f88db046204bc1a7807a825f09cc0878dbb062e138c2c6826f0371004610a86ef098e008c27c84b3005e10fc0e380110d7a02d410180a11b22023c243821d024a14b40ef4011842a1bbc0d8802309f2013421f801102d21c7c05f821f0141004610a86ef098e06c401184f9009a12cc0178043021e10fc0e38011044202842ab82ab0b3e36440eb83110b36322c24385a10b2204bc16b816f030a118409e4221804613e40268215096600bc21f81c7047602fc2cf871f0a0231540ef81210b35004610a86ef0362008c27c804d096600bc21f821f014208ec05f859f0e3e14040ef81210021087e25980ea843b013427c871f199a05b210bc24318b6167a10ac5bb005f027c01742118e86038a00cc2c702de03cc2288019027908365fe85a51801080e1218091014107ae1fb83e50ee501ce0398e1c83cf01cc70f41dd80e613120edc0730df10766039861883af01cc28441cd80e619fa0ddc0730e2106e6039827c836b01cc1ee41ab80e61bea014c073005106a60398648834b01cc0eb41a180e632aa0aac07302a900060398000832701cc421418b80e621820c4c0730f610616039882682eb01cc422416f80e61e9a09ec073109503f6039887081e701cc3f940d189ea068202ec05d0e05025e04b83b1032e02fc06880fd03e609c402440d180e6025c1d8809f032e02fc02182b90c1a034426d84cf0f0608ac0fa81c903be0afc61980f907ea009c34883590b4a306a04bc13d012e07bc2cf4097827a025c2808157096601ee22686cd03b6133c079807b02d9055e04f85ba828f0b34012413d827a03f6039809f032e010c15c8247017e09c407e830c827b01cc15c84db099e04f404e8ccd03ea04940b6800d050d04f6039819700460ae426d8c3303ea1c34039809f00860ae40ae814f00d20b5c3d340fd8b4a0a545c640f383e605a205bcae915ca157457340af87ea02b60d98008813f01cc15c809f0b7205ec0b780f301c6088403981b300120fdc1608846813f16e4039809f01fa0ae405782230d060534016822f045206ac0a981b3015902be03982b9032611dc23e817b0d0a05bc04f80fd095202bc05b809c815f05ec079809f095200b411780af03ba06ac0b6813d0d7a333209ec4a902f6027c0c9847708fa1a140b78646813f03f40b7813d0b7206cc189809e827b05ec01680bf0046090a09ac2a9142503f600b81b902de0a1207ccb07162e0a4c5d340f786ea344429b83af008205b200ec1b1099611bc06d83cd0896109a007c01d001e382c0b940f388de354a052c0f901e603f427e822b026a03dc05280ff0abe158c12f8bd481ff288c2b48a2081fb09c407980f901ee0294505855f1412362c12f89f881f303cc07c85670abe158c568813515d903e60798aef0ade15a456a813515e1029607983d507ea085c1f783e501f203f409e859f014a2fc408e80fe814b)))) (q (q (ReplayFast.packedGroup 6 0xfc00586fd11b5005601384a1007e002c1ba83af0076236c00a804100b614c400c83c9051a154c26f8071005d009e250800b11b6005401f80270792132c12084a1007e002c1ba83af0076010402d8019024e00bc07e807186fa005a017c1470e05009e01f86fc802b00fc250801500e2132c358803b0016236c01f84a106ea0ebc00880150a06022400c83f5011a07dc116826d010a009c034802f02dd0236250803f002a132c005807111b60a3435881530109022601f820a810b00ec01f800b09420dd41d780110032030c02e83c902d10176005803f00320e041fa8c0d15162f1c05a8b94802b00ec00588db0a62154a005c03b007e006400a808504e2017402480110016021e72781f680bb00ec0ab8019010a030402e855700b603b202ec085002a00ec05c80c1007e0064043810b0792058c233805c810f021401f812080bb12d402e86b5191d021601f80150b3e0ea401d801904e2012406c809f1c4208ec060865b01da1ca408580a501a9018601f8019015e02b439481ea802b055c259803b018200fc00c8015002e1a940308c5f0b7a08f4038844b088a0fd404e8085015204d4151806901c102160ce85190ea1018604f803b007e00541158239046a010c00c855700c2021416381dd039a02da042c03f013e010c01d8019014a19ec0c18ba317a630940e680850a4a0b5c30081fa80c3155c01d8157002e00541158239017203040448135024e17aa00bc4a1007e05e400c401582ae128401d822b047202e401f8019002e04fc70686dd010e1a9400a806103361ac4046808901ae1ce41fa8168811b1284136806d09020ad2044c03f013e010c00c81730129021e01d8239007e025a00bc157094200ec05c80c1007e006400b84df069e0224265841b0c1e056a00bc157010e106c00b8088810f055c04f803f010e022435286b10d82049a044c4a10076030401f801901be05e2043c157003200ec11c8d030966030401f8015011e0e6435286b10a321ca4076809f007600fc11582390086006439483f5012a09b4013810f00d202f201dc103007e006413a80890076167c04383f50c4e033a043c089007e00ec2cf808d0aae011c01f8019010e08f2046c03f0076006413a80a7019e0f9404682250239029e01d803f0b3e189c044403b8112362c044803f003209d41d4818f007603743938b81041e02341128c66811b00fc0b1403b811200fc00c82750752012401d839b075606b40df80a70a2602341024089813e00fc00c80430112167c13f824305b60fd4359823d03b9022604f8043007e006404483f502f605643a386b3047a05aa0bdc01907ea027c021803f0e5205aa0bcc15b099505ce16381dc82db00fc00882310761021e043820482d70b6c0ee410389fa006206ac03f07022e240ea8bea807f055c06a83fb007e027c04c801900860f5408782d704e2010c0b78193039a181c034862d0205058609b877481030a84040415f854216ca0a9c2a10351053615081de82870a8467740e3855e038a0a0c2a1050504d669980e2824f3a6407140eb854231fa068c52d01c5031e150855881170604071406d857a038a033c2a901c500fe0ab84c90116035400c806700d20fec01f800d07aa0e0433d8557018e01b45b540c782de09c42dc80430aea10b433681610bdd022e04583fb0cf61f1a045c0c702f6006406a82710086148c1fd83d50cf615cc33686370ede022a063c5b90032128401f800d1aba0fec02184c9027e1cec3c8876f039902fe4e78acd06b22b4205ac5070161011626485ba807f00b42dd83d5003203541fd802d008619ec294866d05b618dc0454019813e00640ff85ba8033065c01180bf0282055c25084cb026a13d400c8557034e0d0c37e8011022607da00cc141017e055c2508135072e132c00c8eb7018e3344089834f007e1b34008403f83c207da00cc141017e055c250813509ea034425980450cf6006402b898d02da105401f80110e8e0244075403f84d600fc0934019817e02d4021815701a2128400c80e30cf6050409a84f504e612cc0b98045008205b40a1818f031a01bc0e0414389ea01040b68415072e128425980110e8e0acc1578c09172e0a2c087414182ae050c05f8045094203441d7827306ea155c33d846902822f9a0a1c157062e03460d886a4807f145c08380d1007d05061ef81b4816b00b40bd80b4826b090c1d980b481d702fc0758056808b04c4022872902ae06440d8867b04e60c5c5f38c110ade304a06dc079039101162ab8045032208f4112811302d1011605f8131026a08f406d81b7008904d6098819700f207240088e19001504c60cb80228253004437a4127899a1c1a091c2db008502fe0cb80be824308f42ab40898522041c044410d88da11ec1d740b5816a0ec201fc291007e0d546ef40fd83fa038a06cc9ad135e158c4db40c786a203641e640b58022091a055c00103a2174a04ec65b01d9025660782a517a22f3c2ae8bd28103043c141809c801b003404080c90d0203542dc8043043204ba040c0950102031c006815307aa004405a80ab01fa04340b78d230ca230f40c286890279043604a8011001a054c04080c7016a02ac17d82f301cd03f601082f3105902ae0f481b3166e278c5b08b25015612b205ac0b5019b0084065c0fd0b2a20b205ac2ed012a0204063826907aa) (ReplayFast.packedGroup 6 0x16ea009c001000e01b41168233000604cc0068015005213ac4dd89d313b6086c14a85f90156324419385890b460112003c06d046600542b2802900020034001800509d6052468c80071376086c0ed85f900fa276c12c829504de031c0f1400789d612b401585fb0b9a01dc0358053145500164ec8ae114aa28e43b181aa800701b4006801500521594083822d007a000c6fb810f02ba0a4c14a8b1a800701b4083822d03ee017c02b81e08003005401484eb0aca01b401380010006086c01885fb0b9a001403b804d1439001600a8565004e00140268c18800b0054014856500da000c10d85f90b8213ac0ed80050062009c27a8019011a012c20e804d162a0a4c0aa400380da08cc013804d152d000600a802900da08cc28b80270396004c037807900ea0144275806d0a4628d456f821b03b617e42fd807d000600140418aeb192217540128007052a00045538493028a16142bd8ad6805300542b28107004e00cc5d18e4f16f600a41288abc8053009c019802900a3044c04d40379002038c2d58036806700a400a8565020e04b45978e4f005204b400a81070066094458e4033820e00a40968117155500a600a856500da041c1168029006600340438716807b333c0fb4033802a15940838027006500a600a8565020e009c0148033809a2e8a014c0150aca01b41198107001a052401485570aca2e744f98abf14c200cc35f85d1034100a60368107045a046c0fb82fd165d00560368233020e08b40138015171200345c3803d13d60d640a4802903ee0bf433d8b8e805301b40068b8713d60d6452b8abb0052174c2e58edc807b01b41168015020e009c5c4812d164100560368233002a08b40138a7f007a27040968a48807b01b411680150466009c53f800d14fa0d642f48051145e046c524401580da08cc0838517045a009c018803d00aa0124502807309ea12b400180370bf217ec2d182590b9a01ac00a809f05d2012c032405580da0154039c4eb03b50156036822d001a01fc02a8acd02362d3a02ac07f000601b4116803d001a01541ac80bf0236278202ac06d020e08b40a485e903ee346433d8a0a807b13ac03680a1004e01b411685170026023c275803d159e04b4557403d806201b41198107045a072c08b809117f60a5412780730bea000c002860900aa001c586803d004a05145ef857b02be0712047cbeb022e2b32013c56f012e009c036822d0a2e041c119808f002629f45c3801b09d6029c0f38acd02262d3a053c29517e5023e013806d0466041c116856f0ac6006c0268a85171e282c0d580030f710136083806d045a021a013c56f0ad20134047809717de009c00883d5010e0ef2047c56f012e15a40268bef004e004412383d50036047c05383f1011e0f9c2a2805c814f006c03c404d80360132050c07f03b5013601180278ad2158c02680270dfe04045bc4027803615a42b18097009a0f5401381150d66046407f86c508763074377835b0de60202013c04d0ac615a401381ef0875009e026851d0d8a0f540508027040e04942aa402787ce009a050c1f1025621ca026c0970ade15a41ea83bd17de1acc313824709f20134050801b013e01e204bc01b06aa0f54045c32501b5004e00984f5006d01de35481da80cb1d141498295162101864008036806b13d46c8803b0de5003e10c85b90366032c1fb8009013a05940068097044a1dd4032800f04ee01dc01a8061011612342f380e880c338f4247865d0bce1874030831a80ef032c22e87fa80c30be4082400f801e032c1fb800903ea029a007c277019605941fb8009001a003c04e80970b76029c6fb807700c205fc32e82ed0c3a0c6a053c09d02ca029604b800d044a1dd2045c0a5011609dc00d809505ee114c01740a581460172005c00b025d01ee005807a813f002c38f409d8016080204bc00b0379003e005800e812b002c078408f801603ea046c00b02ed004e00580128117002c088408980161cba042c00b06590206005869e80e3002c0ec406d80160652030c00b0b7d0176005885c80b7002c1bf40578016398a020c00b1cb900fe0058e5e8077002c6fc4037801614ea017c00b0c1500b6005819e804f002c0168123033d006e00583ef07ee2174078819f04ee16e402183ed0221006600582b0802f0f5c074401581de015a005c02f002a002c01f8019004e018425984a100761ca40b48445026e005c01b875b0efe039405280b70cf61ed450e4017805e00540308017007e1a94013803b0e5201040b48137088a112c0e4814f0272049425084b3001600641cb84870036068c33d80a50f762872020c09f0086005401f80190116066c05280c48037005c00c848500b606bc072801b1ba2020201dc03f002a018400b86a5001600ec00c83f50082236c75b8cd10a6e14c40cd81a3088a0d3c3a8805b0546050c034805d05de05ba02dc12701a1010600c83f5002a002c01f83810082141c33d8ba3152e2874058806901a605ba020c01907ea005401f8c21143201a40d2402f804e07d400c8271013e0054005803f01b21d1c71080610942196c01781c7014a19ec5fc402f801600ec01f801906ea1ca407b83af067203b2013c01904e2027c0218015001600ec01f8011025205b4371883b021a043c0a6806105ae01b400b875108a20734176874b0d4900560ab8557002a)) (q (ReplayFast.packedGroup 5 0xec087802500da00a600d8022803f043c0218013003e003c2c081751c6a16ea00fc00700da008a003c0430026007c0368233011213d4087806d0a46160401583d5000e00042b8866d0cea18dc66282d707aa00b40ba8e35004237cc6e081490866315c0c94007801e05d471a84310052001a015c58100da08cc0158001004e003c0ba8e35015900ae16b8295005a29745cf83831731007e3a3810f003e16ea014c27b03662d7a012c2951745007e02180130b0201b411f817500f638d4023800d003200d200ac26f0091004e00f800f0026015c0368043002a08dc0fa800b02de009439683b7027601a45134025800a0fbc00380ac802b004c00f800507de01b400a81ed0f8a09c47238006802b004c01287470a4600a41388547000a0fbc5fd85730cea2d6466284c9002900a6087814d04e2301c5d68b9104c20a2c5f4806717c5009627b81e5020e00ec389401f802601b4011801f000202143a3851103ca1c4a00fc06d00460104600810f003e13dc0f2803b1766094c617401f974e03e41458c331815005600782570041004e0148013002a194c00f83d507ce0fbc0408079006a072200fc043021e0b5c01087e702dd004e01480150cde00fc04c852300260f9c211801f0132148c1f3842300da003471a8175001e07e4327818a803f010c5fd8c230aca30a401d84f5021e38d416b8174802701b4119803f00ae004c633803b044a1a0400f40138e2601640f080630026058200ac0990c8618a42918043002a00a40e7802507aa0f9c045402980861dbc016402589320e3a00ac00507de149c0e74013801a05a2003c09d01490016007802c8007003c09d4001800200a400a806d0466009c0018007004e01b411980150052000400184eb01420944002400380da13ac050856515460a54001400780da08cc00380fd005213ac00a80010142145c02d8e071c9e094412a8959006e298a003c01300520a54003401380da00a42758001014208cc00382930516290c54481450281001e03682330002005401484eb004e079c1288003000a01b41198557018e381c07581f9068616ec04989590b5216ac24340059c9e2992001c06d09d6074c2fd85cd03ce159454b800d152200e4001812d0166272a001c56514a1000600a85650002000c08b812d1572000c0368001005201d403781170a2e072c00280fd004a13ac03680070bee01b417485a300c1001e149828b052a2aa40a28ad8800b000c000802909d604b408b806d046628a40ed807d018d000e0368001001a005401484eb0aca08cc11680030266001400384c900260d642568a3315c617e40ed829504b201f406382e90b46) (q (ReplayFast.packedGroup 4 0x6001800d003604c41f38005021e059402780130aca00043a380bb023e00640fb8343183100160068005003701e4105401388862fea004c00f000500161f38008800704f40b7800d0006001c0db802107d61234454871c80070034009800307de0f9c10984a30009000e0068013000603cc09d801b0086149c33586930d2e314c31d86711a5215cc0c9827103f215140ba8495021d006e2dc8013800603cc4c3802080070034001802107d6115c6e68651187a1a2438e4003830a000c0098071032600341858deb01920022009c1f90039000e006818504e2000c18580a3070a3b02006c02d005e0254003805d08ae002a003c0070145002e137854b05f60c1a003c5a3000b065c0028013000e010c006801f0052010c00380050026003400f8011041a15b45d281c3185900162dd8013000e010c0cb8011001a00140b8802705d616940e18ba0800b07d40118005001e006c005852714361cb4034816e803f20bc61140138432004c0ba802d1c6a00841f5843102de06140a581670f29004e0038043043200b4293841d004a10740ae816f02a2043a003c10f00da001c0088107002601040218581003d00960ba8581021d001e003810e803f010c16b814d02ea10c46638c330421001e021800705ae04ea003c01300da001c00f800d09ea) (ReplayFast.packedGroup 2 0x1c0668001000a115c0014005800200140734001800e0624004800b0002003407a400b800e062422a865101d230f434481088003052400040038016000a006c003002e0032002c0030da60032000c003001e04c4000800302ca00440f980148003001409880010b3e091c0b8811f010d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19674 : (runProg 6 (evenMask 217) (s19674,get4 s19674 0) p19674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s19674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5092 u78 78) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1089 u87 87),Z6821,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2082,(R (R Z7680 u116 116) u122 122),Z2082,Z2082⟩,Z3521⟩,⟨⟨(R u1 Z200 1),(R Z5256 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,(R Z6977 u116 116),Z1299,Z1299⟩,(R u109 Z2325 109),Z3849⟩,⟨⟨Z372,(R (R Z5701 u91 91) u127 127),Z372,Z372⟩,⟨Z1585,(R (R Z7186 u16 16) u122 122),Z1585,Z1585⟩,(R u113 Z2613 113),Z4246⟩,⟨⟨(R u109 Z660 109),Z6298,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1943,(R Z7418 u116 116),Z1943,Z1943⟩,Z2965,(R Z4843 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5125 u78 78) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1112 30),(R Z6875 u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2175,(R Z7834 u116 116),Z2175,Z2175⟩,Z3633⟩,⟨⟨Z261,(R Z5464 u96 96),Z261,Z261⟩,⟨Z1466,(R Z7032 u122 122),Z1466,Z1466⟩,(R u109 Z2357 109),(R Z4004 u91 91)⟩,⟨⟨Z391,(R Z5766 u96 96),Z391,Z391⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7295 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2726 113),(R Z4507 u91 91)⟩,⟨⟨Z756,(R Z6430 u116 116),Z756,Z756⟩,⟨Z1982,Z7475,Z1982,Z1982⟩,(R u109 Z3151 109),(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5149 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,Z6913,Z1144,Z1144⟩,(R u43 Z2224 43),Z3707⟩,⟨⟨Z292,(R Z5603 u90 90),Z292,Z292⟩,⟨(R u30 Z1520 30),(R Z7090 u116 116),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R (R Z2459 u16 16) u64 64),(R Z4116 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z5856 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1781,(R Z7321 u16 16),Z1781,Z1781⟩,(R Z2784 u120 120),(R Z4584 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6719,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2025,Z7574,Z2025,Z2025⟩,Z3327,(R (R Z4980 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5172 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1166 23),Z6943,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u45 Z2306 45),Z3794⟩,⟨⟨(R Z347 u87 87),(R (R Z5652 u90 90) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1537 30),Z7155,(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2515 113),(R Z4168 u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z6056,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1864,(R (R Z7372 u16 16) u116 116),Z1864,Z1864⟩,(R u56 Z2844 56),(R (R Z4741 u76 76) u96 96)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z6767 u16 16),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2056,Z7639,Z2056,Z2056⟩,Z3433,(R (R Z5016 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5096 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),Z6825,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2090,Z7709,Z2090,Z2090⟩,Z3553⟩,⟨⟨(R u65 Z225 65),(R Z5268 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1306 u91 91),(R Z6990 u122 122),(R Z1306 u91 91),(R Z1306 u91 91)⟩,Z2329,Z3868⟩,⟨⟨(R Z379 u16 16),(R Z5712 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1589 23),(R Z7200 u122 122),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R u30 Z679 30),Z6334,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1965,Z7428,Z1965,Z1965⟩,(R Z2972 u60 60),(R Z4861 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5129 u78 78) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,(R Z6885 u16 16),Z1122,Z1122⟩,⟨Z2199,(R Z7840 u122 122),Z2199,Z2199⟩,Z3641⟩,⟨⟨Z268,(R Z5468 u96 96),Z268,Z268⟩,⟨Z1503,(R Z7051 u122 122),Z1503,Z1503⟩,(R u109 Z2363 109),Z4043⟩,⟨⟨Z395,(R (R Z5773 u96 96) u127 127),Z395,Z395⟩,⟨Z1754,(R Z7301 u16 16),Z1754,Z1754⟩,(R u56 Z2749 56),Z4528⟩,⟨⟨Z773,Z6464,Z773,Z773⟩,⟨Z1988,Z7483,Z1988,Z1988⟩,(R u128 Z3186 128),(R (R Z4912 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5155 u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1149 23),(R Z6920 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u107 Z2235 107),Z3716⟩,⟨⟨(R Z298 u78 78),(R (R Z5609 u90 90) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1524 30),Z7104,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u128 Z2481 128),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R u65 Z449 65),Z5984,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1815 107),(R (R Z7327 u16 16) u116 116),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2795 56),(R Z4648 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6727,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2041,Z7608,Z2041,Z2041⟩,Z3352,(R (R Z4985 u76 76) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z5178 u78 78),Z159,Z159⟩,⟨Z1201,Z6956,Z1201,Z1201⟩,(R u45 Z2312 45),Z3813⟩,⟨⟨(R Z351 u87 87),(R (R Z5663 u91 91) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1541 30),Z7160,(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u49 Z2525 49),(R Z4184 u78 78)⟩,⟨⟨(R u43 Z531 43),Z6122,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1885 u108 108),(R Z7379 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u56 Z2852 56),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z6776 u16 16),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2062,(R Z7665 u122 122),Z2062,Z2062⟩,Z3452,(R (R Z5046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z6857,Z1101,Z1101⟩,⟨(R Z2101 u120 120),Z7805,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3602⟩,⟨⟨(R u65 Z232 65),(R (R Z5276 u96 96) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z7019,Z1316,Z1316⟩,(R u45 Z2333 45),Z3881⟩,⟨⟨Z383,(R Z5753 u96 96),Z383,Z383⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),(R Z7236 u122 122),(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,(R u113 Z2708 113),(R (R Z4474 u91 91) u96 96)⟩,⟨⟨(R Z746 u16 16),Z6372,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1969,(R Z7432 u122 122),Z1969,Z1969⟩,Z3105,(R (R Z4867 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5136 u78 78) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z6893,Z1128,Z1128⟩,(R (R Z2205 u108 108) u122 122),Z3671⟩,⟨⟨Z272,Z5483,Z272,Z272⟩,⟨Z1507,(R Z7060 u16 16),Z1507,Z1507⟩,(R u45 (R u43 Z2395 43) 45),(R Z4056 u76 76)⟩,⟨⟨Z399,(R (R Z5782 u96 96) u127 127),Z399,Z399⟩,⟨Z1769,(R (R Z7305 u16 16) u122 122),Z1769,Z1769⟩,Z2770,(R Z4556 u96 96)⟩,⟨⟨Z812,(R Z6476 u116 116),Z812,Z812⟩,⟨Z1992,(R Z7558 u116 116),Z1992,Z1992⟩,(R Z3234 u64 64),(R (R Z4916 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5159 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1154 23),(R Z6929 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u43 Z2244 43),Z3758⟩,⟨⟨Z309,(R (R Z5615 u90 90) u96 96),Z309,Z309⟩,⟨(R u30 Z1529 30),(R Z7113 u116 116),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u113 Z2507 113),(R Z4146 u78 78)⟩,⟨⟨Z475,(R Z6038 u16 16),Z475,Z475⟩,⟨(R u107 Z1828 107),(R Z7337 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2834 u120 120) u127 127),(R Z4672 u127 127)⟩,⟨⟨(R Z904 u20 20),Z6740,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2047,Z7619,Z2047,Z2047⟩,Z3373,(R (R Z4991 u76 76) u91 91)⟩⟩,⟨⟨⟨Z174,(R (R Z5186 u78 78) u127 127),Z174,Z174⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6965,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R u109 Z2316 109),Z3829⟩,⟨⟨Z356,(R (R Z5667 u91 91) u96 96),Z356,Z356⟩,⟨Z1576,Z7167,Z1576,Z1576⟩,(R u49 Z2531 49),(R Z4208 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6242 u16 16),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1890,(R Z7385 u16 16),Z1890,Z1890⟩,(R (R u56 Z2861 56) u64 64),(R Z4762 u78 78)⟩,⟨⟨(R u84 Z1027 84),Z6789,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u56 Z2066 56),Z7670,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3465,(R (R Z5061 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5119 u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1106 30),(R Z6869 u116 116),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7820,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3617⟩,⟨⟨Z247,(R (R Z5433 u90 90) u96 96),Z247,Z247⟩,⟨Z1327,(R Z7025 u122 122),Z1327,Z1327⟩,(R u45 Z2337 45),Z3885⟩,⟨⟨Z387,(R (R Z5760 u96 96) u127 127),Z387,Z387⟩,⟨(R u30 Z1627 30),(R Z7288 u122 122),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2718 113),(R Z4488 u91 91)⟩,⟨⟨Z751,Z6418,Z751,Z751⟩,⟨Z1976,(R Z7469 u116 116),Z1976,Z1976⟩,(R u109 Z3137 109),Z4889⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5143 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z6898,Z1137,Z1137⟩,(R u43 Z2217 43),Z3682⟩,⟨⟨Z283,(R (R Z5593 u90 90) u91 91),Z283,Z283⟩,⟨(R Z1514 u94 94),(R Z7065 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2435,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z403,Z5791,Z403,Z403⟩,⟨Z1775,(R Z7314 u16 16),Z1775,Z1775⟩,Z2780,(R Z4568 u96 96)⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z6606,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2017,Z7570,Z2017,Z2017⟩,(R u128 (R u124 Z3302 124) 128),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5165 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),Z6939,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u43 Z2251 43),Z3762⟩,⟨⟨Z333,(R Z5638 u90 90),Z333,Z333⟩,⟨(R u30 Z1533 30),(R Z7126 u122 122),(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u113 Z2511 113),(R Z4156 u78 78)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z6046,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1853,(R (R Z7341 u16 16) u122 122),Z1853,Z1853⟩,(R (R (R Z2838 u87 87) u120 120) u127 127),Z4704⟩,⟨⟨Z908,Z6745,Z908,Z908⟩,⟨(R u56 Z2052 56),Z7627,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3395,(R (R Z5012 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5237 u90 90) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1239 84),(R Z6969 u122 122),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2321 109),Z3842⟩,⟨⟨Z363,(R Z5685 u91 91),Z363,Z363⟩,⟨(R u23 Z1580 23),(R Z7177 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2558 113),Z4228⟩,⟨⟨(R u45 Z622 45),(R Z6270 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1925 109),(R Z7392 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2893,(R Z4774 u96 96)⟩,⟨⟨Z1042,Z6806,Z1042,Z1042⟩,⟨Z2076,Z7675,Z2076,Z2076⟩,Z3493,(R Z5068 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5093 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1090 u87 87),Z6822,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2084,Z7682,Z2084,Z2084⟩,Z3536⟩,⟨⟨(R u1 Z201 1),(R (R Z5257 u91 91) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1301 u90 90) u91 91),Z6978,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨Z376,(R (R Z5707 u91 91) u127 127),Z376,Z376⟩,⟨(R u23 Z1586 23),Z7190,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2614 113),Z4247⟩,⟨⟨(R u109 Z663 109),Z6300,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1956,Z7419,Z1956,Z1956⟩,(R Z2968 u60 60),(R Z4847 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5126 u78 78) u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1113 30),Z6878,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2176,(R (R Z7835 u116 116) u122 122),Z2176,Z2176⟩,Z3635⟩,⟨⟨Z262,(R Z5465 u96 96),Z262,Z262⟩,⟨(R u30 Z1467 30),(R Z7034 u122 122),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2358 109),(R Z4012 u96 96)⟩,⟨⟨Z392,(R (R Z5767 u96 96) u127 127),Z392,Z392⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7296 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2734,(R Z4508 u91 91)⟩,⟨⟨Z758,Z6434,Z758,Z758⟩,⟨Z1985,Z7476,Z1985,Z1985⟩,Z3158,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5150 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u94 94),(R Z6915 u122 122),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u43 Z2225 43),Z3708⟩,⟨⟨(R Z294 u78 78),(R Z5606 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1521 30),Z7095,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4120 u76 76) u127 127)⟩,⟨⟨(R u65 Z437 65),(R Z5966 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1782,(R Z7324 u16 16),Z1782,Z1782⟩,Z2785,(R (R Z4588 u96 96) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6723,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2026,Z7575,Z2026,Z2026⟩,Z3328,(R (R (R Z4981 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5173 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),Z6951,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 Z2309 45),Z3799⟩,⟨⟨Z348,(R (R Z5653 u91 91) u96 96),Z348,Z348⟩,⟨(R u30 Z1538 30),(R Z7156 u122 122),(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2516 113),(R Z4170 u78 78)⟩,⟨⟨Z512,Z6086,Z512,Z512⟩,⟨Z1867,(R Z7373 u16 16),Z1867,Z1867⟩,(R u56 Z2846 56),(R Z4745 u76 76)⟩,⟨⟨(R u84 Z1016 84),(R Z6771 u16 16),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u56 Z2057 56),(R Z7641 u122 122),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3434,(R (R Z5019 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5097 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z6826,Z1095,Z1095⟩,⟨Z2093,(R (R Z7725 u116 116) u122 122),Z2093,Z2093⟩,Z3572⟩,⟨⟨(R u65 Z226 65),(R Z5269 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1312 30),Z7010,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u45 Z2330 45),Z3874⟩,⟨⟨Z380,(R Z5715 u96 96),Z380,Z380⟩,⟨(R u23 Z1590 23),Z7215,(R u23 Z1590 23),(R u23 Z1590 23)⟩,Z2681,(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R u30 Z688 30),Z6336,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1966,(R Z7429 u116 116),Z1966,Z1966⟩,(R u43 Z3011 43),(R Z4862 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5130 u78 78) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z6887,Z1124,Z1124⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z7843 u116 116),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,Z3652⟩,⟨⟨Z269,(R Z5471 u96 96),Z269,Z269⟩,⟨Z1504,(R Z7053 u16 16),Z1504,Z1504⟩,(R u45 (R u43 Z2383 43) 45),Z4044⟩,⟨⟨Z396,(R Z5774 u96 96),Z396,Z396⟩,⟨Z1755,(R (R Z7302 u16 16) u116 116),Z1755,Z1755⟩,(R u56 Z2750 56),Z4532⟩,⟨⟨Z774,Z6466,Z774,Z774⟩,⟨Z1989,(R Z7499 u122 122),Z1989,Z1989⟩,(R u128 Z3198 128),(R (R Z4913 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1151 23),(R Z6925 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u107 Z2239 107),Z3722⟩,⟨⟨(R Z299 u78 78),(R (R Z5610 u90 90) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1525 30),Z7110,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R Z2483 u108 108),(R (R Z4140 u78 78) u90 90)⟩,⟨⟨Z459,Z6006,Z459,Z459⟩,⟨(R u107 Z1818 107),(R Z7328 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u56 (R u23 Z2796 23) 56),Z4652⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6728,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2043,Z7612,Z2043,Z2043⟩,Z3353,(R (R Z4986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5181 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6959,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R u109 Z2313 109),Z3823⟩,⟨⟨(R Z352 u87 87),(R (R Z5664 u91 91) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1544 30),(R Z7161 u122 122),(R u30 Z1544 30),(R u30 Z1544 30)⟩,(R u49 Z2526 49),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨(R u107 Z551 107),Z6174,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z7380 u16 16),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,(R u56 Z2853 56),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R u84 Z1021 84),Z6781,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u56 Z2063 56),Z7667,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3460,(R (R Z5056 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5116 u78 78) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z6863,Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7809 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3613⟩,⟨⟨(R u65 Z237 65),Z5277,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1324 30),(R Z7022 u116 116),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2334 45),Z3882⟩,⟨⟨Z384,(R Z5754 u96 96),Z384,Z384⟩,⟨(R (R (R (R Z1620 u87 87) u91 91) u96 96) u127 127),(R Z7246 u122 122),(R (R (R (R Z1620 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1620 u87 87) u91 91) u96 96) u127 127)⟩,(R u113 Z2712 113),(R (R Z4476 u91 91) u96 96)⟩,⟨⟨(R Z747 u16 16),Z6402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1970,(R Z7442 u122 122),Z1970,Z1970⟩,(R u45 Z3108 45),Z4876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5137 u78 78) u91 91) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z6894,Z1131,Z1131⟩,(R u43 Z2212 43),Z3672⟩,⟨⟨Z273,(R (R Z5587 u90 90) u91 91),Z273,Z273⟩,⟨Z1509,(R Z7062 u16 16),Z1509,Z1509⟩,(R u109 (R u107 Z2409 107) 109),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z400,(R (R Z5788 u96 96) u127 127),Z400,Z400⟩,⟨Z1770,(R Z7307 u16 16),Z1770,Z1770⟩,Z2777,(R Z4560 u96 96)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z6478,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1993,(R (R Z7559 u116 116) u122 122),Z1993,Z1993⟩,(R Z3235 u64 64),(R (R (R Z4920 u76 76) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5160 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1155 23),(R (R Z6930 u16 16) u122 122),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u43 Z2246 43),Z3759⟩,⟨⟨(R u23 Z310 23),(R (R (R Z5616 u90 90) u96 96) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u30 Z1530 30),Z7114,(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2508 113),(R Z4148 u78 78)⟩,⟨⟨Z478,(R Z6040 u16 16),Z478,Z478⟩,⟨Z1837,(R (R Z7338 u16 16) u116 116),Z1837,Z1837⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),Z4676⟩,⟨⟨(R Z905 u20 20),Z6741,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z2048,Z7620,Z2048,Z2048⟩,Z3375,(R (R (R Z4992 u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5192 u78 78) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u56 Z1216 56),(R Z6966 u116 116),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u109 Z2317 109),Z3830⟩,⟨⟨Z357,(R (R Z5670 u91 91) u96 96),Z357,Z357⟩,⟨(R u23 Z1577 23),(R Z7173 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2532 49),(R Z4214 u96 96)⟩,⟨⟨(R Z589 u28 28),(R Z6246 u16 16),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u45 Z1892 45),(R (R Z7386 u16 16) u122 122),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2864 56) u64 64),(R Z4763 u78 78)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z6790,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2067,(R Z7671 u122 122),Z2067,Z2067⟩,Z3467,(R (R Z5063 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5120 u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z6870,Z1107,Z1107⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7821 u122 122),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3618⟩,⟨⟨Z255,(R Z5441 u90 90),Z255,Z255⟩,⟨Z1371,(R Z7027 u116 116),Z1371,Z1371⟩,(R u45 Z2338 45),Z3886⟩,⟨⟨Z388,(R Z5761 u96 96),Z388,Z388⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7290 u122 122),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2719 113),(R Z4492 u91 91)⟩,⟨⟨Z752,Z6420,Z752,Z752⟩,⟨Z1979,Z7470,Z1979,Z1979⟩,(R u109 Z3139 109),Z4892⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5146 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z6901 u16 16),Z1140,Z1140⟩,(R u43 Z2221 43),Z3684⟩,⟨⟨Z285,(R (R Z5596 u90 90) u91 91),Z285,Z285⟩,⟨(R Z1515 u94 94),Z7070,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R Z2456 u64 64),(R Z4088 u76 76)⟩,⟨⟨Z404,(R Z5795 u127 127),Z404,Z404⟩,⟨Z1778,(R Z7316 u16 16),Z1778,Z1778⟩,(R Z2781 u120 120),(R Z4570 u96 96)⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z6713,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z2020,Z7571,Z2020,Z2020⟩,(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R (R Z4953 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5166 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1160 23),Z6940,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2299 45),Z3763⟩,⟨⟨Z335,(R Z5641 u90 90),Z335,Z335⟩,⟨(R u30 Z1534 30),Z7146,(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2512 113),(R Z4160 u78 78)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6050,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1856,(R Z7345 u16 16),Z1856,Z1856⟩,(R (R Z2839 u87 87) u127 127),(R Z4708 u127 127)⟩,⟨⟨(R u84 Z921 84),(R Z6746 u122 122),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2053,(R Z7630 u122 122),Z2053,Z2053⟩,Z3399,(R (R Z5013 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5241 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6974,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u109 Z2322 109),Z3843⟩,⟨⟨Z365,(R Z5691 u91 91),Z365,Z365⟩,⟨(R u23 Z1581 23),(R Z7181 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u49 Z2576 49),Z4232⟩,⟨⟨(R u45 Z634 45),(R Z6272 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1930 109),Z7405,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2902 49),(R Z4803 u96 96)⟩,⟨⟨Z1067,Z6811,Z1067,Z1067⟩,⟨Z2077,(R Z7676 u122 122),Z2077,Z2077⟩,Z3495,(R (R Z5072 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5094 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1091 u87 87),Z6823,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2086,(R Z7683 u122 122),Z2086,Z2086⟩,Z3540⟩,⟨⟨(R u1 Z206 1),(R Z5258 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1302 u90 90) u91 91),Z6979,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u109 Z2327 109),Z3861⟩,⟨⟨(R Z377 u16 16),(R Z5708 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1587 23),Z7191,(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R (R Z2626 u116 116) u123 123),Z4248⟩,⟨⟨(R u109 Z664 109),Z6302,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1959,Z7420,Z1959,Z1959⟩,(R Z2970 u60 60),(R Z4859 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5127 u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z6879 u122 122),Z1114,Z1114⟩,⟨Z2177,Z7837,Z2177,Z2177⟩,Z3637⟩,⟨⟨Z263,(R Z5466 u96 96),Z263,Z263⟩,⟨(R u30 Z1468 30),(R Z7037 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2360 109),Z4032⟩,⟨⟨Z393,(R Z5769 u96 96),Z393,Z393⟩,⟨Z1731,(R Z7299 u16 16),Z1731,Z1731⟩,(R u56 Z2736 56),(R (R Z4512 u91 91) u127 127)⟩,⟨⟨Z764,Z6438,Z764,Z764⟩,⟨Z1986,(R Z7479 u116 116),Z1986,Z1986⟩,(R u30 Z3176 30),(R (R (R Z4909 u76 76) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5151 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u94 94),(R Z6917 u16 16),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u107 Z2232 107),Z3712⟩,⟨⟨(R Z295 u78 78),(R (R Z5607 u90 90) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1522 30),Z7101,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u128 Z2475 128),(R Z4122 u78 78)⟩,⟨⟨(R u65 Z440 65),Z5978,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1784,(R Z7325 u16 16),Z1784,Z1784⟩,(R Z2786 u120 120),Z4632⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6725,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2032,(R Z7576 u122 122),Z2032,Z2032⟩,Z3337,(R (R Z4983 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5176 u78 78),Z141,Z141⟩,⟨(R u23 Z1170 23),Z6953,(R u23 Z1170 23),(R u23 Z1170 23)⟩,(R u45 Z2310 45),Z3800⟩,⟨⟨(R Z349 u87 87),(R Z5658 u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1539 30),(R Z7158 u116 116),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R u113 Z2517 113),(R Z4172 u78 78)⟩,⟨⟨(R u43 Z519 43),Z6092,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1876,(R Z7374 u16 16),Z1876,Z1876⟩,(R u56 Z2847 56),(R Z4749 u76 76)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6773 u16 16),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u56 Z2059 56),Z7663,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3436,(R (R (R Z5020 u76 76) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5100 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1097 30),Z6833,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z2099 u120 120),(R Z7803 u116 116),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3579⟩,⟨⟨(R u65 Z227 65),(R Z5272 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1313 30),Z7016,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u45 Z2331 45),Z3875⟩,⟨⟨Z381,(R (R Z5716 u96 96) u127 127),Z381,Z381⟩,⟨Z1591,Z7232,Z1591,Z1591⟩,(R u49 Z2688 49),(R Z4464 u90 90)⟩,⟨⟨(R Z693 u16 16),Z6340,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1967,Z7430,Z1967,Z1967⟩,(R u43 Z3016 43),(R Z4863 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5132 u78 78) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z6888,Z1125,Z1125⟩,⟨(R Z2203 u108 108),(R (R Z7844 u116 116) u122 122),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3653⟩,⟨⟨Z270,(R (R Z5472 u96 96) u127 127),Z270,Z270⟩,⟨Z1505,(R Z7055 u16 16),Z1505,Z1505⟩,(R u45 (R u43 Z2393 43) 45),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨Z397,(R (R Z5778 u96 96) u127 127),Z397,Z397⟩,⟨Z1756,(R Z7303 u16 16),Z1756,Z1756⟩,Z2759,Z4536⟩,⟨⟨Z775,Z6470,Z775,Z775⟩,⟨Z1990,(R Z7510 u122 122),Z1990,Z1990⟩,(R (R Z3209 u94 94) u122 122),(R (R Z4914 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5157 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1152 23),(R Z6926 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R (R (R u107 Z2241 107) u108 108) u123 123),Z3735⟩,⟨⟨Z300,(R (R Z5611 u90 90) u96 96),Z300,Z300⟩,⟨(R u30 Z1526 30),Z7111,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u49 Z2505 49),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨Z471,Z6008,Z471,Z471⟩,⟨(R u107 Z1819 107),(R Z7329 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 (R u23 Z2797 23) 56),Z4656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6732 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2044,(R Z7613 u116 116),Z2044,Z2044⟩,Z3357,(R (R Z4989 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5182 u78 78) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1209 23),Z6963,(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u109 Z2314 109),Z3826⟩,⟨⟨Z353,(R (R Z5665 u91 91) u96 96),Z353,Z353⟩,⟨Z1572,(R Z7163 u116 116),Z1572,Z1572⟩,(R u49 Z2529 49),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u107 Z556 107),Z6182,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1888 u108 108) u116 116),(R (R Z7383 u16 16) u116 116),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,(R u56 Z2856 56),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z6782,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2064,(R Z7668 u116 116),Z2064,Z2064⟩,Z3462,(R Z5058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1103 30),Z6865,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7812,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3614⟩,⟨⟨(R u65 Z239 65),(R Z5312 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1325 30),Z7023,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2335 45),Z3883⟩,⟨⟨Z385,(R Z5756 u96 96),Z385,Z385⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),Z7280,(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,(R u113 Z2713 113),(R Z4480 u91 91)⟩,⟨⟨(R Z748 u16 16),Z6404,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1972,Z7462,Z1972,Z1972⟩,(R u45 Z3119 45),Z4878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5138 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,Z6895,Z1133,Z1133⟩,(R u43 Z2213 43),Z3675⟩,⟨⟨Z276,(R (R (R Z5588 u90 90) u91 91) u96 96),Z276,Z276⟩,⟨Z1510,(R (R Z7063 u16 16) u116 116),Z1510,Z1510⟩,(R u109 (R u107 Z2419 107) 109),(R Z4080 u76 76)⟩,⟨⟨Z401,Z5789,Z401,Z401⟩,⟨Z1772,(R Z7308 u16 16),Z1772,Z1772⟩,Z2778,(R Z4564 u96 96)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z6480,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1994,Z7561,Z1994,Z1994⟩,(R Z3236 u64 64),(R (R Z4924 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5163 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1156 23),Z6933,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u43 Z2247 43),Z3760⟩,⟨⟨(R u23 Z320 23),(R Z5626 u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1531 30),Z7115,(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u113 Z2509 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z484,Z6042,Z484,Z484⟩,⟨Z1849,(R Z7339 u16 16),Z1849,Z1849⟩,(R (R Z2836 u87 87) u120 120),Z4688⟩,⟨⟨(R Z906 u20 20),Z6742,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2049,(R Z7623 u116 116),Z2049,Z2049⟩,Z3378,(R (R Z5000 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5212 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u56 Z1217 56),Z6967,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2319 109),Z3831⟩,⟨⟨Z359,(R (R (R Z5671 u91 91) u96 96) u127 127),Z359,Z359⟩,⟨Z1578,(R Z7174 u16 16),Z1578,Z1578⟩,(R u113 Z2554 113),(R Z4216 u96 96)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z6248 u16 16),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u109 Z1918 109),(R (R Z7388 u16 16) u116 116),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u56 Z2865 56) u64 64),(R Z4766 u78 78)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z6791 u122 122),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u56 Z2068 56),(R Z7673 u116 116),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3488,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5121 u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1109 30),Z6871,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2155,Z7827,Z2155,Z2155⟩,Z3619⟩,⟨⟨Z256,(R (R Z5444 u91 91) u96 96),Z256,Z256⟩,⟨(R Z1383 u28 28),(R Z7028 u116 116),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2339 45),(R Z3976 u76 76)⟩,⟨⟨Z389,(R Z5762 u96 96),Z389,Z389⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7293 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2720 113),(R Z4496 u91 91)⟩,⟨⟨Z753,Z6422,Z753,Z753⟩,⟨Z1980,Z7471,Z1980,Z1980⟩,(R u109 Z3141 109),(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5147 u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u94 94),Z6904,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u43 Z2222 43),Z3686⟩,⟨⟨Z286,(R (R (R Z5597 u90 90) u91 91) u127 127),Z286,Z286⟩,⟨(R Z1516 u94 94),Z7076,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R Z2457 u16 16),(R Z4096 u76 76)⟩,⟨⟨Z405,Z5818,Z405,Z405⟩,⟨Z1779,(R Z7317 u16 16),Z1779,Z1779⟩,(R Z2782 u120 120),(R Z4572 u96 96)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z6715 u16 16),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z2021,Z7572,Z2021,Z2021⟩,Z3317,(R (R Z4956 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5167 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1161 23),(R Z6941 u116 116),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 Z2300 45),Z3764⟩,⟨⟨Z341,(R (R Z5642 u90 90) u127 127),Z341,Z341⟩,⟨(R u30 Z1535 30),Z7149,(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R u113 Z2513 113),(R Z4164 u78 78)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z6052,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1858,(R Z7347 u16 16),Z1858,Z1858⟩,(R u56 Z2841 56),(R Z4732 u127 127)⟩,⟨⟨(R u84 Z922 84),Z6757,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2054,Z7635,Z2054,Z2054⟩,Z3417,(R (R Z5014 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5247 u91 91),Z194,Z194⟩,⟨Z1255,Z6975,Z1255,Z1255⟩,(R u109 Z2323 109),Z3845⟩,⟨⟨Z366,(R Z5696 u91 91),Z366,Z366⟩,⟨Z1582,(R Z7182 u16 16),Z1582,Z1582⟩,(R u49 Z2579 49),Z4236⟩,⟨⟨(R u109 Z657 109),(R (R Z6274 u16 16) u116 116),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1931 109),Z7411,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2937 113),(R (R Z4828 u90 90) u96 96)⟩,⟨⟨Z1076,Z6812,Z1076,Z1076⟩,⟨Z2079,(R Z7678 u116 116),Z2079,Z2079⟩,Z3496,(R (R Z5089 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5095 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R Z6824 u116 116),Z1093,Z1093⟩,⟨Z2088,(R Z7685 u122 122),Z2088,Z2088⟩,Z3543⟩,⟨⟨(R u65 Z221 65),(R Z5267 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6980 u122 122),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u109 Z2328 109),Z3866⟩,⟨⟨(R Z378 u16 16),(R Z5710 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1588,(R Z7197 u116 116),Z1588,Z1588⟩,(R u56 Z2640 56),(R Z4252 u127 127)⟩,⟨⟨(R Z665 u78 78),Z6304,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1964,Z7427,Z1964,Z1964⟩,Z2971,(R Z4860 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5128 u78 78) u91 91) u96 96),Z35,Z35⟩,⟨(R u30 Z1115 30),(R Z6881 u122 122),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2178,(R Z7838 u122 122),Z2178,Z2178⟩,Z3639⟩,⟨⟨Z267,(R Z5467 u96 96),Z267,Z267⟩,⟨(R u30 Z1471 30),Z7047,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u109 Z2361 109),Z4041⟩,⟨⟨Z394,(R Z5772 u96 96),Z394,Z394⟩,⟨Z1742,(R Z7300 u16 16),Z1742,Z1742⟩,(R u56 Z2748 56),Z4524⟩,⟨⟨Z772,(R Z6442 u122 122),Z772,Z772⟩,⟨Z1987,(R (R Z7481 u116 116) u122 122),Z1987,Z1987⟩,(R Z3179 u64 64),(R (R (R Z4911 u76 76) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5152 u78 78) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u94 94),(R Z6919 u16 16),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u107 Z2234 107),Z3715⟩,⟨⟨(R Z297 u78 78),(R (R Z5608 u90 90) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1523 30),(R Z7102 u116 116),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u128 Z2477 128),(R Z4124 u78 78)⟩,⟨⟨(R u65 Z446 65),Z5982,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u43 Z1789 43),(R Z7326 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2787,Z4644⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6726 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2038,Z7606,Z2038,Z2038⟩,Z3339,(R (R Z4984 u76 76) u90 90)⟩⟩,⟨⟨⟨Z148,(R (R Z5177 u78 78) u127 127),Z148,Z148⟩,⟨(R u23 Z1172 23),(R Z6954 u116 116),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u45 Z2311 45),Z3810⟩,⟨⟨(R Z350 u87 87),(R (R Z5662 u91 91) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1540 30),Z7159,(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R u113 Z2521 113),(R Z4182 u78 78)⟩,⟨⟨(R u43 Z522 43),Z6118,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z7377 u16 16),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,(R u56 Z2850 56),(R Z4753 u78 78)⟩,⟨⟨(R u84 Z1018 84),(R Z6775 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u56 Z2061 56),Z7664,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3439,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5101 u78 78) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1100 30),(R Z6837 u122 122),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z2100 u120 120),Z7804,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3601⟩,⟨⟨(R u65 Z231 65),(R Z5275 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1314 30),Z7018,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u45 Z2332 45),Z3880⟩,⟨⟨Z382,(R Z5746 u127 127),Z382,Z382⟩,⟨(R u23 Z1592 23),Z7234,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2692 49),(R Z4472 u91 91)⟩,⟨⟨Z724,Z6350,Z724,Z724⟩,⟨Z1968,Z7431,Z1968,Z1968⟩,(R u43 Z3018 43),(R Z4866 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5133 u78 78) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z6889,Z1127,Z1127⟩,⟨(R (R Z2204 u108 108) u122 122),(R (R Z7846 u116 116) u122 122),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,Z3654⟩,⟨⟨Z271,Z5482,Z271,Z271⟩,⟨Z1506,(R Z7056 u16 16),Z1506,Z1506⟩,(R u45 (R u43 Z2394 43) 45),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z398,(R Z5781 u96 96),Z398,Z398⟩,⟨Z1768,(R Z7304 u16 16),Z1768,Z1768⟩,Z2769,(R Z4552 u127 127)⟩,⟨⟨Z776,(R Z6474 u116 116),Z776,Z776⟩,⟨Z1991,(R Z7557 u116 116),Z1991,Z1991⟩,(R Z3232 u64 64),(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5158 u78 78),Z87,Z87⟩,⟨(R u23 Z1153 23),(R Z6928 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u43 Z2243 43),Z3756⟩,⟨⟨(R u23 Z308 23),(R (R Z5612 u90 90) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u30 Z1527 30),Z7112,(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u113 Z2506 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨Z472,Z6034,Z472,Z472⟩,⟨(R u107 Z1827 107),(R Z7336 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u23 Z2807 23),Z4668⟩,⟨⟨Z883,Z6736,Z883,Z883⟩,⟨Z2046,(R Z7618 u116 116),Z2046,Z2046⟩,Z3359,(R (R (R Z4990 u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5185 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6964,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,(R u109 Z2315 109),Z3827⟩,⟨⟨Z354,(R (R Z5666 u91 91) u96 96),Z354,Z354⟩,⟨(R u23 Z1574 23),(R Z7164 u116 116),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u49 Z2530 49),(R Z4206 u91 91)⟩,⟨⟨(R Z587 u16 16),(R Z6234 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z7384 u16 16),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,(R u56 Z2859 56),(R Z4760 u78 78)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z6787,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u56 Z2065 56),Z7669,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3464,(R (R Z5060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5118 u78 78) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1104 30),(R Z6867 u122 122),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7819,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3616⟩,⟨⟨Z244,(R Z5432 u90 90),Z244,Z244⟩,⟨(R u30 Z1326 30),Z7024,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u45 Z2336 45),Z3884⟩,⟨⟨Z386,(R Z5759 u96 96),Z386,Z386⟩,⟨(R (R (R (R Z1623 u87 87) u91 91) u96 96) u127 127),(R (R Z7285 u116 116) u122 122),(R (R (R (R Z1623 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1623 u87 87) u91 91) u96 96) u127 127)⟩,(R u113 Z2714 113),(R Z4484 u91 91)⟩,⟨⟨(R Z749 u16 16),Z6406,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1975,Z7465,Z1975,Z1975⟩,(R u45 Z3121 45),Z4884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5141 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,(R Z6896 u116 116),Z1134,Z1134⟩,(R u43 Z2214 43),Z3680⟩,⟨⟨Z277,(R (R Z5592 u90 90) u91 91),Z277,Z277⟩,⟨(R Z1513 u94 94),(R Z7064 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z402,Z5790,Z402,Z402⟩,⟨Z1774,(R Z7312 u16 16),Z1774,Z1774⟩,Z2779,(R Z4566 u96 96)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z6482,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1995,(R Z7564 u122 122),Z1995,Z1995⟩,Z3237,(R (R Z4927 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5164 u78 78) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1157 23),Z6934,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u43 Z2249 43),Z3761⟩,⟨⟨Z330,(R Z5636 u90 90),Z330,Z330⟩,⟨(R u30 Z1532 30),Z7122,(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2510 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z485,Z6044,Z485,Z485⟩,⟨Z1850,(R Z7340 u16 16),Z1850,Z1850⟩,(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z4692 u127 127)⟩,⟨⟨(R Z907 u20 20),(R Z6743 u116 116),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2051,(R Z7624 u116 116),Z2051,Z2051⟩,Z3392,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5235 u90 90) u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u56 Z1221 56),Z6968,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u109 Z2320 109),Z3832⟩,⟨⟨Z360,(R Z5678 u91 91),Z360,Z360⟩,⟨Z1579,(R Z7176 u16 16),Z1579,Z1579⟩,(R u113 Z2555 113),Z4224⟩,⟨⟨Z618,(R Z6266 u16 16),Z618,Z618⟩,⟨(R u109 Z1924 109),(R (R Z7389 u16 16) u116 116),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u56 Z2866 56) u64 64),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z6800,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u56 Z2069 56),Z7674,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3491,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5122 u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1110 30),(R Z6872 u122 122),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2169,(R Z7833 u116 116),Z2169,Z2169⟩,Z3620⟩,⟨⟨Z257,Z5459,Z257,Z257⟩,⟨(R Z1385 u28 28),Z7031,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2356 109),(R Z3980 u78 78)⟩,⟨⟨Z390,(R Z5763 u96 96),Z390,Z390⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7294 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2725 113),(R Z4505 u91 91)⟩,⟨⟨Z755,Z6426,Z755,Z755⟩,⟨Z1981,(R Z7474 u116 116),Z1981,Z1981⟩,(R u109 Z3150 109),(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5148 u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u94 94),Z6905,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2223 43),Z3688⟩,⟨⟨Z289,(R (R Z5598 u90 90) u96 96),Z289,Z289⟩,⟨(R Z1517 u94 94),Z7079,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2458 u16 16) u64 64),(R Z4104 u76 76)⟩,⟨⟨Z406,(R Z5852 u127 127),Z406,Z406⟩,⟨Z1780,(R Z7320 u16 16),Z1780,Z1780⟩,(R Z2783 u120 120),(R Z4582 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6718,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2022,(R Z7573 u116 116),Z2022,Z2022⟩,Z3323,(R (R (R Z4979 u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5171 u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),Z6942,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 Z2301 45),Z3765⟩,⟨⟨Z344,(R (R Z5646 u90 90) u127 127),Z344,Z344⟩,⟨(R u30 Z1536 30),Z7152,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R u113 Z2514 113),(R Z4166 u78 78)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6054,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1859,(R (R Z7351 u16 16) u122 122),Z1859,Z1859⟩,(R u56 Z2843 56),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z934 u90 90),Z6758,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u56 Z2055 56),Z7637,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3432,(R (R Z5015 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5248 u91 91) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1279,Z6976,Z1279,Z1279⟩,(R u109 Z2324 109),Z3847⟩,⟨⟨Z369,(R (R Z5697 u91 91) u127 127),Z369,Z369⟩,⟨(R u23 Z1583 23),(R Z7185 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2591 49),Z4245⟩,⟨⟨(R u109 Z659 109),(R Z6278 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1939,Z7417,Z1939,Z1939⟩,(R (R Z2942 u122 122) u123 123),(R (R Z4839 u91 91) u96 96)⟩,⟨⟨Z1077,(R Z6813 u116 116),Z1077,Z1077⟩,⟨Z2080,(R Z7679 u116 116),Z2080,Z2080⟩,Z3517,(R (R Z5090 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19674 ok19674)
