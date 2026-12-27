import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703836) (lf 1071934784021839884) (lf 57349)) (node (lf 57727649128485) (lf 1135043458626453624) (lf 1062950674377441336) (lf 57727649128485)) (node (lf 46734412161093) (lf 1117002666804314152) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 127558314950668) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79791760605869320014209028) (lf 3211559) (lf 1062953972912341004) (lf 79791760605869320014209028)) (node (lf 61026184060943) (lf 1135017065582231568) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 12885426222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 950356289807319082) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 3375445) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 16443187349) (lf 102264782405656) (lf 16443187349) (lf 16443187349)) (node (lf 101553901350691461164236816) (lf 9298276008120105762874) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007368016167084) (lf 127557509644348) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302559) (lf 954870333990141982) (lf 792726996932493354) (lf 1302559)) (node (lf 34638576115755) (lf 9298059819944828796958) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 9298167936022699835476) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 8707601867903835865096) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1335435) (lf 14167657960940944228416) (lf 882795691481792524) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1116979577059786768) (lf 1062957271447273532) (lf 90068884532267569981440010)) (node (lf 8412634141899923931268) (lf 1117024657037197352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1004407180038225934) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3309873) (lf 6789167509130851991566) (lf 13624500363)) (node (lf 26941189365777) (lf 1135030259721961488) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 1135039055815114798) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 1071979318270083114) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1745045) (lf 3228003) (lf 9002803831672416895012) (lf 1745045)) (node (lf 105015777091763) (lf 9298113859841822457880) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 131957436235982) (lf 1098994320709419076) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12953313433) (lf 1597486) (lf 882798990016872490) (lf 12953313433)) (node (lf 1423172670715281452) (lf 9150666011339979096094) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9150593986187708924056) (lf 138555109113976) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549861) (lf 8781415865796572561416) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 855777391849848844) (lf 11074084997)) (node (lf 33538124898317) (lf 1080958476085461008) (lf 8707908142365311565886) (lf 33538124898317)) (node (lf 57729796874249) (lf 105564659515436) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 950352990869733412) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 3178813) (lf 1044913185855340558) (lf 43432789811215)) (node (lf 62126769446929) (lf 86871619387416) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858267791) (lf 9298077847537477845046) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 1062972119417978928) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 8560226089090658467876) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 1008893184392364062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 9298077857433082495048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 801715503818178568) (lf 7584194641) (lf 7584194641))) (node (node (lf 10773096719422698307588) (lf 1116999922857476160) (lf 7231952435987167510576) (lf 10773096719422698307588)) (node (lf 11732417495893935570990) (lf 116553870065704) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1728667) (lf 116007604027400) (lf 1728667) (lf 1728667)) (node (lf 8121032793) (lf 7674674271766769500168) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 1098975073886666764) (lf 13355835527)) (node (lf 130304007577765) (lf 1116994970222805008) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 131952938975276) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 950357389050527782) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175837705) (lf 3375433) (lf 7010528441314304147476) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 94568200896536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523123217) (lf 9298059835337991585850) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873101) (lf 950367285863284792) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822186296669536392) (lf 112163272884240) (lf 8707691956389057855526) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 8264961087021922041886) (lf 16711622839) (lf 16711622839)) (node (lf 1777815) (lf 116561923440716) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587536) (lf 7674485120582419595272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 126456052375714) (lf 13691805772) (lf 8707746005082144538672) (lf 126456052375714)) (node (lf 4362592305) (lf 1135009369000722472) (lf 4362592305) (lf 4362592305)) (node (lf 16980353237) (lf 122606552645644) (lf 16980353237) (lf 16980353237)) (node (lf 8255332411) (lf 7674728314962298044424) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 155659) (lf 1139548161054703836) (lf 828743699054886924) (lf 155659)) (node (lf 31339370061833) (lf 16913031292) (lf 7674701319752812838968) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 1080976068271767592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 134154579509260) (lf 827427) (lf 827427))) (node (node (lf 109960357789828) (lf 3326247) (lf 1062977062656868364) (lf 109960357789828)) (node (lf 34637770743823) (lf 1080976068271767568) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 1135019264605519918) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1004403883382341674) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46730922074117) (lf 3424599) (lf 765702100633337892) (lf 46730922074117)) (node (lf 134152768077972) (lf 105563317338136) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 130856044576828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613777399822) (lf 10940039198) (lf 8560081977201117233194) (lf 10551960982613777399822)) (node (lf 105015911211163) (lf 9298077834343338311710) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 9298276022413756923988) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 7010510420318724866056) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1089541) (lf 3227907) (lf 1071946878649925644) (lf 1089541)) (node (lf 1053944578930204834) (lf 105557411561488) (lf 1071971067906097212) (lf 1053944578930204834)) (node (lf 5302198343) (lf 16643981352) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 1062972117136277518) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626565) (lf 3227955) (lf 6789194530728616263694) (lf 42332338626565)) (node (lf 35737416622097) (lf 16107044880) (lf 35737416622097) (lf 35737416622097)) (node (lf 990906280989769924) (lf 16912449582) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925227) (lf 950360688256548912) (lf 1925227) (lf 1925227))) (node (node (lf 2080563219) (lf 3260777) (lf 8560118002699601379364) (lf 2080563219)) (node (lf 105015777091751) (lf 9298167903037351002136) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 7584211053) (lf 1062977070374420584) (lf 7584211053) (lf 7584211053))) (node (node (lf 1843393) (lf 918841538850160698) (lf 1071950177185005610) (lf 1843393)) (node (lf 1423205656265465900) (lf 136350046027806) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 614427) (lf 122604673400840) (lf 614427) (lf 614427)) (node (lf 8121147447) (lf 7231916385199915925512) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 1062942977795899404) (lf 13221798021)) (node (lf 26941055082509) (lf 105557411610640) (lf 8781713156148537688168) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 7822338316140471222316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 1004403882979688484) (lf 15638241477) (lf 15638241477))) (node (node (lf 86871016292486) (lf 3309885) (lf 8560145012202737745934) (lf 86871016292486)) (node (lf 91882494649641645491191824) (lf 864774695634141208) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 950360688390766642) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 7010528451209908797478) (lf 10330573028832560988168)) (node (lf 66524816023607) (lf 6715389548831227346974) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 882780298318807048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10773348923200854310916) (lf 13087801408) (lf 8781478938181588418608) (lf 10773348923200854310916)) (node (lf 105015911309471) (lf 138546786975784) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 936823494854443016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 855758700152324104) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1122313) (lf 3359007) (lf 882806686598234124) (lf 1122313)) (node (lf 129754184655018) (lf 918839882200645648) (lf 129754184655018) (lf 129754184655018)) (node (lf 7969930299079227113608) (lf 864791188308672558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 122606687060006) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 3539273) (lf 8560081965106489327636) (lf 10035244958226898321416)) (node (lf 12550824083) (lf 10200924184) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 112162668904506) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1062965522885083192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3959676955) (lf 1335312) (lf 1044926379994873894) (lf 3959676955)) (node (lf 12953526425) (lf 7084387480700872769566) (lf 12953526425) (lf 12953526425)) (node (lf 1827015) (lf 9150666036628746534988) (lf 1827015) (lf 1827015)) (node (lf 1085498367650955440) (lf 666607515668217864) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26940786663461) (lf 14228414548) (lf 8707908134668730171440) (lf 26940786663461)) (node (lf 4362543153) (lf 927847081589604392) (lf 4362543153) (lf 4362543153)) (node (lf 2072797) (lf 122606955347980) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 8781587002582412951560) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204357) (lf 8389599297) (lf 1062930883167813644) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 954846689523597328) (lf 882809985133166652) (lf 89462576903014139050622984)) (node (lf 125907840344261) (lf 13825065000) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 950352989393338382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3244331) (lf 738668408241160206) (lf 1138699)) (node (lf 61027123585063) (lf 1080977167783411728) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 1135020364117164078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 1004407181917274154) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876947) (lf 3473755) (lf 8560054952304818077732) (lf 10268876947)) (node (lf 34638441930803) (lf 109961363914776) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 8265060184905422045248) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995246) (lf 1044957721847988286) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671546511) (lf 1597480) (lf 6789203553321033809962) (lf 10671546511)) (node (lf 1126004372998078634) (lf 113260301500446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 9298240000213807661152) (lf 16711885013) (lf 16711885013)) (node (lf 16980549875) (lf 6494019600652427411464) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 828753594659684364) (lf 4630585349)) (node (lf 1417261) (lf 116553870016528) (lf 1099005860212703292) (lf 1417261)) (node (lf 13490512007) (lf 927836086473179180) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 8560081961807954444302) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 711652306692849688) (lf 26941055115281) (lf 26941055115281)) (node (lf 1062970472298815684) (lf 102266795671606) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8255266859) (lf 1004407182319927344) (lf 8255266859) (lf 8255266859))) (node (node (lf 12282175639) (lf 3195245) (lf 882795691481989156) (lf 12282175639)) (node (lf 135802102669479) (lf 131951596797976) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 9298239982621621616704) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856913489) (lf 1071986467847127148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 319523) (lf 12483584058) (lf 8707718980185845383210) (lf 319523)) (node (lf 35738356244511) (lf 864785690750451752) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 1004393985495842824) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 8781442887394336833544) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 828759092217905164) (lf 2617368583)) (node (lf 59926672416781) (lf 131948911902736) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 113261241024556) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1044957720103157796) (lf 15906676901) (lf 15906676901))) (node (node (lf 113260302033030) (lf 3375425) (lf 8707908115977032499214) (lf 113260302033030)) (node (lf 16107577516) (lf 1080947480969150488) (lf 16107577516) (lf 16107577516)) (node (lf 8781650092016033906830) (lf 138550679928886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 950367285460631602) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 3187075) (lf 7674638259462424887334) (lf 101715094462601)) (node (lf 35737953443865) (lf 837756396002197534) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 9298239987019668127816) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 5460875831733246869512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 1044931877553012784) (lf 1368103)) (node (lf 105565935550622) (lf 918834384642424872) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820749) (lf 1044957718224109576) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933528) (lf 1062924286098374664) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 1098979471933243404) (lf 22541666230281)) (node (lf 34637904994347) (lf 1116998268757737488) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 927843783054671918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 950373881725190182) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 3539277) (lf 882786895388966932) (lf 10035389090457605734408)) (node (lf 12416606373) (lf 7527091320773662916632) (lf 12416606373) (lf 12416606373)) (node (lf 53331750395921) (lf 9298113878533520130106) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091597) (lf 1098994319904112696) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269899) (lf 1008889885857701912) (lf 7674701309857208188966) (lf 1269899)) (node (lf 1116998273120780440) (lf 102265185058846) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1630359) (lf 136353133035596) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 6272631650169745866760) (lf 16577896691) (lf 16577896691))) (node (node (lf 31339370061863) (lf 15033720928) (lf 9003074054247129382960) (lf 31339370061863)) (node (lf 12953575601) (lf 1116998268757737512) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 116010825220108) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 738668406630367244) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 8121098337) (lf 792723697592205324) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 86864103194640) (lf 1071961172301299772) (lf 90067113590792198824411146)) (node (lf 125908377247941) (lf 1080987063388209192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 950357387439915022) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3457327) (lf 747675607495917582) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1135023662652096528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 1080987063388209198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 1044957720505810986) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295441557) (lf 3440993) (lf 792723698397610020) (lf 14295441557)) (node (lf 93694038668630720082395158) (lf 9298086838244058185752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823360118984) (lf 112163071557696) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 950373883738456132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 8191210140077751713934) (lf 11544059948) (lf 7010591503803715354666) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 116558836432926) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 138553498501216) (lf 15101272217) (lf 15101272217)) (node (lf 16980582645) (lf 7010528434717234380808) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483200005) (lf 3227913) (lf 792726996127137804) (lf 2483200005)) (node (lf 59926672416811) (lf 138546786926608) (lf 7674728344649111994430) (lf 59926672416811)) (node (lf 1646665) (lf 9150404810258172526636) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 116008409333780) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3227961) (lf 7674674275065304383502) (lf 1171471)) (node (lf 62125695672337) (lf 7379409281792660979736) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465358) (lf 105565330604086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1004417077924724784) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 1071946878650122276) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 86864505929758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 138551351017536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 666607512983797768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368227) (lf 918841539252813888) (lf 7674647272159237783600) (lf 1368227)) (node (lf 34638576148527) (lf 105557411610664) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 1004399483054063624) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 8560090965708674318344) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 936845484885409804) (lf 11208302727)) (node (lf 59927477723149) (lf 1135007169977434128) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668906181) (lf 8855446056262632734764) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 950352991003951142) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3227973) (lf 747678906030800916) (lf 44531361898509)) (node (lf 1466419) (lf 7379472332187444281368) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 7822284280641524072506) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630434348) (lf 1098994319501459506) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12416393353) (lf 3211649) (lf 828753594928267302) (lf 12416393353)) (node (lf 11511308769138242404392) (lf 1116979577059917854) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777875) (lf 138551887888456) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 6789041405042750504968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 7674701315354766327856) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 864793387331960872) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 1098994316682887176) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 7674701293364533772296) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 127550328635404) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 927851479636181008) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 12482723886) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841))) (node (node (lf 3422773267) (lf 3457359) (lf 6789149506826970382372) (lf 3422773267)) (node (lf 16443138213) (lf 7379535382582227583000) (lf 16443138213) (lf 16443138213)) (node (lf 62127843385361) (lf 9298167921729048674362) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590573) (lf 116011630624828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12550627467) (lf 878304192522305566) (lf 8781713119864653971494) (lf 12550627467)) (node (lf 33539064487979) (lf 105563719991326) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 131955220676686) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 7010501413119470108680) (lf 16846315699) (lf 16846315699))) (node (node (lf 57728185999399) (lf 16107462768) (lf 855785088431390776) (lf 57728185999399)) (node (lf 1614019) (lf 927851479636181032) (lf 1614019) (lf 1614019)) (node (lf 6510321745) (lf 122608297689100) (lf 6510321745) (lf 6510321745)) (node (lf 8389369917) (lf 828740400519954444) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 90117) (lf 139105000128748) (lf 765693303332175884) (lf 90117)) (node (lf 31338833158153) (lf 16644333688) (lf 1071957873766400056) (lf 31338833158153)) (node (lf 55531042054213) (lf 1135017065582231592) (lf 55531042054213) (lf 55531042054213)) (node (lf 843877) (lf 129756532932620) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3227943) (lf 1071961172301299724) (lf 110511187370117)) (node (lf 34637770743847) (lf 13422362640) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 13422362670) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 1004399485335765034) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 8707610890496253411364) (lf 7748434236364146507923)) (node (lf 16443023509) (lf 7822284261949826400280) (lf 16443023509) (lf 16443023509)) (node (lf 114912858317001) (lf 136351925076026) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855504637150434525356) (lf 127558314950716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 34636696870935) (lf 1116999920575774750) (lf 7010555475006696325162) (lf 34636696870935)) (node (lf 105015911276715) (lf 109961766567966) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 123159530176596) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 6494001586253917896712) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1597579) (lf 3162371) (lf 936838887815544844) (lf 1597579)) (node (lf 102815948431499) (lf 1134993975837704208) (lf 1071964470836232252) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 1135039055815114792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1004417075643023374) (lf 1990891) (lf 1990891))) (node (node (lf 909820593553129611) (lf 3326257) (lf 765690006005432334) (lf 909820593553129611)) (node (lf 62125695688749) (lf 15033171984) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960662733) (lf 16107044910) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129425608) (lf 1098994318964588586) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080579607) (lf 3342691) (lf 828752495416639524) (lf 2080579607)) (node (lf 101717107957927) (lf 116558433779736) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 9298113881832055013440) (lf 696403) (lf 696403)) (node (lf 131407344877774) (lf 1044957723055947856) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15100797081) (lf 12215148598) (lf 936842186350624810) (lf 15100797081)) (node (lf 11658900736126696767532) (lf 9298239963929923944478) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761931) (lf 116009886015530) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 6789194527430081380360) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 882798990016725004) (lf 13221568645)) (node (lf 59927477723179) (lf 1116987273641295888) (lf 8781695118660283990078) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 7527172396562072010796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1004396186398179364) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863553039) (lf 3195197) (lf 1062927584633257998) (lf 43433863553039)) (node (lf 91880723694654925561987088) (lf 83565971046424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967695) (lf 112162400469046) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 1071979318672736304) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573011789929414664) (lf 3178869) (lf 8707908128071660404772) (lf 10330573011789929414664)) (node (lf 1515577) (lf 1134993975837786142) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 112163608428616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194609) (lf 828737101985054728) (lf 7584194609) (lf 7584194609))) (node (node (lf 10773348923201055662114) (lf 12885426211) (lf 7674674293757002055728) (lf 10773348923201055662114)) (node (lf 106115691405495) (lf 123151745138728) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 122604673794056) (lf 2056395) (lf 2056395)) (node (lf 8121032761) (lf 8560117987306438590472) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 828760191729549324) (lf 11208417415)) (node (lf 96768634470564) (lf 1135009369000722448) (lf 96768634470564) (lf 96768634470564)) (node (lf 128107132035209) (lf 136350985551916) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 950360687585460262) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361882121) (lf 3408201) (lf 8560054943508725055508) (lf 44531361882121)) (node (lf 12550856883) (lf 900803493190025240) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192783) (lf 109963645616186) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1004417078461595704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 123158389325840) (lf 855775192826740774) (lf 1269787)) (node (lf 106115288719513) (lf 9150404802561591132190) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 8855446073854818779212) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587504) (lf 8781289765007005958152) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 126455045701766) (lf 13825761358) (lf 8560226095687728234544) (lf 126455045701766)) (node (lf 35738222010417) (lf 12482723880) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 116009617113100) (lf 1810645) (lf 1810645)) (node (lf 8255266875) (lf 8560172030501967134728) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104597410012) (lf 81367887151116) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 83565970915344) (lf 8707718987882426777656) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 1117004865827602472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 950349690858405902) (lf 876647) (lf 876647))) (node (node (lf 900803497552822404) (lf 3457321) (lf 1099005860212703244) (lf 900803497552822404)) (node (lf 61027123585067) (lf 1135019264605519888) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162573) (lf 13690830894) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 116009885728810) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1243006692703223812) (lf 3359067) (lf 7010528450110397169700) (lf 1243006692703223812)) (node (lf 134152365310100) (lf 7822320290746845429784) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178595529) (lf 9150485886046581620800) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 130856849883196) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777367054) (lf 13087522846) (lf 8707655929791062081578) (lf 10551960982613777367054)) (node (lf 138001528610987) (lf 112160789856286) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 136353669906516) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 7674593206973476683784) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1098968476816801804) (lf 872488965)) (node (lf 1053936882281627786) (lf 109955994943504) (lf 1098992666072973372) (lf 1053936882281627786)) (node (lf 5302181895) (lf 16912449576) (lf 5302181895) (lf 5302181895)) (node (lf 1597603) (lf 1071972719321268238) (lf 1597603) (lf 1597603))) (node (node (lf 42334217707533) (lf 3277107) (lf 792711603769704462) (lf 42334217707533)) (node (lf 62126769446959) (lf 1135043453861691408) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027697860) (lf 7084387493895012302902) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976939) (lf 1004403883784994864) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3309929) (lf 8707691955289546227748) (lf 3691241495)) (node (lf 105015777091735) (lf 123155503644696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 9298167925027583557696) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 1071984269629177960) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15101075609) (lf 954870335869190202) (lf 1098971775351881770) (lf 15101075609)) (node (lf 1564735) (lf 138549069316126) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1004380791356112904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986896951) (lf 7674638242969750470664) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3293455) (lf 1071950177184858124) (lf 1105927)) (node (lf 59926672416805) (lf 109955994992656) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 9298077842039919706156) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 116009483075620) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394254614662) (lf 3326269) (lf 8707718964792682594318) (lf 927828394254614662)) (node (lf 91882494649641645356941328) (lf 918817891967893528) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8191291231262545068174) (lf 131953610063926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 1004403883919212594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560971784) (lf 3309941) (lf 6789194543922755797030) (lf 10330573028832560971784)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 8855446071655795523656) (lf 729159) (lf 729159)) (node (lf 7583965233) (lf 936823494652559368) (lf 7583965233) (lf 7583965233))) (node (node (lf 11611185285) (lf 918844288233209928) (lf 855780690384879664) (lf 11611185285)) (node (lf 105565935583414) (lf 376872) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 950373879711924232) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 882780298319200264) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 22541129293831) (lf 3408159) (lf 1044936275599491084) (lf 22541129293831)) (node (lf 129753983303844) (lf 927847081589604368) (lf 129753983303844) (lf 129753983303844)) (node (lf 8560226109437932765320) (lf 1135007169977434158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1004407181648838694) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3375437) (lf 8707655917696434176020) (lf 10035389073414974177288)) (node (lf 16308986035) (lf 6863008534118911098904) (lf 16308986035) (lf 16308986035)) (node (lf 62127843418185) (lf 9298086856935755857978) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 1062972119954849848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3959644171) (lf 548880) (lf 1062940778772791334) (lf 3959644171)) (node (lf 16711688377) (lf 8264979101420431556638) (lf 16711688377) (lf 16711688377)) (node (lf 2023647) (lf 9298239989218691383372) (lf 2023647) (lf 2023647)) (node (lf 1085497268139327664) (lf 7674512142180183867400) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31338833174565) (lf 14228676692) (lf 8781695110963702595632) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 954868679756480552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 116010288283660) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 9002947931467330224136) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335429) (lf 8389533793) (lf 1071938082556772364) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 1008889885857349648) (lf 936853181466918972) (lf 89464347826477860678582280)) (node (lf 112713432342661) (lf 1080980466318344232) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1004396184921784334) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3260715) (lf 7674584203072756809742) (lf 1006739467)) (node (lf 61026049777679) (lf 1117005965339246608) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 13825065006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 950367284923760682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220755) (lf 3318163) (lf 8707628904894762926116) (lf 1220755)) (node (lf 31339772796967) (lf 7822338305145354944536) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 1062972120357503038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819095695) (lf 878304193461829676) (lf 7010564482205951082538) (lf 12819095695)) (node (lf 1126004372998078618) (lf 8265096195010743402526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 131956428636256) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 6567806576947399835656) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 91263491948556) (lf 1409392645)) (node (lf 26941055131685) (lf 123151745089552) (lf 1071986461069115452) (lf 26941055131685)) (node (lf 15503843527) (lf 1008900880973807660) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 950352989795991572) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270329483274) (lf 3424567) (lf 8707655914397899292686) (lf 9887797121270329483274)) (node (lf 62125695672361) (lf 711652307095502872) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 7527136373262611120182) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 950367285326413872) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282159251) (lf 3244397) (lf 936838887815741476) (lf 12282159251)) (node (lf 105015642841255) (lf 9298275989428408090648) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 131954281152576) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913457) (lf 1071986468652433516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352291) (lf 12482797626) (lf 8707800044979138199594) (lf 352291)) (node (lf 35738356211759) (lf 918828887084204072) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 950352988990685192) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 801715504489578504) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 96761050169356) (lf 2617434119)) (node (lf 33538124849165) (lf 136347495284752) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147913) (lf 8265096202707324796972) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1062965521542905892) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3440961) (lf 8781695092272004923406) (lf 927828394254614662)) (node (lf 131954281685164) (lf 1116976278524985368) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 7379562422871689527354) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 1044951123972915250) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268876937) (lf 3219847) (lf 8560081975002093977638) (lf 10268876937)) (node (lf 66524816023593) (lf 864777994169073694) (lf 66524816023593) (lf 66524816023593)) (node (lf 581655) (lf 131954818023496) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 6051171642093026263048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30239724216359) (lf 13423108168) (lf 1062946276330930224) (lf 30239724216359)) (node (lf 105015844192414) (lf 1116992771199516712) (lf 105015844192414) (lf 105015844192414)) (node (lf 8389369941) (lf 1062965519663857672) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 1071931485487333384) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 104457765879820) (lf 40133852274697)) (node (lf 26941189349391) (lf 1135012667535654928) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 1008908577555300398) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1004417077253636134) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3359055) (lf 1062930883168141332) (lf 1204243)) (node (lf 12416606357) (lf 9150404799263056248856) (lf 12416606357) (lf 12416606357)) (node (lf 62127843418129) (lf 116560715481146) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091565) (lf 1099000916973879352) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1532059) (lf 1080971123154092056) (lf 8560145025396877279270) (lf 1532059)) (node (lf 1531963) (lf 7600923336363444011038) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 138552156323916) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 6493992579054663139336) (lf 16846332147) (lf 16846332147))) (node (node (lf 26940786663433) (lf 15033983072) (lf 828760191998033970) (lf 26940786663433)) (node (lf 12953526449) (lf 1135012667535654952) (lf 12953526449) (lf 12953526449)) (node (lf 1827023) (lf 122607894986764) (lf 1827023) (lf 1827023)) (node (lf 8389566573) (lf 747675606019325964) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1335431) (lf 8121098305) (lf 828752495148040204) (lf 1335431)) (node (lf 90068884532267570048622626) (lf 864777994168942608) (lf 1098982770468175932) (lf 90068884532267570048622626)) (node (lf 117111747289221) (lf 1117015860944044072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1004403881503293454) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3178801) (lf 7010510423617259749390) (lf 11476787339)) (node (lf 1450033) (lf 14227767312) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1135030259721961518) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 1062965521945559082) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295441557) (lf 3473761) (lf 7674638258362913259556) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 113259898847256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898670284) (lf 8855365002464456196160) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131957436268774) (lf 1004417079266902084) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302681) (lf 13087637548) (lf 7231952432688632627242) (lf 1302681)) (node (lf 68723839311931) (lf 9150593953745941037086) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885001) (lf 9298276037806919712880) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 7674611221371986198536) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 801734195516096524) (lf 4630683653)) (node (lf 33538124898341) (lf 327696) (lf 8560172060188781084734) (lf 33538124898341)) (node (lf 57729796874309) (lf 100067101294636) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 122605479100436) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3277113) (lf 855761998687207438) (lf 17043571204107)) (node (lf 35737416572945) (lf 7600770210677578252312) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929432590) (lf 7527172402059630149686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1044951123838697520) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 3211631) (lf 1098968476816998436) (lf 1253401)) (node (lf 9076653869361651925142) (lf 864777994169024542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 7600977402648716738632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 738665108095467528) (lf 7584194665) (lf 7584194665))) (node (node (lf 1400995) (lf 954870336271843392) (lf 8707664940288851722288) (lf 1400995)) (node (lf 34638576148511) (lf 109955994992680) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 950357387037261832) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 828737102253850632) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 1044931877552914444) (lf 13355786375)) (node (lf 97318390292645) (lf 12214255632) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 9150593961442522431532) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3260741) (lf 6494019607249497178132) (lf 26939175854089)) (node (lf 11289668611578869858322) (lf 7822194189957278826520) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 44535523155985) (lf 9150449853951027707962) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824868412175078228012) (lf 116010825252920) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14563877001) (lf 94568939094032) (lf 7010591501604692099110) (lf 14563877001)) (node (lf 11511308769138242289688) (lf 1134993975837835294) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827033) (lf 8855365009061525962828) (lf 1827033) (lf 1827033)) (node (lf 132507057856689) (lf 639585917903945736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120685952352403462) (lf 1080976073842098252) (lf 8781505959779352690736) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 954865381221548072) (lf 4362592317) (lf 4362592317)) (node (lf 16980386013) (lf 116008006303756) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 8560145008904202862600) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 129749620326412) (lf 79791760605864921497911300)) (node (lf 61026184060967) (lf 954873077803057168) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 927847081589604398) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1071979318001647654) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 82814444134824463330082835) (lf 3539279) (lf 747687702123823140) (lf 82814444134824463330082835)) (node (lf 16443138197) (lf 8264979098121896673304) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192721) (lf 123157785346106) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307497500845) (lf 122608700391484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269909) (lf 878307491057238046) (lf 9003074048749571244070) (lf 1269909)) (node (lf 67624059232307) (lf 7527172388865490616350) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 136353267253326) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 7231862342004387381256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727112241161) (lf 16107724912) (lf 882806686598266936) (lf 57727112241161)) (node (lf 1630403) (lf 954873077803057192) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 116011630624780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366077) (lf 78069352218636) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 90119) (lf 139105000128732) (lf 792714901499052044) (lf 90119)) (node (lf 57728185999397) (lf 16644595832) (lf 1098979471933276216) (lf 57728185999397)) (node (lf 46734143692805) (lf 13422362664) (lf 46734143692805) (lf 46734143692805)) (node (lf 876645) (lf 129757338238988) (lf 876645) (lf 876645))) (node (node (lf 83572078723204) (lf 3260711) (lf 1062957271447273484) (lf 83572078723204)) (node (lf 25841409253391) (lf 927853678659469328) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 927853678659469358) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820840) (lf 950357389318963242) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3473749) (lf 6494019616045590200356) (lf 1220629)) (node (lf 101167016476820) (lf 8265006119719660945432) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573325) (lf 138550948364346) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368015970476) (lf 129756532932668) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 7231916403891613597738) (lf 10551960965571011592206)) (node (lf 105015911276699) (lf 8265060166213724373022) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 9298239993616737894484) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798484) (lf 6789149491433807593480) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1044925280483049484) (lf 1597587)) (node (lf 129205167038635) (lf 10603446288) (lf 1044949469739221052) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 16107044904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1044957718626762766) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3162419) (lf 7674611224670521081870) (lf 24740152582155)) (node (lf 35737416622121) (lf 1117024657037197328) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306960629957) (lf 1135043453861691438) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621465800) (lf 950357389721616432) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1677910023) (lf 3211625) (lf 7010591500505180471332) (lf 1677910023)) (node (lf 101717107957911) (lf 8855446045267516456984) (lf 101717107957911) (lf 101717107957911)) (node (lf 679955) (lf 116561118134336) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 1062965524495695952) (lf 1974385) (lf 1974385))) (node (node (lf 1581209) (lf 13087719478) (lf 1044928579018129450) (lf 1581209)) (node (lf 1423205656265465914) (lf 131951999451166) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761883) (lf 116010825539640) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 792708305234821128) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 936842186350477324) (lf 11074183301)) (node (lf 59926403964941) (lf 11543085072) (lf 8781713133058793504830) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 8265042159511796252716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 950356289404665892) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 3244349) (lf 1071934784022216718) (lf 43433863667727)) (node (lf 91882494649641645491191848) (lf 819738698689347608) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405532717199) (lf 113261912113206) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 1098994319367241776) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560988180) (lf 3195253) (lf 9003056033251550101540) (lf 10330573028832560988180)) (node (lf 35737953558569) (lf 10603528222) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 8855365006862502707272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161873) (lf 74770817318920) (lf 7584161873) (lf 7584161873))) (node (node (lf 88255274378863047984037892) (lf 12886237248) (lf 8560118009296671146032) (lf 88255274378863047984037892)) (node (lf 106115691405471) (lf 131948911902760) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1004407179635572744) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 8707691939896383438856) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 101159096745996) (lf 13356032135)) (node (lf 1062946280693907620) (lf 12482723856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906121) (lf 138550008840236) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1004403883113906214) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398541) (lf 3424585) (lf 792714902304587796) (lf 44533509398541)) (node (lf 12282388627) (lf 927825091356901400) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412305) (lf 9150503897146556252218) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 1044951124375568440) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080595987) (lf 131954482479120) (lf 882796790993616934) (lf 2080595987)) (node (lf 136902151184567) (lf 9297978755151535980574) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 9298167931624653324364) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 9002650693891923230728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1035927981061849222) (lf 13826023502) (lf 8707800048277673082928) (lf 1035927981061849222)) (node (lf 4362575929) (lf 900825483422728232) (lf 4362575929) (lf 4362575929)) (node (lf 16980353229) (lf 122606686879756) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 8560226073697495678984) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1106053) (lf 8389599345) (lf 855765297221763084) (lf 1106053)) (node (lf 57727649128457) (lf 837753097467133968) (lf 8707746009480191049784) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 1135019264605519912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1004392886386851854) (lf 942183) (lf 942183))) (node (node (lf 109961364447366) (lf 3162411) (lf 1099008059235991564) (lf 109961364447366)) (node (lf 61026049810447) (lf 13690830864) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132458639373) (lf 1080977167783411758) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205353373736) (lf 122606955495466) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 7231889378995314442276) (lf 10182981044251920580612)) (node (lf 134152767963284) (lf 8265042148516679974936) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353743) (lf 9298059838636526469184) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897071) (lf 134154579509308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86441664369572064459407374) (lf 131954482479144) (lf 8781442906086034505770) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 9150512888952648220702) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 138552693194836) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 8560036922513145774088) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 765703198936973324) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 112155286634512) (lf 1062977062656868412) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 819749693805674540) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1071979316391034894) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652990688889487364) (lf 3326259) (lf 7010555459613533536270) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 16643981328) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062970472298815690) (lf 7527109351664846848054) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742763) (lf 116010288382000) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893331) (lf 3342697) (lf 9002839860469435924516) (lf 10268893331)) (node (lf 135802505339063) (lf 9150666008041444212760) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 1099005866588143720) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123158188507288) (lf 1008908582051905594) (lf 7231979454286396899370) (lf 123158188507288)) (node (lf 35738356244535) (lf 94561087356968) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1004392885984198664) (lf 1827037) (lf 1827037)) (node (lf 16712130803) (lf 8560081958509419560968) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 1098971775351734284) (lf 1006706695)) (node (lf 33538393350157) (lf 112155286683664) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 112161729380396) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 122606552842276) (lf 16443613413) (lf 16443613413))) (node (node (lf 113259295359110) (lf 3326271) (lf 8781505941087655018510) (lf 113259295359110)) (node (lf 132504104607917) (lf 954846689523728408) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 9298276005921082507318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 116010422599730) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893321) (lf 3252619) (lf 792724797909237798) (lf 10268893321)) (node (lf 66524279136297) (lf 9150359766565317345310) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 9298167929425630068808) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 1062924286097981448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15369347237) (lf 927851487487967304) (lf 882802288551755824) (lf 15369347237)) (node (lf 864796144299327646) (lf 837769590141796392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 936823495659749384) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 936823494652952584) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 40133315338247) (lf 3440927) (lf 1062950674377408524) (lf 40133315338247)) (node (lf 129754184655012) (lf 1008911876090232848) (lf 129754184655012) (lf 129754184655012)) (node (lf 8560262138234951729288) (lf 12214255662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 950367284655325222) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 3391821) (lf 8707691946493453205524) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 113262180548666) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 1071972722139840568) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302683) (lf 1597456) (lf 1071947978161750054) (lf 1302683)) (node (lf 16711622809) (lf 9150422816960100646942) (lf 16711622809) (lf 16711622809)) (node (lf 1826967) (lf 131955086458956) (lf 1826967) (lf 1826967)) (node (lf 1990771) (lf 8559955857719852957704) (lf 1990771) (lf 1990771))) (node (node (lf 22542605918217) (lf 1080987068958376032) (lf 9003056039848619868208) (lf 22542605918217)) (node (lf 106115691389105) (lf 1008911876090232872) (lf 106115691389105) (lf 106115691389105)) (node (lf 778319) (lf 122607358050316) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597573) (lf 8389533761) (lf 747687700647411724) (lf 1597573)) (node (lf 1400875) (lf 1134990677302771728) (lf 1044939574134423612) (lf 1400875)) (node (lf 125908377215173) (lf 1117009263874179112) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 950356287928270862) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3309867) (lf 8707601871202370748430) (lf 2885787659)) (node (lf 61027123585039) (lf 1135020364117164048) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827885064449117683724) (lf 1080980466318344238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 950373881993625642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408787) (lf 3375457) (lf 8781415881189735350308) (lf 14295408787)) (node (lf 34638441930791) (lf 9298077831044803428376) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 9150503900445091135552) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1071979319612260414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014032031887) (lf 1008900885470511148) (lf 8707664936990316838954) (lf 105014032031887)) (node (lf 1126004372998013082) (lf 9150539910550412492830) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 9298276029010826690656) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 6789167505832317108232) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 855775192826560524) (lf 2483134469)) (node (lf 33538393350187) (lf 131948911853584) (lf 1099008059235991612) (lf 33538393350187)) (node (lf 13893165191) (lf 11543101484) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 1004399483859370004) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3178809) (lf 828740400788733966) (lf 9887797121270128132100)) (node (lf 35737416605713) (lf 6862900447727854010392) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 8265006136212335362102) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 936845485086998576) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282224791) (lf 3260781) (lf 1044925280483246116) (lf 12282224791)) (node (lf 100617327796375) (lf 136349643374616) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 9298276011418640646208) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 1099008065611399276) (lf 7584211025) (lf 7584211025))) (node (node (lf 417827) (lf 13087752250) (lf 9003074050948594499626) (lf 417827)) (node (lf 35738356211743) (lf 1080958476085461032) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1004396184519131144) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 7231925392399170682888) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3391763) (lf 855780690384781324) (lf 9597689991)) (node (lf 59927477723173) (lf 138546786975760) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 9150539918246993887276) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1062972118612672548) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3547567) (lf 8781713106670514438158) (lf 9346855575561)) (node (lf 16107700401) (lf 1134990677302902808) (lf 16107700401) (lf 16107700401)) (node (lf 44535523156041) (lf 7527136375461634375738) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630956) (lf 1062965522482430002) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12416393365) (lf 3416479) (lf 8707655927592038826022) (lf 12416393365)) (node (lf 66524816023577) (lf 1008893184392413214) (lf 66524816023577) (lf 66524816023577)) (node (lf 974871) (lf 9298276015816687157320) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 6272532570977943535624) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952419553314) (lf 13423370312) (lf 1071953475719888944) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 1135007169977434152) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1062972116733624328) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 1098953083654209544) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 107756703416332) (lf 40134926016521)) (node (lf 61026184060971) (lf 12885426192) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 1080966172666970158) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1044957720237375526) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3408207) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 16443187379) (lf 9297978751853001097240) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192777) (lf 8855446063959214129210) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 116011227922492) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550660251) (lf 10939990040) (lf 8707718977986822127654) (lf 12550660251)) (node (lf 34638710399027) (lf 7822284265248361283614) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 116562057658446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 6789140484234552836104) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727649128487) (lf 1117024662070427760) (lf 1062947375842558002) (lf 57727649128487)) (node (lf 106115624272048) (lf 12885426216) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826975) (lf 14160461836) (lf 1826975) (lf 1826975)) (node (lf 8389566525) (lf 765690004797243404) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1597575) (lf 8120967233) (lf 90163980304396) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 900806791724777488) (lf 936856480001851452) (lf 90068884478223274941366282)) (node (lf 8412670172896167502018) (lf 1135030259721961512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 116008006680590) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3211569) (lf 8707610878401625505806) (lf 13624270987)) (node (lf 26941189365801) (lf 1080987063388209168) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323595) (lf 15033172014) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 1062972119015325738) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220741) (lf 3539297) (lf 8560081973902582349860) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898670280) (lf 113262583201856) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1080995317913796814) (lf 1044951125180874820) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1581215) (lf 102259078152238) (lf 8560118005998136262698) (lf 1581215)) (node (lf 68723570860077) (lf 9298167906335885885470) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564270233) (lf 136355548954736) (lf 14564270233) (lf 14564270233)) (node (lf 16712114389) (lf 8560054936911655288840) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 828755793682972684) (lf 4630814725)) (node (lf 24741897609229) (lf 94561087356944) (lf 8560226103384309628990) (lf 24741897609229)) (node (lf 44535120437257) (lf 9150422824656682041388) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1004407180440879124) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 3309881) (lf 882783596854083598) (lf 17043571204103)) (node (lf 62126769446953) (lf 8264852997332330070040) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644899552838074382) (lf 9298059833138968330294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1044957720908464176) (lf 16846282987) (lf 16846282987))) (node (node (lf 31337759301641) (lf 3285391) (lf 8560145024297365651492) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 900806791724859422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 8265060189303468556360) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 765686706262343688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 828759092486406192) (lf 1466531)) (node (lf 34638576082975) (lf 112155286683688) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 950360685572194312) (lf 1728715) (lf 1728715)) (node (lf 8121131065) (lf 7010591485112017682440) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 10134610055) (lf 3293461) (lf 1062946276330831884) (lf 10134610055)) (node (lf 130304007577771) (lf 900822184887795728) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 123156845821996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 950356289538883622) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3293509) (lf 6567806583544469602324) (lf 44531361898505)) (node (lf 11289920815357227327522) (lf 8264916047727113371672) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 9298023806540972556346) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623227781164) (lf 122607895019576) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14564139161) (lf 107213926793232) (lf 7674674288259443916838) (lf 14564139161)) (node (lf 12953526455) (lf 10603577374) (lf 12953526455) (lf 12953526455)) (node (lf 1777863) (lf 9298086866831360507980) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 7010402333927667777544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127005875298439) (lf 1117004870861127756) (lf 7674728336952530599984) (lf 127005875298439)) (node (lf 35738356228145) (lf 1008908577555300392) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843421) (lf 122605076070412) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 8707718961494147710984) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 130849266171916) (lf 79791760605869319544422404)) (node (lf 34637904994319) (lf 1008916274136809488) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772278987) (lf 954868679756480558) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 1098994318696153126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3211601) (lf 7010510435711887654948) (lf 10134659219)) (node (lf 12416491669) (lf 9150422813661565763608) (lf 12416491669) (lf 12416491669)) (node (lf 101553901283135817486237712) (lf 9150666026733141884986) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104127393965) (lf 116012436029500) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1810581) (lf 900827138461597726) (lf 6567833617236861780010) (lf 1810581)) (node (lf 33539064422427) (lf 8265042151815214858270) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 138552290541646) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 7674584199774221926408) (lf 2007157) (lf 2007157))) (node (node (lf 31339370061861) (lf 1135043453861691427) (lf 936849882932019256) (lf 31339370061861)) (node (lf 1663171) (lf 1008916274136809512) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 116012436029452) (lf 15101305041) (lf 15101305041)) (node (lf 139105067245805) (lf 855761998686830604) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 155655) (lf 139105000063196) (lf 801722100888010764) (lf 155655)) (node (lf 57727112224777) (lf 16912769148) (lf 7231979461982978293816) (lf 57727112224777)) (node (lf 55531042086981) (lf 1008918473160097832) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 130856849883148) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3309863) (lf 1062963868517138444) (lf 900803497552822404)) (node (lf 61026049810471) (lf 1008918473160097808) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1008918473160097838) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 950360687853895722) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074131) (lf 3539285) (lf 6789167521225479897124) (lf 46730922074131)) (node (lf 134152768077988) (lf 9150449835259330035736) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595533) (lf 7527172407557188288576) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298226494919463764140) (lf 129757338239036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 7674638261661448142890) (lf 10551960982613777399830)) (node (lf 138001528610995) (lf 9150503881753393463326) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 131955623329876) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 747672308961034248) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1062939679260966924) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 3087335440) (lf 1062963868517138492) (lf 837764100167843978)) (node (lf 1630279) (lf 1135043453861691432) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1062965520066510862) (lf 1925283) (lf 1925283))) (node (node (lf 42332338626571) (lf 3195187) (lf 8560054940210190172174) (lf 42332338626571)) (node (lf 26941189333009) (lf 1135039055815114768) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132676) (lf 16643981358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621449416) (lf 1004400585250062384) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3691192343) (lf 3228009) (lf 7674674287159932289060) (lf 3691192343)) (node (lf 135802102669491) (lf 9150593950447406153752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 8855446067257749012544) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 1062977069569114216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1843353) (lf 900827140340645946) (lf 1062942977796046890) (lf 1843353)) (node (lf 1423205656064114732) (lf 9298275992726942973982) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 116007603634184) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 7010555456314998652936) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 1044928579017981964) (lf 13221666949)) (node (lf 33538393350181) (lf 102258474074128) (lf 9003074061943710777406) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 109962706092076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1004399484933111844) (lf 16443580645) (lf 16443580645))) (node (node (lf 81605370723237347941498886) (lf 3277117) (lf 1098956382189092878) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 837753097467265048) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405532684431) (lf 9298167919530025418806) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 1099000916437008432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84628054252196339615170568) (lf 3228021) (lf 765703200144965670) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 774706000413687838) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 113263120072776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584161841) (lf 855758700151930888) (lf 7584161841) (lf 7584161841))) (node (node (lf 10773348921001831055364) (lf 12885450816) (lf 8707691961886615994416) (lf 10773348921001831055364)) (node (lf 106115691372703) (lf 136347495284776) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 950367282642059272) (lf 2056347) (lf 2056347)) (node (lf 136905775456441) (lf 9002839845076273135624) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 855785088431357964) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 900825483422728208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769540) (lf 837769590141796398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 116009617293350) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 3457353) (lf 7674638249566820237332) (lf 44533509398537)) (node (lf 16308953267) (lf 1134990677302951960) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434513) (lf 9298077849736501100602) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 1044957721445335096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080595979) (lf 136352529055760) (lf 936839987327369254) (lf 2080595979)) (node (lf 136901614297241) (lf 100066161770526) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728663) (lf 123158993305676) (lf 1728663) (lf 1728663)) (node (lf 1085498367919390896) (lf 6272559592575707807752) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1035927981061849222) (lf 1080980471888609364) (lf 9002947953457562779696) (lf 1035927981061849222)) (node (lf 4362575921) (lf 918839882200645672) (lf 4362575921) (lf 4362575921)) (node (lf 1810637) (lf 116009885581324) (lf 1810637) (lf 1810637)) (node (lf 16980599019) (lf 8707800026287440527368) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 1044916484389896204) (lf 1138821)) (node (lf 57728185999369) (lf 918817891967762448) (lf 9003074058645175894072) (lf 57728185999369)) (node (lf 117111747322053) (lf 13690830888) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 1004393985898496014) (lf 942187) (lf 942187))) (node (node (lf 109961364447364) (lf 3195179) (lf 6272631653468280750094) (lf 109961364447364)) (node (lf 34637770711055) (lf 1008919572671741968) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1117005965339246638) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 950363986388828202) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243039678052057092) (lf 3440987) (lf 7674611236765148987428) (lf 1243039678052057092)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 109964048269376) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856700463) (lf 134155384815676) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579279) (lf 1335336) (lf 9002803834970951778346) (lf 10671579279)) (node (lf 855786745484361882) (lf 9298086841542593069086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 9150666047623862812768) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 8707610875103090622472) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 792724797103849484) (lf 2483101701)) (node (lf 1053944578863022218) (lf 113254932480016) (lf 1071984262045827132) (lf 1053944578863022218)) (node (lf 15503794375) (lf 837764092583591980) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1099000914155307022) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 7674638246268285353998) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 16912449552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097464516) (lf 9297996782744185028662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960491) (lf 122607358148656) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 3178861) (lf 855774093315112996) (lf 10268893319)) (node (lf 101717107859607) (lf 9298239960631389061144) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 9150666030031676768320) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 1099005867393450088) (lf 7584211049) (lf 7584211049))) (node (node (lf 303139) (lf 12482723875) (lf 7674701312056231444522) (lf 303139)) (node (lf 35738356244527) (lf 837764092583575592) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 950350789967396872) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 8707655911099364409352) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617319431) (lf 3440913) (lf 801737494051029004) (lf 2617319431)) (node (lf 59927477755949) (lf 123151745138704) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035271) (lf 9150512896649229615148) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1004407181514620964) (lf 15906676933) (lf 15906676933))) (node (node (lf 113260302033034) (lf 3350935) (lf 7674728318260832927758) (lf 113260302033034)) (node (lf 12886352044) (lf 1008889885857480728) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125265038) (lf 136351656640566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722466349) (lf 1004407182454145074) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12416393367) (lf 3449251) (lf 7010555472807673069606) (lf 12416393367)) (node (lf 66524279136281) (lf 94568603549726) (lf 66524279136281) (lf 66524279136281)) (node (lf 680007) (lf 123158724870216) (lf 680007) (lf 680007)) (node (lf 132507192107217) (lf 1071931485486940168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1026915284114751620) (lf 1080973874818842696) (lf 936845484885508144) (lf 1026915284114751620)) (node (lf 105565935583390) (lf 864791188308672552) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389402717) (lf 1004417075240370184) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 1044909887320457224) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13745036271621) (lf 3473695) (lf 1071957873766367244) (lf 13745036271621)) (node (lf 26941189349415) (lf 1080969471201902608) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 864793387331960878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1004410480183771174) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3457357) (lf 855765297222090772) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 7379517368183718068248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 8855392020763685584954) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 1071979319209607224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 878307490654584856) (lf 1098969576328626214) (lf 1269907)) (node (lf 136902151184537) (lf 9297996769550045495326) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023623) (lf 9298276018015710412876) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 6125057697579801018376) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727112241189) (lf 1117015865977405536) (lf 8781713125362212110384) (lf 57727112241189)) (node (lf 12953575609) (lf 1080969471201902632) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 116010422517772) (lf 778271) (lf 778271)) (node (lf 1135045111048913082) (lf 9003074032256896827400) (lf 1135045111048913082) (lf 1135045111048913082))))) (node (node (node (node (lf 1138823) (lf 8389402689) (lf 765702099425329164) (lf 1138823)) (node (lf 32438747504683) (lf 10200743952) (lf 1062953972912341052) (lf 32438747504683)) (node (lf 117111478853765) (lf 1135023662652096552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1004399483456716814) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3326251) (lf 6272640660667535507470) (lf 2885804043)) (node (lf 91276186993368266130636814) (lf 13825064976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 14227767342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 1044951123436044330) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253525) (lf 3408225) (lf 6789194542823244169252) (lf 1253525)) (node (lf 34638307680295) (lf 112160387203096) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 9298077853035035983936) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192058063) (lf 1099000917376532542) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 105014031999119) (lf 1008913530458210348) (lf 828755793951522858) (lf 105014031999119)) (node (lf 1126002723126591642) (lf 9298113863140357341214) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711950553) (lf 136354475212896) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 765686707470549000) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 1071947978161569804) (lf 4630618117)) (node (lf 26941055131661) (lf 136347495235600) (lf 1099009158747635772) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 8264961094718503436332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 1004403881905946644) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270329483268) (lf 3211577) (lf 7010591488410552565774) (lf 9887797121270329483268)) (node (lf 62126769446957) (lf 7084261376612771282968) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 9150449851752004452406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 950373882396278832) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159239) (lf 3309933) (lf 1062939679261163556) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 138548666662936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 136352327729216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 1099008066416705644) (lf 7584210993) (lf 7584210993))) (node (node (lf 1351843) (lf 900827140743299136) (lf 801737494722134064) (lf 1351843)) (node (lf 35738356146207) (lf 11543085096) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827019) (lf 950356287525617672) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142774) (lf 7674647250169005228040) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 882802288551657484) (lf 10134560903)) (node (lf 59926403915789) (lf 376848) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 116559775957036) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1071979317867429924) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3195205) (lf 9003074035555431710734) (lf 26939175854093)) (node (lf 131954281685164) (lf 10200875032) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750412365) (lf 7600923351756606799930) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 1071972721737187378) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 101715094446217) (lf 3383707) (lf 801731997163995174) (lf 101715094446217)) (node (lf 66524279021593) (lf 1080950779504082974) (lf 66524279021593) (lf 66524279021593)) (node (lf 103367511432038938879508502) (lf 136352864600136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507191877809) (lf 6493893499862860808200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811084653856798556166) (lf 927853686511222860) (lf 1098975073886765104) (lf 88859811084653856798556166)) (node (lf 35738356260921) (lf 12214255656) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305045) (lf 1071979315988381704) (lf 15101305045) (lf 15101305045)) (node (lf 9187586568371679461560) (lf 7231979435594699227144) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 114354578489356) (lf 40134926082057)) (node (lf 34637904994343) (lf 918844280247222288) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893214411) (lf 1135009369000722478) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 1062965521677123622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422740499) (lf 3440975) (lf 6494001601647080685604) (lf 3422740499)) (node (lf 12013838485) (lf 100065759117336) (lf 12013838485) (lf 12013838485)) (node (lf 53331750363153) (lf 9150593969139103825978) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590605) (lf 122608297689148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627475) (lf 13087473688) (lf 8560226090190170095654) (lf 12550627475)) (node (lf 34638710399019) (lf 9150449838557864919070) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 123159127523406) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 738665109706276872) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338833174537) (lf 1135039060579942512) (lf 8707718984583891894322) (lf 31338833174537)) (node (lf 565315) (lf 918844280247222312) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 14965768204) (lf 1843297) (lf 1843297)) (node (lf 8389500989) (lf 792711602964119564) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1204363) (lf 7584096321) (lf 855774093314916364) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 1008893184392282128) (lf 1044942872669356092) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 15033172008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 122605076447246) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3244337) (lf 6494019603950962294798) (lf 11476885643)) (node (lf 35737416622125) (lf 1117015860944044048) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 1117024657037197358) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465828) (lf 1071972721200316458) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14295408773) (lf 3162467) (lf 8707655926492527198244) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 9150539907251877609496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898653896) (lf 8265096213702441074752) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131957436268750) (lf 1062965523690389572) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1843359) (lf 1335342) (lf 855777391849996330) (lf 1843359)) (node (lf 68723839311917) (lf 123155906297886) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711884953) (lf 138554572243056) (lf 16711884953) (lf 16711884953)) (node (lf 139104664461525) (lf 8707628889501600137224) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 93462515236876) (lf 10000343173)) (node (lf 59926403964965) (lf 1008900880973791248) (lf 8781587032269226901566) (lf 59926403964965)) (node (lf 57729259970569) (lf 102266124582956) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1004393987374891044) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 3326265) (lf 936826793187835918) (lf 25840603766799)) (node (lf 62125695639569) (lf 9297870665461944008728) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858300559) (lf 109963377180726) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1062965522348212272) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 3342703) (lf 8707718976887310499876) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 927828389891735582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 8855355999663247949896) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 792708304429219848) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 7010591507102250238000) (lf 1351717)) (node (lf 34638307647519) (lf 113254932529192) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 1004403881100640264) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 7231952413996934955016) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 1071953475719790604) (lf 11208351879)) (node (lf 130303739125925) (lf 1008908577555300368) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 9298239971626505338924) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 1004399485067329574) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398543) (lf 3342661) (lf 765693304540315668) (lf 44533509398543)) (node (lf 11289920813158002606098) (lf 9150359763266782461976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 105565599039546) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 1004407182856798264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119309428007049) (lf 107215269134352) (lf 8560118003799113007142) (lf 119309428007049)) (node (lf 12416639129) (lf 7084369466302363254814) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 113263388508236) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 7231763262812585050120) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100066766635142) (lf 13691543628) (lf 8560172052492199690288) (lf 100066766635142)) (node (lf 4362592313) (lf 1116994970222805032) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 116009482878988) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 8781505937789120135176) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79791760605869320014209030) (lf 3162407) (lf 134148203708428) (lf 79791760605869320014209030)) (node (lf 61027123601455) (lf 1080973869248479248) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893197963) (lf 1080969471201902638) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 1099000915765919782) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3293521) (lf 7674593222366639472676) (lf 12013707411)) (node (lf 16443187365) (lf 9297996766251510611992) (lf 16443187365) (lf 16443187365)) (node (lf 101553901350691461298454544) (lf 131953878499386) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007368016167116) (lf 122609505796156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14765211796) (lf 918841536971112478) (lf 6789194546121779052586) (lf 14765211796)) (node (lf 67624059232299) (lf 8855337962174994251806) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 9150593983432754987092) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867093) (lf 8560027915313891016712) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940786647049) (lf 1135043453861691459) (lf 1044936275599523896) (lf 26940786647049)) (node (lf 1613893) (lf 1080973869248479272) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 127557509644300) (lf 15101272273) (lf 15101272273)) (node (lf 139104664527069) (lf 1062927584632881164) (lf 139104664527069) (lf 139104664527069)))))))
set_option maxRecDepth 524288 in
private def p39373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c26148828f0e114ae669d929b1f8224a47ec83d71f1606c414183771e964ad604a824107420864956d2af118125160db81ce925321747f589291f9a195469d81b7039e3f9c0248f4b1fc212ac2478259189924a67e6885d1fd6195469d81b71b96373c49492ad128a3e6c1208f4aa55b21747f586551f1634ec94d8fc1036e372c6e7875b1fca4a4c0fc87c3255a3e6c35d822904560e241c580a10b921ffc2f38706a55b21747f58f8b03620d247b58d3b25363f0417c8fb701ea0c4c1bc82db06b222944a888b4925321747f586551f1634ec94d8fc112521d6c3a88fe51fd207e49568f9b050e2eb2956cd3b24ab06dc35d9254a557003c0e749458d761c04114822b0ffe1ff41c4928a92530fc469d82d290bb3e2c1a48f6b1a764a6c0db877d10ba3f344948fe50c964a640e78fe1005214d47a58c490eb64ab2494cfcd0fea34ec94d8fc10f7e18cc1a48f6b03f2198c4a2868908724acc3c38949105a236c4a3882b118a1a149558fb70efa24a495a52b787f2012432b8420a56b34ec95a873b1fcd4ad639286510e061ad43978fe892530d247b5848312523f841fb803b081924a63928d3b253606dc1fc80490cae108c2ef873b1fce24a43118779100a1c02959c52f0a6a3f84958c3f90092195c21149459a764a6c7e087bf0c664aac7db83491ed606dc4928827118624c44a287870f0214bc29a860f0eda3f841fc80490cae10942418fcd12523f9c36d82591e95312e1c1872092533f341878f4b25260e941d4837304820bbc7cd801f0d7608b242ecf8b1a764a6c7e092991fc218fc6258fe50f7e3f040fc866305a21c943428929105a22ec1ac83d5059d20be417885c98970d247b58d3b25323f8429a803b2536192c7a58c4b255931267a58fe11b963f9c255848f04b231242f18548a55f254444652ad9f9a18fc1fb8fc125261fd43de8787128e2524415882d118a236c1d4840d04b209042418fe71f361aec3814c4b9f9a3d2c7f0877d0eb63f9c25587fb091e09646258c490bc6202a955c1b106923dac69d929b1f8203d43b7831305be2294412894325323f8431f85350f7a1e0a1a4cd3b036e01141a48fe70ca2073a453c953114d2ece0da800700960b7c18781e486933d2c1a48f9b008a34ec7e6825925321b2469d81b71fc212ac24781cf1a764a6c7e081b70c2618543258fe5176607e47c592a983c6005c1154349812a09141a48fcc8963158419f44ab896216c425552a388de10c4935d26b02fd34ee69d8fe10cae09847f38fcd1e96096c7cd81cb012a1ab411883491ed64a8c7db82f91fd618e47f587fb1ed600cc04a86ad0462372c95486db126f02d449b884592262112954c3f90906108421292a78b1e4a962f18544a54700cc1fc809503660de407a821f111a209441e8857016a043c241852f08490d2635681b305fa0bdc1818fc11f6e3fac1bc86390ff61dbc10f888d1122209441588c1128622a41d1878106920b7269dcf4b04b63e6c04a82611fce1ab40d98fcd046218ec247803725463edc1bc821f1a762232951c03707ee0bdc17c8f6b1fd614d405a840d2543210494fc94d11b134ee4128d3aa53706dc94c8fe12536003c01480451ed60bc417f8fb71fd63f340da80f50ede14d40878857104a2294170837306f2089c7cd529d812a091405a529ba5323f840db81cf05fa0bc417f86150c5e19447b58fb71fd63f347f380f50a6a06d43b787fb0f0a250c41288a505c20dcc1bc82291f354a660db80490cae073a94bc933252b253443b4d5b80be078a6a2c6c5014208b269dc83d0169248641589210c211c267b08fe901361b0411547058e0a18543844aed8366014414281d695232134068c95710d1033e067801701a1137e5768d5b09be13ac26a8a9095db2bb426f8a7f09b229e2576caed1a7e136c6a24aed89e6139c69d4ac586a60d241aa8ac4869b0d341ab8aeca5273f341f28fc09ab713e427684e11ab5137e5428a8909be29da7d8c7bb0e761fcc6cd4fa19f424a4c7d3828b1f614a4e13a82711fbd3e867c88fa104fe3e62948c1cb023a0c32947c55b0ab24a360b8928b81421722944d28925163e641398f5ca51709f41388f54a5133e9c7ab82891f214a1e31687170e054a162ad8559013202742e4528381361aec1174f63a5064a147b182891f414a1614a828b1ea94a0e7cc8f5d051a3f7a940c6710d6a1c8a473c94111cd49fe7c58fab04de3e6a353c6a70c261a9293ec1f503d23dfa93dc5f10a0a11dc26552658be64992225c459089615d293cc6c10e3949de361822aa4eb0f447275273872e11c63f687eb0c5911ae238855d08d549c61fc853f0ca61092936c0bf24d949be35f86bd0b9149b655980c3157549ae0b78171004d49a648b868d92aa240a345c68d0c061a2a249c4750925499e2f9842d08ee140c2655265885a133a931c5f10a1e1764300526188ee129a92fcf831f4607e47d647218d8208ba38fc7210c3a1c7a92ec5ef0b16048c1aa818b24b7052492cc86912ae217a47ec227045605cc36186c50b910e4646b895311f90e3e1c885c7071d495e35686d4a4ab073c007822aa4a719743578712a4a3191c34e524f8dca1bdc316524d8dce1be4316524b8e621cac91650219fd23f9c3968faa9ef706cc1458377043507160d781c49e933dec01a802f1e913dee810802b1ef5) (ReplayFast.packedGroup 6 0x3fac304873f005201247f080451ed61fd449c48a592a2229249cc5350c7e3f0462f894301ea24e262fc76f12730bc47db4833829220b641988668e7f18247e08fcd104e3fac1a48fab105a3dac49c8fe70c721fec401874307ce0bc47db876f01ea317c7a580330752250c46588310e7d317e32581cd0ed6317a4a5c5c30959250e3c2810f105e252a39fc939105a3dac4138feb0a5e14d47f083f9084a120c39f4939905a3dac3048fc11f9a209c7f581b70ca2073c12f82f11f3624e47db81b306f21dbc07a82e1128622a44a6889091b74b3c452482d8c120bf47e04803900616cc40546099f9a209c7f583491f560f8c7a588db105a1814304863f1fc24a6412f8f9b1272025410e888d104a23047e68feb0fea0ea2416cfcd104e3fac3fa882c976b01842ba482d91b619447a583491f563f341f188271fd64b3496a8bb504be0bdc7cd89391ed606cc04a80330752230446288c7104a20ac416888d128e210c10e80b50c1e120c3c2852f0a6a3f84972c3f908494b561a48fab1f9a0f8c4138feb009201147f08f6b0a6a0ea4462882b128e1ef43c352cd8686209c7db92cd176a011418452cd836a236c1a48fab1f9a0f8c12f8f9b12724b52624c0650ae9236e46d804907f20d247d58fcd07c6209c7f58fe70ff631240e6863925ca120c21292b70a5e163c97382f71f6e1dbc9668784a5cf372c95252e586923eac7e683e3104e3fac7f387fb1892073431c83a9118a231c415882d128e24d436d86dd0c1e4b9239fc8271fd63f347f387fb0c720d247d586db0dba1aa4392873f20423f9496cc6670e35236e1a48fab1f9a0f8c4138feb1fce1fec62481cd0c723d2c7f083f7006e123c96c8f6b05ee3edc3b788db081210e4973882d126a1b74392873f20423f94974c6670d414b9e7f08f4b1fce209c7f5863906923eac7e683e30ff64b647b582f71f6e1dbc4a487bd0f01236e4138feb1f9a3f9c3fd863906923eac46c88db105620b449989490dba4b963c087250e7e40843dc8fe525c7199c34f52e187ee10343c288db25bf24f44a452d9891e00dc1fb87fb0c7214d41d4840d253e2312624cfcd104e3fac94c8bb51fc201147b5853518914b561bc8943255a0e8a967c95111814b364a392c7905623141d452c38daa0b1496d8930976b0d247d581b7039e192c3288fe51fce1cfc105876b1769209e7e692cd06924b3c12f92c71e964b5496183491f560c0c17f82f91ed63f047db803307c606d407a83a11182230c4628825104e20ac452889d10b224a4162834b02154b0e1b992d506924b34967825f258e3eac0db92df01361c841178fe90c3a356c7c581b10cca0bfc17c8fc11f6e0f8c0f892d925854b7e7a583491f563d8406b809306060bfc7b58fc100660f8c05682c9107e4b6e4a9889ca5ab4b341a48fab036e4b541b992df1f164b6c0f1801700be1c847b082811fd14b7e1a48fab036e09ec13c92dd9fd23d8404d8720a5b70d247d581b70c3a19c41178fe901360a047b052d9861e0c4c7c592d783be078400b861d045d4b5696692cf1e960d2412f92c71f5606dc18182ff05f23dac7e08fb700660f8c0da80f50742230446188c5104a209c41588a5124a216449482e102160c3c18986070c1a0d2c1a78f8b0d0a4b4e0f092d18cda3f92967d2cd0caa0d247d581b7039e0c0c17f82f9001e3dac7e08fb707c606d496783a11182209496288a51f160c4c49452cf836e0dcc11352cd86923eac7cd81b312720bfc17c8fc11f6e3f347a583e306f24ad249ccf9b06923eac93f82731272017c7b049399f360d247d581b724fe09d40f186711fd120c64188938a5874b0c16252cb92a221fa964d2af043d4b1e7f387431f554b0e44f81d5110720ac44149238c2220c449152c18dfe4af635b86b90b91250e1a489431f554ace7cd8fab24fe09c41998fd8a5570b1494dc87f12a2226a69dc62d004e077431680270f6a04dc19f49439e96025411b821890bb22043c1c953111d0d2669d81b710ba4aa47cd89431fb21e0c0e7800d03be0ccc7db834906f23f321a4cd3b10ba4aa47cd89431fb206dc3c181cf001a078c3388fe90d5e077c1998fb71e96025418792c706923dac49488a91f9a20ac1208891043d250e42e92c725564af23c1c3491ed619547f58d3b10ba4a64325846b25664a6c7e08fe50f7e18bc30992a91f364b1c7f0803b07ee06dc0f081e30096017c7b0809725824b0c7ec83331f6e03d43b7800b0f06250c41152c1861e0d247b586551fd634ec42e92990c9611ac959929b1f823f943df862f258e4af47ec833325814aa60db92c5039e184c30a92a8a58f34ec0db81b3036a3e6c7db92c5039e184c30a81e105c608a2962c00d001e078c30e822aa55734ec0db837325863e6c11482270c2a4aaa961c3771f994b067db876f12521e0c452894392a2250a95ec3491ed634ec42e92991fc24af47f585350c7e4a6c7e08fcd07ae312432887f5074a231441589470f0e1ee43df8fe50cda1d6c34f52bd86923dac69d929b1f8206dc32a81cf001e0be47a58fb71f9a03d41ba831107ae0b6c452882511820e8412c82411fce3e6c95cc6bb0455217642e8fcc925303d416d470985061c247cd485d9a7624a495c8f9b10ba3fac95e8d3b10ba3fac32a92bf836e4aaa455c82d11554af60db822724ee0be495dc1730725)) (q (ReplayFast.packedGroup 6 0x4b261a48f7d04a63f3218ec3491efa06bc05a831d10811a9604880951f36097495c432781e60dcc029832704ba0e541f686a51ef70b5402946a584ba3e6c7a5809506923df401a8231035e1d6c3a88fe51fd21a9435792c910e50c9e0798053037a0d247be832707061aec7e68fd90456026c7a58f6104a600d47bd87511fd20a5461a4f7b9f9a03cc1b987051ef61fc443b894d07b623141d15271a59621ca7bdc3491efa06bc3528fe50c8a1c0c30e869f0f963fac32081c89b9b00e41798f6a8d4b0d2497e8f7c8c5f06bc0e443279f363d2c1a48f7d1f9a08ec079837300a606bc01a8095064e1c143ad87511fca3fa431b86a4864f0d247be80351f9a08ec079837300a6372c6e787f1064e18bc38186b9129317a42e4462f81e60dcc1a48f7d035e18bc42dc1c90f8b21dc4a688c5074d0c9e04a83491efa00d47e6823b035e1d4437586df1fd20c9c352c6af0f8a087a193c3491efa372c6e786430c6e3f847f2849f0eb61c0a079c3491efa3f34079832584a63d2a087c28306ee086c10c860b000a076a080c6ad0db503ce4a483491efa06bc17a8feb0c820bcc7b58039039221ec48988dd10f224f442d8877129a21044998fcd00a606f46e58dcf1e9637347c586a503de3f94938832505de004401280f30202043c29785351fc20c9c324842308961096334862c864f1854975848308490c961a48f7d05ea3fac32082f31ed600e46e58dcf06c20c9419386a70872112c7bd46a585e63dac7e6894906923df40d782f51fd6190401c81c910ee2534499887312a221fc02981bd1b9e4c0497f93050cb6198c3328fe51fd249c493c822f08fe007c04d84cb05de10b41b086a4a60b06f41a48f7d035e08bc00f809b05de3d84187805103b14bfe7a5888d1f9a0d247be81af1f360254982821d25fe1ab435783771fce3fa47ec875126130fb416a53059f360d2414382831fd23f641f682d5059e1d4413553019e960bcc7b58fcd12920d247be81af05ea3fac3208039039221e449e885b10ee25344628841126621cc4a8888d10fe014c35492eb09064c049828f9b043a0a1c1418fe91fb21ad41f6826b059d4c1635483491efa190435d8fe70ff61b541d4872507aa0b52980c6250c2a0d247be8039037a06bc0028009012a043c7cd852f0a6a1b047f08fe9084a199400881d9061e0bba975c6a906923df432080b5012a3e6c35d92eaa5ab1c9c982494980a60bcc7b58fcd05ea3fac96a83491efa06bc3208039039221e449e894910ee253449993010f763f92983c431004d4b563b683491efa06bc3208039039221e449e894925a94c063b6861f0c2e0d247be864124e21a7c3dc92d58fea1e02938c3491efa190439287550eb63fa47f387fb26093dee7f083f70a6a102a029cfab06923df402981e91f160c8c0de820125a51f16448831d929a21dc0e440539f56014c7bd8323037a077c1b983491efa017c7b08fcd063a21cc43b8951129a223446292711f3609cc04b87c4a4e30d247be824724e13dee0298323037a373430f81e09b9b06f419182ef0032077a6e4c1bd0c3a188c0f3801905dd312e7f48fd911631abc7bd478590ea4b6c1624533837a005c00f81e70c3e0bba029cfab037a3e2c029827924fe09ec13b8f611fd23f6404d8c4a80a73eac029895110e63f3418ec3491efa091c18e82f51fd50df61a48f7d006a3d2a18ec1af0c82070a029cf8b1f560d0c16c81bd06923df40d7887f111a0bcc17a8f6b1f9a3fac123930125aa3e6c97f837f06ee0df43fa83491efa06bc01c81c110f224f44a486411b9a3724983821d0c16183c35981d503ae1e043c280530f5214cc18e85ab116225544865307812a3d2a96ac3491efa06bc7d58fcd048e00e40e08877129a24cc32093090d821aec96a9306a6130d247be81af1f563f341238039038221dc4a688411e964c0c7b0809b045d4c1e7f38fe920424c1635586d4a607024c06b80aca6030d247be81af1f56091c7b58039038221dc4a688c51f160dcc97f92711f354bfe446887f04360864305800503ad49c61b983831fb20f641d0482b90ee253446283a08f8b06bc11982188c0f02541a48f7d006a06bc4398607043a18140e4460790e60d247be80351fb206bc448882b11521f147c581c90382181c32081eb1fd63f047e6837705ea3edc18b82dc8f8b21cc1a48f7d006a3f6497f8fe524e207947db43358e9a1a820f2c66d03720d247be81af1b96373c0e4862f0c7a19043218fe71fd63f843ba83f90c5a1b8c34f86a10f8a112c19a806303c949c697f8fe50cda06e443983491efa00d40d783810392181c317863d0c82190c16e82e11fce3fac7f0830f062203d40f28fc11ed600343e592710dea1a7a97fc87306923df401a92fd835e18dc0e452fb80ca07923edc04724e11f4e3e9855f0fb5227e44f8927929a249a97cc17902ee009a97bcf610ce2017c0f352f58e8e1a12979c6670d6a1d3438d52f1836621fc44681d7000a087241fc953107d4bbe3a18fe6a5db179440252eb9fce1fec36d4aed9122220c5764825911a2094973c8c107414b563fd8fe69047208c00552cf84fe0b12966c1b106260b7262fc87f12a2226c16149398ca21c020cbc1970191209e39986848c131b0c2e444a5929a24ca24fc4a5093e17221a4c3491f56182439fcf4b049a3f32304cfcd104e) (q (ReplayFast.packedGroup 6 0x21a40c352938afe148c94952fb8f624bde2cd869b0fb14bd634d876aa5df0b8c19d52dd8fd24b6e2f286f1100d4b4e3d8813525a30b8c1b0833aa5930bd41c952c7885a11ba959c5ef076205a40c349038892238e481895511c54a4e29d814524ff240c4aa8860a04303040774feb8f121e543164fc180d203ba468c86912ae23427bdc79d0b221f527a5c5850bf52ec62c785e30a8522362ef840f0a8521fe1aa858b029121de33a86730ae9216e360871a905718cc3dd86848f0b06e433a92fa8e7f189c30e805903c5182e4528872864b191434f41e58c8a1c0a079c72f0e21014e0298fc106923df40798fab03fa216c39f81e524fe098c5d641e590563d8442d8f8b064a1cfc0f2887312a221fc0298fc106923df40798fab03fa06f40d7860b01363f643908fe904f619943c281d507aa0c3c1e5482b90b63e2c0298fc101e63eac13c8f4b07d220aa42dc3250e7e07944398951111a06f41a48f7d035e216c7ec83331b9214cc43b822f1ec23e6c0e48fe90ce2078243bc05f03bd1cfe079873f1f5520ae0298fc106923df40798fab03fa20aa42dc0531f8203cc7d583dd06923df40fe860b1f3608cc13881e510ea254c44e82c510b61cdc7f4485b80a63f041a48f7d01e63eac0fe860b1f3609c41ee823303ca21d44a9889d058a4bbc33880f31f56182c7cd827100a63f041ee83491efa08cc0fe81e510ea254c44e82c50e4a1ad438d460b80a63f040798fab07ba0d247be81fd0c161e147b08f4b1057092406b81e510560b0a3c2c32500a63f041a48f7d01e63eac0fe81bd01364a0c1138721046240843c281e490574b6c43a460b864a03cc7d581bd04fe09f496e432580a63f041a48f7d01e63eac1b983251fb20f747e6824710560792303c3150cca216a0f2c0531f820d247be80f31f5607f40f2432586e6014c7e083491efa03cc7d581fd035e0e0c7cd823303ca21cc4a8888d064a3fa413a86af04350c960298fc106923df47e680f31f563e6c11983e303fa079443b894d118a0e8c3f8887512a624944398951111a181c302860b0d5a3f9c5d8826306492ec60298fc106923df40798fab03fa1c943a68fe50e131f0c342460781e63eac1a48f7d1f3608cc0de81af043e086c04b927f25664bda192c0531f820d247be80f31f5607f435486050c161ab47f387010c9a19147f58fe50f7e4bd2079cfcd064a181c02992930e1203cc1f88bb09b971cbc3424c4b8ce21c6a5d7c09f0b91181e38480531f820d247be81eb040a3e2c3038fe4916f193440247098e124b247a547098e120b8c45b83d50e120dcc5d78fcd10560792617c59b0ae92ebe0298fc1037a0d247be81eb040a4b4c7c548b79fb203cc0298fc11f9a0f5c620488f8d7608a2384cfd901e6014c7e081bd06923df438481eb040a223c7c58fe51f360df47b082891f9a0c941bb8c2e8e133f6407987091f363f341928377175d1c267ec80f3037a0d247be870904521aec7a582571fcd1c2607981bd175a089c1148709002e18740f18f8a911f03cc0298fc1037a0d247be81eb04523e2c30e888e864b0d241928f7c916315cc0b0488f844e005c0f14607837a0ccc33681e0863b1ad413541c98d5e0a3404b821c81e703cc7c581c900be372c7cd82311f9a0c740f2887312a222340de81e303be19c41998c4a86fb19b46ad431d80a63f040de83491efa081496881e2839303cc7c58dcb1f363d840e48289051a0df47ec41c99b963e6c04b80f31f1608c41a48f7d035e3f3418e81c903ca21cc4a8888d043a1abc1becfe90ce222c20f2c3491efa06bc0f241c984620d247be81af03910c760298fc106923df47e680f31f16372c7cd8231035e08147f2866d116207267ec8377043222344a886071e9503ce6e58f9b0462014c7e083491efa07ac07981c91ec2014414281af06fa075c301860b03860c74975437d835e21fc440895112a621cc44781c30c0a4baa079c3491efa07ac11881af1fb20c547e680f312a221cc0f2c37d038107260298fc106923df40f58f7b1b963e6c0e48fe903ca08c40298fc106923df494988b71fca1d5496c4dcda58e21da0e4c0531f820d247be81eb046206bc35782870cca37340ea8951110221cc4a9888f043a000c0e452f180ba15d27bdc30f07e23dea463c93d118d22de0d786370f86070c1ac887512a622da0f2c1e51e954bae04b828504393dee0c983d09b9b0a1c33292f0916306f419981e083cb1aa46e58f9b04620d247be81af006a02546e68fe70d6a3f347f481c910e62544446821f043a22c41b982871fb23e2c1998dc8839308c40298fc106923df40d781c9038218dc0f58fe503ca3e2a7b5c5d70a8937361a48dcb0d9209aa6e5cf4b1f9a08c412e8fe70fee0d247be81af0c7a00d40298fcd039221dc4a688c525260ea242dc1af03d60a440ea46a5813608aa193c5e91009043e2f0880481e721fc446810e80a70d247be80531fce03cc12a8fcc81e7014c7f383491efa0bd47f5864101e60dcc0d78fcd0ff6216c1a48dcd1ef90c76957887280a703cc02981730639014e079837300a60d247be81af071a0e1c7e68f9b1fb20bcc17a823b1ed63fac01c8641039221cc43b8951129a223446288b11fd21d441d083d51ef50c7602981bd06923df46e58dcf064e120c24f8fe11e96190c01e86a525920c7246ec91311b9) (ReplayFast.packedGroup 6 0x20129e3c47b09514f1621484b6a78719343804955826e25529e0c5970c014efe26493bd8aba18029ddc8ef12094ee609087a4a76f0b9408153b592161a129d9c65308414ec623b84c8a75f16a425b539f8c6e071293ed27d0a91014e0298349060d4d062ca8600a6631924210532ba4fe050a97ec5d70b1a1802975c82310ad4b863f48392a5af0b8c19b52d58ade1f62962c04708414ad624e85c8a50f192420e527da56e0c3293ac42d08cd2ece1a5932a9483016c2ba49578c9a193c3e8856f08cd2556099802692a717b49cf44158a4e10524a8c6b5250d253e31f92e0929b06e45d9494183664ad247ec1bb11f924fe2bd9340927b161497e40f38cba03ca498c5f524e924b61578a408bd717ac998492983764b5a48fc63125a9223e0dd888e86a706c4975434d86a60d32489c1f324f924460da8928921f06ec96241898bde062216fc1b505bd0b760da82dc85c306d417042db836a0b6a0ebc1b103ad076e0d881da83ab06c40ea421d8366087210cc1b30431087e0d9821e843706cc10d422183660882204c3f70811102e1fb840a881b0fdc20641c3835e070a25bc5ed096d14ee291853a8a6f148c29b418d8bde06320c2c5ef0309062e2f7818a897b17b425e44bb8bda12ea25cc5ed0971071e0d781c6838306bc0e0400b929a002a42cc94d10b120e64a688389173253445c48d792a6235a461c953118521d64a98874921b254c49848ef928223ba428c94110a1222e4a0888a8aaf253c2ab482992aa20a207dc95501f523b64aa88ec90ab255c42a48cf919e24fa485c8cf1259237e46788de91ff244c47f484b9226212a41dc913107522ee49e88ba8c232544308482392a2208a308c91f0c2116ae48885aa9213243c2d54855921616aa414c90d0b55155e484855681f7215407d400b9052002a9d6c66303b306c40ec53ab8256061e2f78186a75316142fdc5eb0bf54c762c785df26394dd62cf93749763149c5d841c983660722352c1bb0d49356e0dc8d5aa50706ec94152798ce249e293bc1bb24ed1c860dd8720883b0fe420e442387f2108a3bdc52b0ef5040e296810283cf06e40f342278376089a300c5f10c01078e0dc81e283c306e40f041df8372077a2a4c5270a91150e29385428a8f149c2a3448187fa120220fc3f9083d10861fc8420899717cc265443787f610da117c1bb045d08a60dd8228845b06ec116422b837608aa266c5f3099913262f984c8899f17cc26744d18be613427bec3491ef93ede0298fb685df06f4177437d83720df26a2c1bb1a894aa612d92a8a4c71654931534189da4d029d3c043010920063ea87d326aa1eb440053a58b361a6c3eb41998bea066299dc5e90f324cec3e945458b2215129d1c5e90b361e643ea87d3100a1ebc34c93808a8b178c29381210a894836907853524194e862178574a73f06142d484b68a8b1e742a2532b824e3d2e2c285eb02924cac7a5539d88ee12b29cdc59b0d361f429ccc5e90f324d54402880b90164e029a6c5e30a4e04849a653978cd21a8a405c6eb0f42202a9cac5f3085a15d29c9cf45206607ec83c53918cf211229c7c4530ae94e361a581272525236636b84a5894a23629c5c77d0fa54cd62f89334a713192c35053878bde048c0c353858f321f52228c45101194e0e4318148a6df4dbc63153818fce1f9431648e5929e23929bfc6eb0dbe18b29bec5db26894dee631881d18b922a64a688a8a6f31bc440153778f621e641b087d4a6eb1ec41b387d8a6e71e641b687d2a6e31b2440353418d0201d4200844891c3164c9a0454191e6238229cc5230a7110562a0931d082a1c0a9b7c81b18c14db607788e5129e213a9b5c429088d4cb62c8932ca6d319444015367836e0c1a0e7c307039e0c22459c8b3063d4d063d19340a6cb19143165363824605129b0c0710291073e02281cea6bf239c43248d581e2214e46a8852a6bb218c42748f392ae23ca9adc7e926b31e6440252b98fd24c02520c2bd0576290256cc07100ea2b620a5c1bb257105060a5854d0281219e43385ed0972235447d48d390c6234a996c52726594c76293931c911b149c44653578ac215cc3ea53558f5e1a3c3e8532d8f2e4cb29a9d16b091640ca9a0c5270bc24d0292fd153041e497a8a7c2a7229d226628592648f27250444c43398f2618b219bc3370ae60ce29a8c5b30b6a0e4a9a7c5230efe14ea9a6c7a30a894d2e21a8088a693130c06752a78a4e4a9a9a3c523080214da457c957115d4a9629392a4a68b17c428a85950c0123e64a088f8a68701cc0a4410f8f46043a9a0c11b0a894cfe29585c8a67b19b4350533b8d1e200499cc7e510094cde3d887d4a66b1764289860090031a54400862ca66701cc0a148018dbe1f9c40053318b0213dc2fd532f80aa0222996c5e10a893dae2938f6a90e3235443848b3929e22ca995c91910c7253c43153298f5e1eb431653278bd24bfe3f48804928f25344a352fd8bd605a42fd891512ae048c1de92fc90d34bfc43453258c8a1a82991c28d23a94c8629385df0a894c7e2938544a63b103c2a0531b8a4e150298cc5e910014c5e35a874d03c94c5692c8144a627048c959408f886215d2046c08d001a023a988c5db10090cd6333864506694c3e0398444a61b1e343cd862ca6170b8c1c753058bd2201a980c2e307254bfe4ab8914a5fb)))) (q (q (ReplayFast.packedGroup 6 0x155c2d384b6a94b493440354a38b6616d41ca54a188fe009a446c58f111951e627b9478a93f1a1ca4ec90b10f9526e2f294998dfa201aa4bc68700f624ae41d892aa92b130c28d549388ea12e2a48c2a120a5523e40c8b30a91b1bcc4034b63824e2d8aa45c06908d152263118702a777174420093baa7ff10a49ff5487a52a2102a42cd05101e33eaa3fd47f290e52148c082532071521e1198249048e40faa42c23b047a414aa3fd47f223240641209104a8ff51fc80b824d2211520e119824b048e469aa40c23b047e474aa3fc237046a407207ec0fd0271463e8eb90610482463aa3ec3bf07722dc2a3bc58328ed4c560919315270d51ee02392e4a8f301cc7a553ff80e64ffaa3bc57d0b162c72a3ac5d10a75117e22f844f0ae935fe33586690ae92c7e58f85851afd51ce47684969697191c5a5547190322e926e6cdcd038551be2fa83d2828b049c0a2546d880214e293bc39324ee0e3a5b1c12316c52ec6112862c8f071e0c44e4417885a142c237411f882e047c5d8546b8d360dac97b87d30ade1e6c237945da8ba119aa34c7a11005519e3789260a8cb0f0c1719350a8c71c2c3b152fb86ca4beaa2fc68f0fa550c64349458a6b3179437884a698b7166c34d846698b3003c0434c3986ca4cda61bc09b004d30ce1e183f4969719144014b49855a03ba56ec4c30a392b6e360822a92731aec49c495b988206a44ad4a3f8eba18024cbc5b10c01256e9ac8c4112b62d224cac79907ea2574401495b95b628fc4ad8ae1148a4ae4a18812318c6265c61f8169270e0ef461a495b92b6265251fcadb18722b7451f8c37132a316c0ce8b4b024630cca27899790da218ca324995932a31644cb836b267530e65708c5712b62914a18946318c230e42e585e928b2519c26992db0de2170c40184a70efa517a61cc123122a24640688863187251965db936186ae4d82a31d4310fd217a463092db264e519c48a80d128c60eaca325467a8b213c462654658246062c05f8c34a8c705cc1c98c4385f605fa4adc95b18c125763ad87d292b71e641b587d310061a6c3ac86f1176e02344ad8ad900a613c427b8c4292b7256c4ae933aa8c317a49ad545d80864b92a23c3fd0b915106a208c5c969331745a4944198ca30b64078c6296932d245704bad80ea03ba5a4cc412862315c6208adb175a2d246168c5c988b0ffc2544c2d8b9630b452285cb188e30fc27b893d186930b61b283c307ea0a6c5db8a4500e2311c61a84f70bd602fc48e885301dd2d26620943118ae29145a48c37188a048c0398c332882513a5a4cc410b96311c27b80730bd62d2448a891d01a2214c0918c4128ba30b41fa83ab288d30b614d8c2d01dd5176091944f18692eb66209359175a1ec41b292f718c12eb6620943118ae2b6c5228c5d0246166c9ac8c410b96318434d8bad09a651741b592f70fa615bc3be846728bf0ffc29b890101a230fc9d58c3aa8bb1a6c2cd817306d64bdc3e9856f0efa119c2378653008601a4972932b0bce516e082817e975b1a6c62085cb0b362d24a2c92f70fa6245448b856f0efa0344346853707fe11b40348c3b02462ecca278baca8b3172c2fd544b8b9617aaa24c0d1122a17aa9accc4103524d6462e544190da218c0a4834b176d4d66570944b18ae3104a20944915b6172ca188c47148a01cc2f5891910c617a40918143020a05fc2e39358a8af05cc0bf5455855a02fc077545388024872a28c0d12755513e1df944d817e062a5a4c34316922edaa24d44918ba166ca25c81918c54bbe2b0855f07864bbaa19c3bd031130e6a198c39187a05a41dd9386a8933104a208c5d103251249bb8c62a8932b8456d944918ae2914a188c3b187e172c27d8169077617ec4349386a89317a49ad8c62a5730f0c0b992b8a88f062c616c0bf1859511632694438d6a18b2a20cc6510263172a1fc07106ae3d2aa1ed2a9071d50ee00785e724d550e69508408a80f0304a0384b8a86f0614a1ac16302fd50ce0ce8b4c969301c47a58bb3024606745a45431833a2d3a075c0c101d550be060818498a700340f34adba85e2b6c2c28c52a85f15fc2bc8adca85b01c45d9542b8c9e1082a14c4370ae9509e06093c4a77714dc9dd8498a81350240c2542580c210daa11c6530839508648a85faa83f10b4264485588ea2152a0ec5c50959506e211864f0959506621493f0a4c3141c930541790d217eaa0ac2ed0ef5504e2ae857102c1504632b92e4a81f13c42fd540ba81614eaa06c53928171a3448b85faa813154c25b5371a6e2125a9d5c3bb02d24eaaa03c5a903095016216851aa8071ad438154018fd2201a433c1230182219c0a24903880217444818538a7ff048c060814327ab218c9ea53fd8a164f329fdc42901824fec9ea532ba65614ea9fdc8e5088d4fe62a98148a7ef170c25753b58086021a45fd3b5117d4fae0b987e927d54fd63cc87d2a7e7015404353f18182254a9f7c8f910dd023e02e808ea7db4e042e453eb900e20142e4864d0d721c0a9f4c65310054f9e93f8140a7cb11e431653e38f660b9c3bd53e18c5a4f7e23e871509914f762ee9344a7b705d40cc53d987fe119a9ebc61f0f494ede22488e391c614da099c133276d4f5643688f712a54f4e2ee93c0a7a31e5c40153cf8b1e4d32262d26f098a12029e6c42d09954f2e9aa93c9a702) (q (ReplayFast.packedGroup 6 0x548413295372a7238daa90c5f32a7a4a0471bce372a4238fc1008e74aa4307d40f48e509c6f391c75e81ef1cbd210e71795210fee54bca9e85551c5e54843fb952f2b3a38dc6f68eb901b2210a71bce2f1c6e035c421552f9d823bac104820b03e237547948e7900b2199c0f14e37aa5e37cc0f88de4908738bca9085f30e3e1c94118856b0ada024ca978e37006602b44218845118e22841d0837328de0cf417c8ec7059209e43fa8e7e9d8f1fd47634e379c6e55ec71a87f506063b1a71bce370fea0c0c779557b841607c473a8e310fee1fd43a683031e6d54be2f99539250209a2a90ceaf1dba07c41048e692aea370aa8fc5b90b5a5232717d58b2a3e566ca978a3b0be616ec2fa85ad2a42033c1f795311c36387c2dc856b0b5a156c71788050faa55eaacdd51f2b330fc4ac5552f8be617d4067952eab2f38fc13d8e56aa5f54bc136951f2b1608c4acb85f30bea2d1460880c51795565e1ea8e0d1c2e543c43e887512162274acd80e52b32388c712959d07de38b4acb8e1aab3b17cc3a7871eab3717cc16582c30e4a1c7c716870f182156662f985f101c203946d58e230eb2557aacbc6370cba1ccc384554581aa02b2a8fc5b90b76547c1c982e32a8a3bdc1b9958b07aa54bc11885ad0742231494a950f2b06393aacac0d5009a01e25ebcbd71795564e5a28bd7877e2f5aa8fd5230be617d4ac980cf144e547c7105593aa4617d4a8c8e212b2a564c50c55958be602fc0628a2eab2717cc2fa8b3eab23563c70982951d41563e14582891c5955ee3fa87bd184d34ee1b5938485cb15ac2b6833b05ca0b9c69d5271a4e2543aaacd2712aa50f5eaac8eaf07ae3aaaabcd58f2af209fcabd5579aaf23ac2ac7ce2d1e2a09f4761558d8c821dbc3c0558b8b7616b4ac3817eab1323043fa83a6aaff55fc43d55878be217d408b81acab0b0bf40bf558385ee05faac0c1e3003a18b2abfc845015955f60ee833caa7f013ca9f557b852a0a4470b950d1cbd55e6140827b1c4254347355577877a2de2abac0592ae719c40f15571862a0752ab7c81f102a3662ab6c5f5076e0ebc5b8556b809e0762ab4c81d10223662ab3c3e71ded559613982791cb5558e392871eaac354e46f24b3f817e030c59f55158be617d4a8a555f88c61472aaec5f30e3d556e1af81acaab30f641ee8edcaa8f21f44189546aaaf1abc10e55558e661974343555380a20a4ca9f5551819e3882aa7c3f12a7555363559546aa97396c0e48e0eaa7717d4a9d83d0aa93016401355478e521fdc36a554597962f5c2fa83bf1689548e5f19523077a2f2aaa1c3bb18f155062f987510e3d54fe33281d6aa7b17cc3a6871eaa7754941e74c718be617d45ae8c930182295a5a8c5f30bea2d4463880c1148d2fe6374862c97ef2ff45fc84d717ed54e62f9951d8d825472a9bc5f30d82199c391553586ba0cfaa99c09b0e4154bea9185f30bea30445e580c52a5d54c6181817eaa5f033c6ee552d819e385aa95c91528b154962dd85b92a4954a61d58394aa4f1f643ea868f261951662bc9458aa4b0b8c1cb5521aa42548e2fa8b44aa4317cc0608c10aa3f17cc2fa8b3901822efaa8ec6710e45546e17c833aaa3317cc2fa80ceaa2f242c444551580aa032aa89cde904b637b2a7bc09704e653dc16155118ce2356aa87c035038154362f985f50136017c06945558aaa3b9c75582011c91542e2cf87d88aab155475e82051c8d15560fe820b1ca10c6e18d820504063f6a18dd13d041e3de218cc31b0aaa0c62a84c201040e3e8aa83c59b0b3e022aa82c03708124a84057550380ca017c26555018d76097435254ff8cba53faa7cc09529f153fe31b949f29f91c7635a86710e9e1c72a7ec035038953ee22b92b6a9f31abc13a82c729ef1e0c10e529b80a2198c13c82c72536075a271c70f09c612e2a7ac5910bc21e5c98d54f38e2e10cc26454f18bbe11dc28386ed0832129a9f6c5e527d953be22e86490086108a075c4db01d54eee2bd93baa9db179c0bf54eba0a6446412b91d2a9d309b411452cd8ede4b32a73c0430c92117421054e58d76194412f8702a9c70b3438d54e18232150aa6fd4df225244040fb8f7ea9bf537c0f582031f19537e7e181ed22bd52be2b7855f295d4fa632793e8a95f146c2334f839f0608040fa820d1edd3e0ea57820703de3e0aa57d4af1ee55376890825320c1536ea6d91a5226a08cc8e854dba9b608d41239110a9b7447411d9188a9b3536489a907904924742a6cd4d920b6091c81254d984a6093488e54d7a9ae44cc11e9076a9af090411d9022a9ab468c8228253221d534e18680ff81fe0bbaa59d4d3296640fc11f901ca9670914a5954d3a0f644dc11e91a6a9a35344120825322255346824823b204d070e0f781c2a99f091491354cd83de07d488c43258e9a0c92a65c18f01320322a64d4c9299646c41209080a997090c12c9040a993485c8cf824520e5531e0a98084a98b19444a254c38e8a1a1a38ec4c30e3953060dc81e7003a4932a05c579281552fe3e19064a97b214c48e54bb8af250c2a5cc5050c0152de5a5869ea96b44cc83b8249239d52ce12b9108a9631b0411454af83f643daa56c4b92957168c2fd54a98ed6130c3b154a78c2a1c72a39d473122d169e43788f910da17bc2d3535f8b1619f4039814926be11222d3c0c10852) (ReplayFast.packedGroup 6 0x323670d8e0d040a080c71295a11b5531aea8c8e2f0be631ac166871f1bca323412d8c711c363ae47074c8d9c5e17cc166871f1bca0b241188c8d18e2384c3578ddd1c5b0f5404a821d1126231c1d1837724a532361ea82311c5a39ec7508c8d04c23ccc35683531126231c1d1837707e23c526f2cde51d8e38b473d82851d413b1e7638293050e384a763ce0f051a396a6f2c23104b609746468ec71c7e39e46f2863d0d5600d4aa3862e9d8f0a4c70d8eb983d63832646ce7b1dde07ac72b4c6baa3238bc70b8eab1cbe07e475e8c6b05260a1476195371d0531ae7558e2f1cbe07e475e82c90be617c46358ec30e3e1d4ca8f8eb91922326c2728a5498d7546470b8e5f00a23aac717855507aa0b2411885bb0b5a199464681c91d06097c0bf8e5f1d5616e42b5856d0b5a0bdc1818ea7067a20241898c6a991b22444498883118e076c1d1830f062a0dcca378eb0914f026ca8a47838ad615b4a9a42c99d8e32341648e2f1c3e3abc3c1955b2a363bdcab3952d114d1e0e75795a30f063b72aadcc8d1d5e0b2470f8e2f06ba559caad95872adb017c0ef55679c5e16ec2dc8ef72a5a3b7c1c9839504460bc4a8695151b6154b613b82711cd254347464ec7991a0b2471785bb0b723b1caa1952d2a32383c0f881e91c3638341ae82f12ab638841c982771dbd556e178835d0b7616e42fa83d32b3a0e5aaa5c5b90ad617d49f1877b05d60f4aa96c5f50be63234164952caa8717cc2fa952d2a32550c712866d03c2078c1ae80591c3608246d555438416083470d8dab06ba210aa9ec3d904ee3202a9dccdf104b55b4412551b991a38bc2fa83cf2a76088ca8695152b3a36c472f8db903da391a6d8cdb103d207cc6d64db19b6207fc71f4ec7991a0b242f985f10bea033c70b8ec707a2546c1f1955b1c35546e71782c9191a17d42f980cf1c2e3204940c2a5054e29d2763ce171c420f647638c8104ee55e4a9c8e0e9d8f388470982711901323664682cd2b15323616485f30bea1c7c6468ec7019e387c71687f71c520974709828b24a70fc47104ec78be23b1c6998f17902e364a763c5f1102a552a646cca30be2204c64e42c9859231c263dc5f30bea29445ab80c119190f5e63d80c114910b261648ec71dee0f5c2f992531d220a341428f151cd64a0478b5253a4a63bda980c6ab0dad494e12e8f178fee3c4a763c3d7059217cc638829505123b1c166871f1e163a8412e87f71e653b1e2fa8ec716f255b41d98e3716cd3b1e2f983b71c7b031468e482598f217d41d88b5c87af0b2411885bb0b723b1c1ca93011c7a3ac47578e831dbe0ddc04b88a704320f5c4124e3d85923b1c98085bb0b720e5471e8edf114e0f5c1fa8c809dbf17d45ae954318d938f61648e2f1dee38f473581f103d23b7c72782ff1e2d38f61648ec71d223bdc71782312a363c540e48891115238f478bc7f51e2d3b3e25a92529c7b54f42aa8e4f06020bd410081ff1c7a3b3c4a080f506f20c3c16d553d8ad615b417f82f906763cbaa8dcef71c5e17cc2b5856d2a424a043388f1303c21fec78b82ff2a354c06980827d04e63a42980ceb105123a0a797ceb11dbe07c4104820b128239aa763c2c9017238bc2f8959d0aaa5484abc8ec706d6320440b8c9c9d8f17c464e880f194d229e1ae88a71d623abc1ed8c809c6f16ec2dc9300914f32041f09566859338bc2fa82c907a20f3ca9d830f06e60b8c79783292b3a38dca9b8ec72b0e229c72f8e7b07ce0a0464048a7914e09e471ac3e71901229e0288ea71d8654f414986650602076c71a8881114e2442ac3ce4d1d5e07a47344ec7859254ec79785bb0b5a097479b830102fd38de71b825d2a5e3b1c0f795a71e053cbe1648f2eaaf755ec10782031ca155ee6e882051b59559601f80889e5f54ec2fa83d1079e0b8c797554b902634b2797d5872b3a0c12779c66d2b0115562aa8f2f2a963aac0f582031de53cbe2aa95651c8d0b2671782c907de3cbc14d85552a96559672481f1041238fcad08dacaa9707a40fe81ff1cca56846df4f2f87de0b24aa58f2f07e2391aaa5c3f11d553cbe71781eb04060fc4779c5551cbe56846dc4ecb80b2078a763ce4d0fee39524a0c1e103be19b402c8dd0908701640ef42c98b7616e42fa959d05920d74178839707a50b2671782c91dba0fc475795a30f0707c473442c9ab3a210c1ea957b04c20b247638e831d8637b417c828d1d4e0de44a042c98fea56741648eef1be63a24779828112820be41bc8eca859356742dd80b90b6e028c0e58e2f046207c4104820b0f063cbc73d8de52a96559439b80d705913cbe02c8f2e8f0736a46eb8db501ae0a0439b81c905931e0c1644f2f836e16ec0ef81e30c4219b40138f2f060604caabdd59d1c5e16ec2dc856b0ada3cdc17c839728de0cf4acd95a507e255eaacece2f04be096cace952f1e6e0bfcad1957b2b365696104820b2b4a01640f1866d2b4f1fdc79455a58fee3752ad1ceaf1dba08241058dc31e06568602c959f8cda078a79bcf371e1e1fcc783559dab3a3abc78381f10fe63b7417f8f0eab3b55ec0f88f3705fe566e3fb8eea9e6f1fdc3fa8f36aaf71fdc760484387aa38bc2f985bb0b7217d438f82cd10860d741e9952105e20bfc1cb825f2a6e54e4a978f2f03ea54f67638eae9e5f3c0c3fa8f2eaa5f39a43fb8e78aa43))) (q (ReplayFast.packedGroup 6 0x3c546fc8253186a0a4c0ef8e6a9bbb0b2471486bb2b3208ac00794c52a0253e47898f331c1a094c6ee4f339c52550416486bb0456566400794c529f23c4c799829518e13cce70382531cad3c4ea808f329c533c4ca8c8e291e67387c6388295051e3c2ca9c8e689c53546478993871c5231c414a828f1e6654e473c5387aa32566478994f90b5a16e4403825904aa4e1c3fb8ca8a70f377414a828f2ac2395c9548e7a9e2716b42dc88072b320b2477b8f130fee4e1c63255138d821a92a7cc2c9186a0b242fa8b4f05920ef41df8c3f1c6e30ea9c3cdf9270e3bdaa37c5f51dbe51f45b353b985ee0e4a9c3c2591e2538b61138229001e3c42702c5f30bea2e3e05f80c3171d37867168df71bc2095470252ada7720c1a929c1bd03760e5a797cf2f1d1a08fc7834f2f8476095474e4f238d8e18b26e2c2e307a136ae6e28daa9dcf18741154e758b7616e42fa8ee307253996a4e86849ca306ec1168625004d39267838eaf0496393271fce491c7e39440f58e749c7f07e41028e3e9c93399477381ef1c913c4630a89449dd7207467d4ee386520f42761c3291d7b19b40f04eb99d6237b46fb82471bc13ac67588e47049a3932758c24904a63aba755c83911213a9e1ea958a9cff05a49c34e5f8c96396e02089449c5b38b412b82531e0d36feabd8dbf1c9138d643d883b00f136fe6df82071dcd38c603d883b10f538be30e87029c5b393412c8e549c4b08dca7c4dd19b8607fc7264dc59b8a37440ff8e509b8b08046e24db98be617c4aaf4d5d8be616dc2f885ad09a6121c2538d5d1aca13746a04dad9c4a36b472382031b7136b610481fd1b5938967558e4903fe36fa70dc4630111384e46288a905b937564078d2c9b6355fc3174dab9c8e36e41038ebc928319b40f34931944a0ec453248a7914e3aac72381eb1cbd229e4538e3f03fa3992453c1f103d239221d1c05903cd0b9664e881719510b2671782e5114e0e8c16485bb0b5a54c449848a7914e0e8c16485bb0b7216b44a0946f1b560be41cb825f1b6136ae1648daa928338bc16482e50746229c4a0829b0b7616e42d68f2f1dbe32a41c9839505f2097c404494185fe36aa453c3a305ca0a6c1648e2f0b7616b4ac5835d1282550c4538dd502fd383e02c80849bab0c0c6d54db1900e32a2453c28104e6229ca9c86711d12078c10480591b69229e77788a7041237524a0d58b06ba0e8c164856b0ada0cf417c89411b5716e42d688051951250671782e52b160d741d1856d0ad60cf417c82c912630a9c2dc85ad100a2aba453cf2b04163bba1d1c2e5053638bc2aa95211282561c1d1835d114e07a4acb8e34914f38bc172829b0aaa0e8c1ae89411b62561ca908e7b114e38d21d1ce2f05ca0a6c4a095872a42155416482310bea24c40f48e7b1b560f4473583d9074536ae1728e2f128224c40f4829b2a4239ecac38555059208c41ea8dab0745229e14082751c1e229c72d43a38b7616e4735827f1dbe0dcc1c983a305ea0bcc4628e7f1c624a5432080390c5d24c671782e512820a6cac395210aaa0b242dd85b90b5a565c71f89311b56393c76f8ca91baf0e4c17a8804926354f44984dab85360fbc2aa49419b5607840ef866d00b225047288dc5841a36b24a0c20103fe25026d5c29b0aaa0d741948e37104a393c10081ff1b55182e305862e9b573c44ad08dc485cb0b94ac54ceb86f2087c95683a6904b17d4412953b126b55dc64042e585ca0fcc49a82e506ba0b2471785f31d861c7c63d8e5f2a3e33440e98ca898f719c40f0493585ca0fcc49a4c778e6a328a635cca71946206464e49358be617d40678e1718e20a541f78eb085cb0b2471785f32a320b9470f8eaf059a1c7c78589351c363a3249ac5f30e3e3c2c76e823104b609747268dab03d639a2172d51907aa0b24717823118d60b9470b85551d5631dc7618ceb1d7a083c6dc805903be31ec741825f1d82247c49a88c7075133ae1728c771d8638bc2aa95191c2e31ac1ea82c9046219b40f081e300b236e463d9513012600ac06a8cea9b9f1f5434f4ceb875202b442288c898f7072444988c707460ddc1bc8eb106663a9a63bc2e52a32385c63582c90be617d438f95390ce23a0c0f095252a3e0fd41998ea706f233ac63b80c516dd0b9663581b92a320b2471785f30b7616dc166871f1b9e31ec7098eef1cae072c17280a31e56083c6eb805903be078c0428621004e044409942e58cda078c00e8017001a07842f9871f037216e42db81cd04c21a7c363930d2b02552c1724e13aa3231ac71782c91b9e17cc166871f046238947098ddd0d5e38b4ac792529c4b38bc164951918d6373c6388295051a0fc47484c7b9c5e0b246e785f3059a1c7c0df8c8d1bca389463d82051c363a6263dce891dce0a343978c7a9c4b38bc2f982cd0e3e379433681e300b238941018e1b1d1138966da8e1b851a31c26f2cde51ddd373e2f982cd0e3e08c412d825d191a373c7778e571bcb08141018f2b1bab56846eb4dcf8b7216b46d58e5507e2393c40382950e5232826d5c5f30be236ac7758df30d5618f401a862f10fa20c436d84830916146c7714dab8be617c410282031b5601640f1866d1c023ca401a86ab0c7a18bc43e88310db6120c245851b1e4536ae2f985f11b52375401a86ab0c7a18bc43e88310db6120c245851b1b9d) (q (ReplayFast.packedGroup 6 0x550602a8084aa7b2c8c2008b10aa77185431187a4aa73048ca1755378bc60bfc9535535873a2beaa97ccfb077a3272a6bc5e3254f4a9ca6b552d81a21492a92c64d0f49548e21a84d0aa4309943f394e8aa3f178c2e4551b8bc61522a8cc2cd07e95456371862c8963157c25854c79602531c1de8ae8826705bc09954c7942e2c04a638ae8a89b048ca26540588da501423555098c9e51eaa7cc0590111235648e84f111a9538626684d1085a147a98fca3500e62ffa93ed27d263d50f61ae83c305c60fd419b943d060949f62c7927ca9af4adc2a454d5836e0c1253fc4e914fd4bbe2c992eea98f05a405f8188a98b048c0829436882b163c20a54bb857a0b0451c54b9876a0ec465843ad875a2dc2a49c70f29255286006800f019152062ca8509258d51f649682b5176d51be23a80c1030a4fbc25b40f1a6ba03c2a36c2bd056e2edaa29c3b1024639fc92c887ea89f123c8ee540d969e31440608a44a3ef16349a651b1a23e3c0c8c55195a32a46c48fb8379242d4656a0691a706ea4652a06c38106ee47d2a05ce430b264ecc977410385d2040a830d0610a6a4012081c12d02054f1e0b8847f01454e1e0de81b906794d868e691d70a6a43929acd0ef242214d490d43ad87620eb24c3c46f08d2238e32492e48887148c2e888288103238c221407f80fe00040404985930a261c01352ef82324a9294dc5dd0b1a048498f4f4b8ba251b21d6c3ad16cd3cce0dc95809de706e47794f2f83ea4a6a795c58b26c113162d884c4920715ec48149578c8a255a6e8c6bb1ba13c5601f94c69e270814a844f0f8b96502a0e1c63703853c0e1199480963f51dc58f499586d62652292c12b289d03ee29280fa8a7f194c29f43258cce0c9277dc5d929713bde04d82269ddf0d749774edf8bce4f1a76ec5790b965032638c58d18e13b1e2ed93c09d831fa40874ea7899e133421a94a0898b0274262491b89e2126448d94589d4305d42fa87e90bca17225a4c07316913a761fc85e30242150a74cd20120ca123c8fd4e918f32200a721c5e31c853a262c685d7263539ee3f785c89cf317cc6da4e738e361342700c5c7100d244e7c18e01122644040ff8f8c9cdf535ca6a4e6b80e23d2a734c5c7064d395e05f8ff69cab06fca59825529a10e261c485c89c9f13b49dd4e498f864442723d4e904c936d62f483fd0a5236d24ebc5071c8d27362698c5b1c8e275c26b84e91399275e4eb84dd1395391e1fc83fd26b1390e2c994e09c7f173426b847528e6516248dc8ef123538ee4e4881d140938a626a94529c0f1bcc4014e019f063eb488e81ed22a5316e1fc83fb18b537963168dab1bca204c40f8a09139218b47008a051c0e27aa706c59f26ed381e7038e0d1c4306744c54e0d8f3217a440285b9264e26d42e59459122a03449d589a51bf225dc49e89a09c0f13ec4b64e0187f253d45024df98b3e14a41fd87b1026215d26f9d4bb030d37964f9862c9bbb17a46da4dd184ba1c0a6dac7e902e617226d6c799064d36ae40c89f29b5327844ea840113d535762388392991b142c93a4c718bae150a29fc53f0845313e3cb93269863199c35e862c8aab0b242aa8bb70ab63ae2616c5f1114f30ac614880f183d15562ad8eb90592156c2aa958b114e0da41b58ea70b7230b4632810f12b530b62f88c2d18b915562ad85551b5619b4ac58dad06ba07825a8cdd11d5d155602c958b0aaa0d740ef45558ab61552412ce49104a091c12a8ec0904b391c1278e548f0729b468884ed1a1116b671d8f0f0a6a3bea2b5cbf117d61dfc5f9455b8ab616ec2dc8ddd07560e544128c4f06ba1e0ca8c81b90ad615b419d82e729f2548c2d68c8d16a23a2472182031e5e08146da8e990e7e19147794b518b7616e41d583952a460a24618805903c619b4638837716a131c676e8f03040a3932618cc310476370c1018edc986339341bb8c788b5b156c2dd85b91bba0eac1ca952305922094627835d0f0654642b5856d067653e42d68c311b7e0be4ac88c71128a19444048f37195131c60208c711aba36a41078edd048237ca6d4cda90482370a6aece0104823c0a638cdb51d32083c7444c4f8bea3b7ca37947d077a32c25a3c5f30bea003400780d28ab7156c6ee954f0be617d4aa8455b8ab637746388c4f168e0a34aa78e90989f31c42ad8ddd059216e42d695411e5e201c6278e8d1d3a1fdc7028aae989f0a1462782431cd230c47264c4faa8239e46188e54968f3a8478582411c0d28f64098ca28ab7377475382c90be617d46208b4707da28f405c856b0ab63574627828d1d8e3a246f287d91d321f0c6314de58cda36fc0f18bb71c8601641018db4989f3a841428e7b189e36fc72b8de5176d36fe336864b128a00340f14c4f9dde17cc2b585f50ab63cac3ec87c3189e03145a64d5d8be61c7caa087570eaa2edc6df8d5d050a3a240fc8e989b7f38fcaba8dbe9abb16b42dc88070ad2156c94c8467186239e4a978e731aba39ba618c5f31bf12d1e1648ddd0be63a445a38e4f18620a341428f151cd637e633881e30e4600347884c318be617d451e4b47859217cc2fa81bf1bf228f66188b47018228f26fcc2c91d4e31042f9828d050a3c54735871f0ce21d543918bb70e7e31ec1ae8dbe9bbb0b24acc8e292a021aecaa08229045638dc00b800f298a37747278ef71c42) (ReplayFast.packedGroup 6 0x201c37986c925b606942c195c9162e2b8458d85cd09e211d4a3955c98672202c3f492db024657246af85cd09e250fc60855c98672202caf495c8ac1b572c17d8396abd3030427281230672202c3f4932702e6160c2e685fb122a03440c583ab07260becae555c98fd24b6c06084e5024658840c285a5287e303a405c3390bd25724b09896d12d22a5c2f9961f034a584c50b95c9152e29944b4896d067217a454685cd2bd2170cb0684d329e6202aaf4d613151a17340d28a172b922a5c532896912da0ce42f48807100a1bcc37586df148a586c26984e915061e444a8862d283e1a446a2876907e20fcc51d8a5706ae57a2b0dd60d14c9584eae48339034a17a4b098b01136226d467685f32c36587e37892db08ee141c93085bf0b8e588ab0dc12319d21734278961aac33149463c5613867206942f496132c32587ab11d4f327d24fb2b0fd6232c5202fcb0f8ae8ac5305a42c194f1162e17342fd9627922a0344a6354f18b06048ca788184ac274b6cb09962389e22c5cb119625817e322ab11c12302d20614b10c86d10c63cac607561d877a0a62b09d613017e5874a6392db2c3f048c64585cd287e2f2ab09c1692c26587696d858329e3034448a85fb28b21734a7855c9867206942f495c914ca285cb0f961d2c322a32b0fd2db151a58762e684d72c1b24f452b55c9867206942f485832b922c04b0696190246139467485cd2c3750fc5f1560d89ca4b6c4038ce90d921bcc2e68475187e51ce2fd80ab28e5572619c81a50bd25834ae496198de2585eb078802ac27061409194c6ac1f170c25685112bf3171c2e195f902fd57262c181692812030427295c8ac1b160c0b494090182139496d95c9962e048c0c280d1122a5164a78d57b1ac1502627285cd0bf6245406888f328110ce640c880f0672367aa07c5cd281d0ce640e880f06722abc69c81a5166e048cb068d7d29e235cc2e684f12c2553c62f9880f1412281c0b985e708ee141ca7996111ab213dcb078863123251646c6852729e25722b08c50708ee53cc2f9842d27be4cfc376841124c14cfe3168471267d58362728123101e58442d29612ac1716942fd540988ea1526060940886730ce42e6960b034a203c2fb8aaf166e5214278893d19510ce6b0581a5101e160c2fb8aaf166e52146b9812302d2179cb0696172c2235f423b850729e253ccb0a8d5900e60ce44368e7f077a32a219cca09140e2394431814902861f0c08284470892109c1ff93df06721522b0ac5e72c295846091880f018258440c256178bce134c27284f71afa356423b9615881e12a2b06c1a5101e2cdc0918aaf1b1a172cb069613a87e30aab06c80f166e048c27284f71afa356493380b92c22583214cc2a1042e0a62b08c86d10c6583e7958c2aac1b05a40c48185077a048c57354ad90de034447c8915295950ce05f9432ac17203c40e8d38ac130484a2b5607ab5a12a2b02c35717e955ee090810f0b8e55eaa1ac1052869580e2198574ac0335fc34f55ff817250caafec64f25c957ee0b99252abf312bc29fc0470a7d57de467888892770ec45f1490d921a24ea088c8691cfd040e0888102abeb0ec467155f383e654faaf8c3b715d157be05c9266abdb06f40dd838ea4fb178493e55eb88521354222487191f621c40c255e9877a085c8cc52f18246496c0c24cf180c24bc257ac12302562bd2670c02f038d2a666708cf119cd05de54c8a8108022a2a081c1770205506ea0d84a89943328415482ab154d328652a82c11941579e54880ee992332440608a54a8fb18dc305546d925a51f4a368a34abcb088cacc55e384460e5aaf0c6430c5d577e02f80c8a69f174c9a755dd881e390aaedc5630b9157661aa9314abaf1bd425653ef88524fbaaeac4012ba5570e23a95c2aba715f42e88536aba3178c08c817ea7431ed49d053ef818211d49f755cf8fb64c9aae6c64f0839572e2f4945695cb02fc57247a18f421e443164ae581822b92addc50d25f923c627980ab11e256eaadbc5952b6d4fbe0c593ef2b85120636284808927136c24955c988e21722ae3c0bd1045154606084750baa17bc0b483b10fbe06242a7886b0aa220a2ae2d21d091e41daae1c4db096d509e2768475284d3dae2c68f6aab831654216850908d14c1e1fd9306ab7f143462848f181da214c47855bd909a03baa2ec509085a1654a2e948099e3100467854bba976308aaddc4f301561b3c24b454f8bde11d406084db28de06142a795b9905221aaadbc5090c010a8e1518a48a5174a2c47e55b58c8a1a72ad9c475088556c641d807aab5f16ccad34dc5872e37141ca55ad8b8a05faad5c4d9018a524aad4c7212abe05c42e445ab91f216aaad3c5c702fd5696ab385bd09a1551e30995469ce718841fd862507fa39caad1c07509da1a04481559d99920efc64e559b82620cfaaccc055019128465668075142150460249410ab2f1aec1174dd782e617a43f483ef1bad56469ae80eeab1f185430e869e9ba319346e8558188c61a9aa69d4d3060d55ee2f1817eaaef186c3138702aacf077c0f0806310ed558636782b901564172aafc0a1045d522630b9488aab71aec1164499836e06ec1314495892a168c24c555199f60eec664527d8f4649f2aa7c55f0ac20cf2998c45526614d3e2be934eaa971aec37f55478c3a1bfaaa1c7730fdd))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c52d8a572c6e0efc54b80c5031621ac068868d122a17ec26984dd15061a6c97b859b216f1f4c2b7877d27b12f5e2a2836b0b0a048c0b985e7030258445eb83ab07e2062c43580d10d1a24542fd85eb09a6139485b84772c6e27a462294d4a16f351c34d92f70ed61da43d786e10e452f5e2f3817306d658442c281812bda2f5cb1b85fb019e13946498cc518220efc1a590b6ac23060405f80c1133e58dc6494bd7922a03441b581730bce0604af6963717ae324c2928cc497af2454272963917ae4eba60ac585030217dc0d681730bce0a645568da10b9e58441e1835d05c630541fa8393071e17ec2f582cd0b861fb435284e51aae4ff46bd56119406173c5028ccf194e149406889150bf617ac2728d572c2235eab26cb3526b6512e5988d8590262cda6a8cd51102613eca2c8d8c9aa359346c2944b1aa159362e785eb1aa5592e612963b199559266bc88131af9591e5548813155d59166d088131b39548e23b95229b13173c2e58d88ac7701c4b1d56438b224c82b20c7b1060e1f4c3ea864b0ac2166c99e833cac7f01dc5d9563d99461494665563b86960522977c1231232218c48a80d125dd58e60609634ac6f17cc23b850729e6576cb18933f0d2a1bb43e98653094d58d62c281231232218c48a80d100e24bbab19c35d0f6230e43ec879b1de530561e182e302e60e4c2e18299287e57e459a81051232218c48b868d0532048c2c2814300e601c46138c151802173c2888c44abb71fb438a95daac63007401183fb0192132a9d7c8f301a203040c581890aa64ebab17c123031558b61b583f4abb717cc23b85072bb64ec2b14c11d02fd1a5e34b9628868315841a0562b877a32aab14c6910c59589623d80a2ac471bf413554478a52511ab10c2b501d9587e06a9078ac3712bc25584770a394f669ec9612a9ab06f4a6a56178dfa2022b0ad52929d9584e2e58536ac1311dc28384acabff0ad415d8bb6abf3179ca2b55e98836150aa1bc0c1286d57460628a94ab9311dc2819614ab4f569c68255298bce54a2ad3c497195154a62e284aea98b179c09095a7021d31162f38105188a14e2492c8d71249501e2729406a8670304a1954758bc65822a1fc5e72c1104ce0898132a867501c2a984baa5df53140a1480b857e01d47d6449782d250ca24ac075088d0ce623b8503283d0a6640c881d092a34cc24a83390bd220640d2849715520a643f48173264e201c40584f109ee35b46a98cef0dca499c63086a5072e0e5417c83f128fd202e9938b3102464bbc6b685cd10154bbe3be81730fd217cc2f484770b92149c6c38f0f020a572a14cc495034a206459881231552125c19c8cff02d20a6426984f109ee35b46a9847719de499ca0f8c6101721c2c0c2886f0f26587465142999032125467f81a516620a646b685cd127a328a14cc49510320ce40d28aa9092e20746778cff02d22cc40918ca3017e0ef40c28df310de21443c9829899df11dc2f486fd100e200c25685032bf10a666518b3118c20a641508d53192b01cc077429988ee140cb0a941f19de32544ad870b0531125e19c81a5092a20645988aa91af2048c27284970b4a202ea1f8c24892f030427281230b0650240c28d6d01a230d448a842928b2354c6c387a32639125619c85e9103a160c3dc85f70302202c0d68e3b138a29d497787e902e64b6c4038d190d921bcc37586df0b9a13c462085fb0156245c4768497092a11cc23a83ff1a3a390ca7895291a494bbe40e880b14ea27143dc8e3b067251d468e94ab1a3213c497754ab8bd21bc423b850724c253cc96d93e927014bbe40e880b28ea347466f8a750f7238ec0c085f7035a0ce42c18d190b9a17ec48a891701a21a34a5585c30b8e4bbcae48d0f1a32200c3be95d12baa3492ae4c16927fa57fc64052ef8b8617344e286c90ffa1bcc37592ef18824e0469280ab29e6246ca94c4010a16343aa55c5830b9a17ec48b88ed0f7217342f48807100a1b24379877d188202ac24b849508e60ffc7218d252776343c2ce850b085a507c1928466a8eb20744058cdf02d229d419c85e90b06502468c94738de2585c96d4c3590de034447c8915295612da405c3390bd2202c3f48173264e4b6c40392530de61bac36f8c3512da2a343c8862d28ea2a5c4a8843328e6134c27484cf15061a443b483f12a020e52a39c7e925b62a342e693270efa160ca395475951a1734993877d0b06135ca39c5fb122e1a34ae5810528ea55ec54d4c35867217a440587e9100e1b7c37586f30d9205cc92992db034a160ca3985f31b6a30d458b8ae10b9a13c405585fb122e23b424b849508e61724a7885270a1654f261ac5f31b6a17a43f488070dbe1bac379817324a64b6c0918c3509a613c4a7885bd181e3cac42f80d12bd153c62f994f3267d30d609185f30bd21fa440386f30d92160ca7885cd0bf6245448b80d111da57242de84732a52125c0558c34ab9317cc6da85e90fd2201c36f86eb02e6494c2e4933f0ac61c5ca798dd709a21d741fa80b90756062aa78c1230be617a43f488070de64b6cae485bd29e257a6645952982e602fc9459529031553c63f492db0b06034448a85fb0b4a5894a7855c98be636d42f487e9100e1b7c375817324a64b6c2e4933f0a4e53cc6eb8d610eba30cca2c8cc3191654b6a968914a8e70ce42f4880b0fd2) (q (ReplayFast.packedGroup 6 0x51649d48d871aea168c06084e3192d06162cd812302d24eac0c280b90182499c9bb8cc48b530b9c08f811508320a646ce84fb2bb6034448a9459279e362a173c1810bee06b408f8585022a10641ea965705ce15142fc886f01a2214448a94591a92361c03985a91aea33bc4ad82b901de02fc64b45f9824605a42f38497275639fc0c283ab01720304649847706d63a443cc86e50dee20143e987e50bf21ec49bb855d0ac2134419f86671e6517e64d289a30c5a30c421984d085cf0454b2b841905320b9c6c585cb27d90b9ea62811f8b0a048c08a841902d206042fb81ad0bce0a64b22811f05ce17e40c2886b10da03443468863122a522c26984fb09ca27e44fd8d872c9211dc19c964b06d6166c3d88c35187117e605c80c124ce5922173c2990a8a591208fc299022a591420c84270a8a354448a80d1092e28f4ad34115830217dc0d684270532045408f8b3512ee25d4591857905ce52ac96d8b1b162216a4a6342e7822a047c59185cb0af20a6459a82e7291617ac2728b111636166c34d965a85cf109cb13411f8bce51cc2c28115083206042fb81ad05ce144408f859b0d364bec62d85f910d603443468915291613944cf847729e6499c4468417191a0154acc8411003e008431681390a561eb49ca499f8d36166c6ba836b216e4bda2fcc497275631b208fc511022a10640b481810bee06b41ea85e7053217bc6d08d8b1b121f7c29185f910d621bc06888290f262454239948b09ca35ec933833901721c2c08f8ca68bf3125c65342e78b0a048c14c93f127a211dc28394f3111a267c435886d01a21a344318915291617e427b89d513a63524622836b261a0c243e98695180a18b403882e702920d2c65f548ba8b217ec2e78d8c933f53cc0918169092e4eac0c280b9099615741fd899f18da4c3461c53d18b0a594c068948b122a173cb1c93a8822b0a6408a85451669045620c82990b0a0454b0c93d1140628146ab94ab2c8216a46bd411582461444af795c91406590492c8114ac330a642a293f0a91735642d48d7ca7e336846ab85cf09ee4fb649e8ca6a5df1a4c3e84c358fb21df43c6879b0d26584c31683ff0d6a129a446c50708ee179c37084ac881f16042d4411fac3a575c4ad4115881e047c446858f1dbe041408a93072916050a2d4c4f7018230d220cc1810bee06b421385e705322c044da89b11a06106467192ef1a0a4b6c67f84fb263a33cca2c85a919da499c05c9634a5b7166c28892db0de216fc2dc85c30b8e200cb1b879527d94bbe2cd81810bee06b44098cff0d3657bc97d8cf319624bbca2c84e52cb633b2977c91501a2586220cc4271602161409182991a0626c44da85e709ee01cc9778cff1026341420c8cf328b224644318143020a1e649c8d5af064d106699685910f2e53d4082880507fe10640a1938110ca1ebc47393910fa14bbe09184270532340c4d889b525de4f44a558cf327e233b2977c0730b0a109c2f38d050b9e17ac97780bf18f1596e9338c8d082e104caa0565988f21b1a98ec7972639595e27d84f71aa559562c89654ac6b58d45f145a9922a048c2d48c78ab8f02ecae356558f2e30e2b29c49702d2048c0c296478182324a96ac55d25a957be2c885110d36103c446846b08ce016c78a53d18de24f42aedd6412bde576ab20cd7b0182576e0b4818502462cd2a95ca75103e2aa2647c0c1017e323a9f8c5cb12a51fb6338885a884f109c3f487ed034a179c14c92db26b6591a68dcd1b09f634749f88d249a37346c690940789ca4fc6b28952aa6db362caee8d5690e3046499644b9818221c425c4fc1822e515a213c7ed034a109cb2084270fda069440b8c14884f1fb40d28299084e281c5048aaf1a7236847e08d7d018213949f88cd10f620d9c9ba92f70cf230ac6ac82bb00ea1604214936d088d4fc627280c11a7204ac1da818b2ca22454a2c8d8d2bba35642c08c35885230d2213c7ed034a0a642e788171a6e272453a89c51f82347427284270a9a04ac2fd8cb912321ec41b3937511ca4bdc33c8bf51a1e01d49b54fc182e6179c23b85072bb653c437684ac884f167c06084e512a6343c28895dd0d363494a2c8915123a03444798853280e4fc438584270ed211bc14d8fc0aca313949d7564f8dea1444256564d876a0edc63656479a6e207c6ce5641982a207c6cf495389ca03042c085eb0852245461a88f312a558f62728d78ac7317ac2728d46ac6f1a3c3d787d907e61daa5fdc251203928c6518807317f558ce34987d88b5323cc06880c5030a16a4271561187fa0fe4257552d946e01cc60054d586c25902a1fc3d503594f6669a88131a5d305669c88131a652f5e552881315551fb62f382990fda59343f681810bee06b40b985e717ae0dac2a2935b2c8e4f6460a881309f632a46688d8d286354b4a2c4c158b0a048cb1e886d10c6592a5ebc5850fda06042fb81ad05322ab4b22943f2572333c6ce8ca71b16149427d94308fdb06042fb81ad02e6179c14c92dd17ae2cd41b58545142e2cdc5748b2312ea173c2bc9637163613942fd891501a24ebc29283ab0fda2bda5ebc1810bee06b496e8173182a0dac5eb93d987861fb677782e318720e4c19b878d0fda58ca5ebc1810bee06b496e8c150a8a4f645578d8d0b962f5a9ecc54506d6161409181730bce06042e78bd712d2) (ReplayFast.packedGroup 6 0x35166a286bb175e08b2a43c01b00420332a41d487016951b602c9564a5a720444fa42b3a8da31041598bef057228a2159c2b1056629ba950c62305dd441695080b4948310fca82412f825e29026d8c09902da032a670c2570c7a36c2637c245220931a63208ce098cf31bc5a983bb18d10e061c08283062e319a925c17307164a2a1e4c3c925a530be350869f0f6230ba39ec73d2496489439392268e7b48a4917873d24653c0eb2094831e064602b20d119226e08e4884563d8b221784aed525b80e215fc92d8e7eac6b1f0cb1a5639840607dc87d5637a2ce07ac89956358f7a48c2b13c4ed05cf100417354698dd651a238ac715283d587627390b682bb064c067414f82ba053c2ba561982ae00fcaa0561384f61c4ab05c3650f620cea777c223004d35761e1836b25ae1ec41718eef18721f643cd81730cda3572af7c6f31d21577628693c0a5a31ec496855db900a1f4c3ea8669270138062f48e00ab931bf47484f238bb64d6a60ac6ed0c592c2e3cd86450fa52bb6576835294f714a429585bd0b7e3c8a518cc151a5928465088a3100ee01c453d4a1194222c2aad3c6490845557e243843d081155661188702aa7b01940f154eb8c2a1c6a9f6c63912871dbc07a8942a7d7158419794c4a7a34fb49e893eb103234b294bc63d252d5346356821ea98b1e140f380630ae94a5e12a954d252e18baa5ed559038d52e600b800f011152ce59a880f166d52b6551880f155d52ae00b800f0109524ea5994d104b2090c80b548ba39a44c40f491648e571cac980547382be1194046546b812e0724063884b1129511e31b81c6a6d70c4c9b5543783d6071aa19c1d7000a08720a2c347028950a6095818aa68716249a154198b9a13c49d4541582da06629f3d3e70ded50163ad86a6821703d408553f194a2501428f4c7f885e11b2528c59b0b2e147a524c47d09a10af615e82bb057e31fa15eca51057a29229f6cd371b3a207c6cb53eb9a664f4640d881d1b252fb69e88bed1836206c60c53d1a7a220644078c22a7a330844098c26a76f026c117539598524e2e60f881918494db6a5e80eca6d74b2c452956b0c1a0b7a9afc80f101a364a9a5c5e708ee141caeb52db809a00ac06a807a97f705640424b4997f62d2209ec5890aa604f4223527583e255c2930c6c30459447e2fa816d288d37262ee86009aa31aec35b8394886b132426684350191346e00b81e2998b167c3ea4c95806602b2649c05104f2075a045c059011530d688b912903ea43e25fdcbfb186a091c124907a986b2fec82e825329d52fee12a82570496414a5a4cb4917f6406412c94ea97f7093c5fd4b49a23e409c126913693c721dca14499f8d8608a2438c5e928010436975810c8c4f56bc403461b91e603442a4454d8a0649d22a5d53d162d106e27c8b48882f13dc64a43ff89e2505c292418986de542a08cc6c5045504560b483b10311020e2a580830532060408a81a50a9a046443883ff1a4a516427d8d3287ff11dc2f3850713ae1bc4a79861b0026189c9308423186a200a08cc1150532020c2a5854d0b3e06942f98c1507fe04c43d8836725ee4c7427b94592656149c72181190aea106c9a5816087ff020c08a81a5182a109c66f82990a9615342cf8cb9275621ac34689e3263a577434d932b191a105c1ff81592716267a4f1c4f728b21514995454d834a34da2a5c115034a2454068854d0a95275e4eb94aa892b04c43d884948a9b125c640454b884e04540d28cde8107324c08a808309ca152c40b84fb09ca167c4f189e51af24e646be454b834a347224ac367270d047e1b687d8810704546498083092a51646ba88712bba35f408f8d46892b109c08a81a50106103c649891512320344472854b02d24eac0c3854d0aa63474662881f26ea35e433c869b182212546a3454b884e020c676440f99da0ec468e4083822a0694649842701823724438808328b233cc96d8d51081e152c3858d4926be346c40f8d86a6bf144434d86f10ec137260608115034a324c04194591b924b6c6a8840f263a5774995cd25102e363298ecd59102e343a96dc3b10a8a34926e4c08328b2324c213854519e535460c581890a9a582a041c115034a245406893af0106125c1d88c80810724549d783ab123223940688c93022a167c0d284270bce354409887b106ce4e1c19d833f26ea1f5433c82fb02c20be403480590aaa50dc6fc854d26d649ac0418dc8a16f23cc06894329e970aec5d64dc9abea334a6a8d4b919bd152e43794ad11f2152c25d4c93822a109c14c8d031aa213946494d51853235ea649c299034a3544649891528b2103c9b64d899a6e205c6d04c93818205a464981889aa34ebc649c3b11a6d311609d8114986b11dc93385032c623fac51ec01b004203224d1c4d929250eb6a5c83ac898b171426249578b36255a4cfc5792c2522363d994148def15ec7a545f98d8a557a299c333070614cc6e4822e8b5313e49af45a78b3651aa2d1c5e927d5138e27085a688331384a0c42e78af64eda0c2c57f2655047e2e785ea822b109c14c8115023e2cd459884fb298e034448a94590a8a2c8a08fc115083206042fb81ad07aa047c17385a9263a061443780d10f2624542719267067233bc05c870b12b658742d184fb1945168ea2c8c9689c7138c27d963c89c7034448a886f11f2))) (q (ReplayFast.packedGroup 6 0x2b0e5718ac300e62eea571c07100ea2b8a987cc571939319663283f929e931962c893ca98c720646514c6185fe4da44a24c5d81fe073e9b381ce98af329c4078ca8836306c4332892298a33ddc0f990fa988f138c9d54c3f8b2e4dda61ec1eb23892d3e3c8966895c3046c2a3499b8236590a43fc401261d168e62e899b10fe168c623937d18c2206c61e499b90fe168c3dc8c5d2d2a31046328c47101a31840d5969a90ff4ccc2d1887f18a23174570813b0f725a544ad92fd0a1a318a43fcae12666168c3dc8c5d13365a4c6308c512b76315c0cf8a45169e01cc091945310fe30fc43092dd264e1a34469877d2ba92b869998c5d27aa176c57085a30f7231742cc81ab0c023104b4995bf18c14f562d187b918ba5a5457081ab18814cce62e81a727aa4ccc57053d589c22912999ca450b4631742c3819f169d161e039858702464fec3e1899898c731844068c648b47168c6314c3b8b124cca4cdcc3d18b9266606084e10852048c9ea9342883749649a1418d824602fc20d818c9003162403993fa8b47519c6208c5d0b2e4f4c0d385dd033e2b845a781230b46319440a8c61266a145428693ef07be5a5a2d1cc5d0b2e067c5a781a715c2519c6208a450bba26644cd85a30f324c9c3ea8801187e1ec463083b118760f34160834705ae46fa624c56f0f5a4f824f1cc4913c502062bd840109aa10a40405331a5fa3dac7448649008e4cc422a85130d41519e0d48c5ca62b2d2c3504c5da62a069462e533b89e237ca92dc4630a3d317662e933b24b551162f29466a4b74c54b48925aa88304c417d833ca81b1ebc34787d8a6f71ebc3d6937aa2bb50348e1915d03d2449aa06d40d223607c487f540d83d607f48a8537b8ed651143b45315a62a5a44a20854512b54c5662e93152677310440f8c611332266c9bd85a326754c561ea931481ff03fc177830d00222512976c7e525da522220dca9108354c56abd895a87ff17341ff43eb868e0fac9a14db7a2be08048a54c4dac723e1a56fd14d21560a148c04ad982d24c52496c32918f5168eb4e83d5125a2b7c62685970be22edc1a18c472d323b1c2ed84d3033e069c522808d169e2b84aff8ad92d2e048c16b93432b2236dc42f940d01a23bec98985a3187d5a661ea892d15be31342cb834318ca2054630819f169e069c2ee9696925b313456f96992d3a30fc4968c65102a4f74630492d976e3b1c9be84d30a12291449681a7033e2b845a7940d262601c4af3569d987a3132b4ccc4d2d3230f2b4dd3450bae256ab4ccc4d15be5a6463088151e463192b4cd3dd189b2b7c626836d15c1313662e969918825a4456f881f18c231341b08c3a989b2edc3cc85451006315c52286f10b963154626569986d62b7ab1dc5852c4f049cb1d53cba9ea1e5c2f093e92795507e285941ea6df191c3d2861f0d4530f60d48c4095bf2b7c61e8c4106e2069c9bd4c3d987a0694570525b834a310261ecadf02760dc41ea8c3d12b53156278942c987b06a4abd9440969b1744b134adf86ba2b7c620969906be4dec9b7969d18822edc9be8ae1187e311c0cf807728a62d3a56fcb4d06be2b7a5a6d69906ba31045db83432af63154b4d8b4d02465a7461e83b124b6290ab4ec5e9264e0c04a2b569b86ba31040cf937aad335a541ae8c40828f49fc0a352f180e205a4978569795c2048c6208c4703024cd430084d30a1a29149f7940d07c25642b4acc63102231929f7ca45188e31349f78c50ad27206c631559180e656449a1569198ca205c62e568f80e64f9ab46c5cd0bf538a621c95cd1c51249631a843b0e6210244928682ad171ad43a88702832b065404c9689886a033ab43cbc91772205c5e1568589961c8a411c66303f201441429516812f06cc04b804d10454dae11892988da703d49b5415180ae05440424689894a1b4a306c641087e081c634887910fa4b7c48587810c1a1a220f2c75b03c95a0e3319516ad0315bc3e8567f90ea511ab3ec48901c629dab3dc04512892c4e09f848f0a6a2c4aa6bc12129ad59e62448a76aceb188c38356738872021ab38c5350076250a469c8d32ce22a344088d730bd259cc5c589e113be17c49be81a71a862c5c03981232cea21fc674885f02e621c499380d111e61b7c32684191abe143430094f10ab211fc4088d7302e61fa4b3c85e92ce60f5447e8dc4acf32a34b3c8ce9103a206c6b38d6d034e59d458b567991a620446b996778bd25592b3ad673171620446b9881d28a6359c039937d1a8559ce40e819f1acd59c640e8d66acdf4a642a348d3903635b21f5c8d307d5502ea05841eacdb16542848997283d12ee21484e1097508460e982109cbb3aa475283131cb959ae75687fb1d8959a63f293e2accf179437e9400ac871e74b215665857603bab31d24d1d2159862cf836d02c1505e24b84f1282d597e1288fd091a30fac4689312acbb01cc9a183e901dd4a9609092a4acb7048c1a8925aacaf166c237565389861c7ab25cbe3077a2d12313c5e90c4d592617c838eac03192cb005641837a06e419b50a785222f2a16fc009000a0c4c16f90978c1a07627aac1eb040a080c84b90a72b423d52a19c6650d5e0a1ca1945718ad215742b885631afe114c350551783ae545c342411f8ade157408f4f4980623d22ab2c6f3280154162749458a7b34f6440788191a61) (q (ReplayFast.packedGroup 6 0x16f426244818142120208cc0a1023136d615482a1188136ae6ad861d0d49316e36095a8987b162caec4c358b66583a478c2b911e1246e2e6891a95c30084a1d49f7ac6203aa4f2c5db291927660909536939b1ebc336950a9397144497a488d8fd622324e4cb49136b09b42d149ab87c24b3a4d4d49f0381269e2f385e325c9269604a9104934344a43dd912c932744a40fd90f88bbf177caf449919322264c88d81f52281264e0f781e923c526468bb9151040243fa4c5c98b1322497c10582091f1926464c58f85229608348af498b931626440f981f51f8526464c58fa303f647124c5c1f103f207dc7d6468993161a2461a81f103f244724c5c98b1b6e07f41029152931743e487b820b22011a260f481ef1879103631d8689081926069c58c20882712b428e8413095d25fe4bf9179050242724bfc27b04f243524bcc25112f209ec13c900092f340dc1408ff292ef40bc82f82931fed254e8aa91ef052642ca466c8cf1199086e13a86af06f2086a033c027260e019a2fac56f2cad03ae4a980eb12ee17d44fb4977835227ca4b1c4e127fd254e4e485f51d3a03aa2fad10f12a617d4b3b85a28beb25dc4a9910f0bea060407589e500460074065896325ba0a644ec49639b6a572c993887105320c0c4b18eb90182136c3ae8e2292a727ec4a9897795c2443a4a9cdab01d517d62fa89f3033e262a2fac5f51315051698d83030a8503ae4a9898b028a27240d480ea828b05144da8a0501d625e44f2897715c227324bbc5f11bf225dc4fd89cb13aa26441a8899912d925e64bc89a492fb176cab249799342279406283b507aa007431081e70046254c06983d12136074c4c840eb81d627ca4a9c0eb287d060e10582051ee503ae7508a0513ca25b42fa944101d628244c585cf13c2268472181832ca22454a0c81a512ed060e1df89a525f627542c0895303065022075d441003a008c065896d0bee05144f283f907f625f428b859b0d3611b403480eb018225e2075c0eb12f351844bc40eb87f253d4a3084e5135226aca2c8915123a42dc429870b01d603bc055829b1c42264a4bec3f929ea139462d897d0182433c7118db5135226ac20089a692fb1fc41fc897f12f226044be84011e3636d2a20c5f727c31894314862b0c4218644bd45f5833a443c2fa8db51c854e6e2cd846ca5e30b34b164ea1a21e0ff429492f11d42067472152f1a21e109c4c5510f828a26d2721c9c9102e2822221c0712cc905162218145140925861ae83f48887110c0d489609c431bcc3b1496193e60a644b049f7901e28224b0c961131526fe9f08a089307468c8c38247221d25860ce844392c2110c4df8983034e27ca4c1c9f307f200541fd801d0b2a14547104967903627da221c44312c327ec0a28a0510362722221c9c91c8627542ee83f907fa110c28984a88887110c0a289e5033e259c1aa896109aa260a4b0c961133225fa4c1c96d085205844c54967885227744b3898309aa058288fc6f30b453a764088a089cab0484a8d4e4393920514721881d13e5390e71d89ee9c43021423449d18b160d5c97849bf828a38ea4c2cc7106063a22475c58d1d3905860b4812328dd05164b68161273605144f289c912ee27cc27283730c4a18a42a289eb28b22454068898513a21fbc47589e10bce447c4c581692a7126162a289eb1d221e6419387dd130a2784475c8eb1c41261631286290c56188430c86f112f737944fd45558b460eee72a949282c306940b0939b028a27944af83bb033625ea1ddc9bf09ca0fe40b4812b077637cc72189ba82c305144e48555134a0dbc2cf80150c42007409887b125f630e404481e3288205822aad39b06de167c310801d130a04c46fc87b11872078c19e82f90aa9261631286290c56188430c8de5199526061fc8015004a008c00e898129ea26129cdc14526f306a44e448eb82d217444b6854f8246153a221c1a712ed05160a28977034e110a248c8eb120212443f985368887110c4f94da9abde168a4e8c7df1411273640a8a088887110c4c589cd102e0ec40b4881f13a254546f9812b134a383450449d193ca13944e88964939b05144bb4443828a066c4bb414587f21894314862b0c421864221819f1bca55a42c28817141254544fd94f5139a516448c88632b7e3c3c76e81450efa26943d8939b26f236a2adfc5e902da516aab4c443287f067c4f949d193ca137426989cd18b627424edc8e72bd5272e28a8c5a8887262caea89e5088604eca1f4443a62621bc428886d10c621ac0b487df102a17b42ee93d309a6272c23a84432cb9272eb3495bf2ad2276c9a289caaad355a493189ceacd32584ab48964acbb15442a28a9aac87135cb4655d5931654541d8896d2cb62642adfc12301825972ab4c597266954561fc89eb29ea28221e6c1730799164e3ce859295c317c46da45938b262b82a56c5bf0b7215d2a44c6bb0d49434639790d0a8cf2aa45d280c11af14db69b685faa1271fa484953fb9a3a1c3c64053efa95a2ab26eac28b18f136266ea8d891b2d42e61d88cfea1274d444034dd5aad2375469c4f61a172424c1018f609003048c40053e1901e27ca9ead0710f86422a9e5c6ef2a294eae2ed8600a6d3233c44b533387ea318e0c995989777318c64c41478af6051c37b4ae385fe1f422a0c429080211d4af58541096d) (ReplayFast.packedGroup 6 0x18dc3a484410c821a1c34584ff00f601fc280865d0cc2197c2c58475024a155c47b84bc947f36cc0038e87147e43e61f982d4a19f149c21c843f1d261284ae64e358b7e14ac29385af0d0e1a144158439087e1ee47518e930ca6508c3d284a1100d28fe0178e351d2e081c621887d106228fc74d863d12b608c42d785590c021d5c74f954d1d1538d62d785590ebe1802621c95b04620702600c667118d256e4ad80071d0e0fcc167895a947f16bc2ac8a3e92b73a0474582470b45231e29585290c8a510a45dce811d16091c0df860d84c6168a003c0071d0207f47458247037e098c5db40079d16001c72c81b90a5614a445d8e9f0ce255d46d988c70d6a18b4322864d0c9e3a5c7518e930f7e1fd430648c79d1606fc71a90ce91771c2c0038e59068616f42b185650ab222ec268837d118d22ee0038e59068615942ac88bb1d9619b4463ce970fb208143e18c2891773a2c2b185af0ab236cc0178203252e30445e58e9b0e1e30943ae875b14763a54300846f09c213945fe4641809a036c03d42df887e30020e8c2670b45001e00381eb0a4e074443d883b05be190c32086371d263a8c74b94ef1bce36cc01a804f212e01ec03c8439027e14fc71942df85be379a27ec75505a90b7e0e88879117607ac745895b1d460b7c18783e50f7a0d6216fc1eb000e074443d88732596229443c84fd1d2600f474581bf0a5a14ac422825305be3a141778373118e310a4adc1bf03d6001c0e888732596229443d884509fa3a4c01e8e8b04a60b7c4ad8e8498870f941d0495b8b8216bc62142df8c0638cc16f80b50912123c74a8e9b0a4e045c87c82631d020f8c4ad50f987e21d7416a46038b8216bca2d44fd90fa242c43d883b108a001c0f581bf0a4e379c01a84fd1d16094c3018db3009e425c03d8439083e120c05b46038a4e53bc74b866321f23a5430184392985180e2de85270b5e180a87cc52708ae107c25090cf84d6168a84bc0d5212d13f600381eb0086011c6d98e33009e04fc27e8e23212f038470881851d01180ea0d841e83a307ac0e8400783d6001c440887503a3379ca8782531d15001e747831503d6149c00388a510e607449d681d91d2e180ca1b803d005e3a4ca778db283a307ac2938001009e50dca238db30c863a5ca778e92800f3a2c74783150aca0d0c2b381d1067e07ac2e085bf0a5614b41ca82ef1d0a0dd416d82dd000e425a384c87d12161c2271ac25504763a6a27ec1ed005e04fc71a9436872310241c884fca16f1994aa98713abee1c4a443c4b52aa6221c42580c6a16708d483d505da0ba42cc81c824320a542ce12c82452301417682e918b0482474a813d0270492094411b9112a04f42cc8138233209142ce11c824b202d427618183ba935319740178207088226a284dc32d1a313c662478f18a0c3184ca75503789163c7a548ca9128a934fe27b84fb1a7d4006293951e9f83007401180c89f1b15e41ff48d38af64d1a0cacd9d102a36820c2c19307e20f441e7815d030a06547c6850d0eba06b443888d28643026caef418587e2064c1d580b9064240040d685dd27a618042ca818516ee29c45838d0b0246062c436886318760414a2b83ce830b064c1f88321079e0f447e08b7903260fc41e79001035a1774300859525fa0c846928b0914ea34e4687877f0246174c0398185020a515a800c19307e20c845bc81a706420fc40c9819507a24dd469b82991a593f061718fc0927f24fc27984ef14f924fe53b84fb1a790c860c983f102ba0f3c1e88321127e06b42ee86010aba157c2b082e3067a577c04e951109913fce21e967c927f064c1f883d1079e0b8c0c983f1079e0f447e081a7032a234e9ba8d88865b234c6b8432183260fc41e883cf02ba17cc190832d127e06b40b9815528ae16bc2d9814f072e01847f0c09b019124fe0c983f107a20c841e785dd0c023f042ca893e9f8305cc3f488712a020e5a49fc3f105aa0fc40c981a727a64bf4a50815d075602e416795412696107c49f906110222cdc6158bab00ee497249fcaad166a35c46ab8c291b1601dc200857789da3f820cac19302ba0fc47c6875b0ebe1d5481b900106fa0a6c1d580b9032a4bf4b3685dd034e4f4c1e783d10c0205cc2af85610aee0b8c19e834302fe041449f8a111a4a362c5cc925d164524fe7f9893f1f82418437b8907105a20445d59363166d41864088d589f83355c37b890510a22ab427680ef1e9601cc569493f927e2fc46858a71160e01d49f3493f9f824d3c4828d0f17ea29d4473893e9f8334345f995a314e506560c983f1032a16c41e78fc1035906560c983f1035a06547e083ce832b05740c98f8d0eaa1d7c21a809b07e206542d98dc5079d40de23b85e70959348e68684011a45400643883ce9fe734646b988111ae10c7638d885b06393e361f882d490bb1abc143953f10ba08721c4c38b07111ece83e913904ae48ca212c7b308493d2683090569e373c6c8f5873b23dd3c6e394872f23d1324664880bf2ba13a860398fe29d3b15cc9f54e73851a51aa633c3ad18cd338601a8ce09c4700acaca421b846a086a631c09b18c5388631f96708103174404049638b12258a62ac5cd18a937e631d955e95c3008c570493984be24e2634c20318d11c560348f4888fb11f438a408b8082022a4fbc3fd13ed36de73980ea898b)))) (q (q (ReplayFast.packedGroup 6 0x1c74080051c822edc10681f304123a5c72c8e870c9619b41ae8c531289055e0038e811d16379c12680051c82055c00681cb00822edc6208db3041a07cc1f183d91d2e39647438e8f065225020abc0071d023a2c6f380051c82055c03f82f705fa3a1c1f1827f1c1e36cc0708209145109fe7438e85000e3a042b285671cb20cf40e1c1f106262f3a0abc11700fd001e05880051c82055c1308e9b1d16379c0038db30b8216fc2d781c31d4620243fd827f00fe0bdc742839717c20dd47479097147109fe0028e4103863a1c0038db3036e15942ac81f7041e396474b866d0c96130c6e741c3800a39040dfc5c10b5e54c20abc0051c8217042d79531000e055c03f419985ee3a120abc0051c8201147518db30ac615942ac929905fa25147498e870c963a5c3eb846d0f7e083c16f400780fe001c02a8f14800f02c474380051c8216fc2b285af0ab201fc1818ea3000e396c72f86130ca23a5c3eb8e8b10123a6c3df87fb02ae309a003c0051c8201fc1818ea3016201040db85c10b7e16f429485270a5a16bc13080a31d16202474d80270ff601640038e591d36379c74380051c8216f42b285670b5e3a4c257848f05ee0cf474283131981055e0fc8ecb1cb102c60028e4100730bf403f4007a8224ac422b84ac800b15942ac80071d0e256c118800504fe3a5c01c8e3302ae00fc18082f31d0a22ecb0c8e0f1c2239640f78051038621cc96593ad061e0c5c74783ed0fa20dc201cc0b1007209fc74b8637000a001c743815911760fcc0468439033239640f78663188621f448586870e4a0b520ccc005000e3a1c0ac808d07e609fc2e085630ace1564707804308ce0b5428a8843035a0ca40cc40b192b606fc0588263000e3a1c002815900aa09fc2ac83f3295602340668c8d05a9129e02195fc8163001402180b084ff09fc3018e3284ff001429394ef1d26190c01e80071d0e256c1188157011a10e4231862f1d2a21ec46e84090912379a133c159011902c60038e8702b2550203fc5c10b5e05fa009c439011900162de85630b5e15646d9807f04ce3a5413f8e1101ba001432286491d36129c7498469090e10f453b400580fe36cc00281ed1cb219b40dc80131d02001c7438559098602c434f87cb0a0330e475e44c38eb61d5453d400584ce3a546d9827f1c22037402685630b7a132c002802f188628bc519887b09ba56c213fcdb300fe004c740837d1cb207b413f802f188621f4418887b11ba099c74a895b046216fc2de852b0a52149c2b182d50eb61d5474d8e9f09921b1c31e8df90e56521c34b8e9309064a1a13fc0131d02001c1f98e8684cf004c74080071d0e0fcc03f80131d021d7c16a40b180260b54740407f800a36cc0178e970c6e081c621887b10fa20ec485807f016210e422080731d2a379c71190cf1c223a6c1338e350cb6198c6ad8e5884cf1c94393851d09863a7a058ce971b6600bc1038c4310fa242c31b827f1d2a02c41338e9e84ff01fc6d980e31bcd02c674b8db3005e081c621887b1076004c7408005000e3a1c2e085670eae02c4708804d00fa04ec1f981ad26120662058c0131d021d5c002895b037e158c2ac84c3292a147423684a104d501fe6d9802f040e310c43e890b10f620ec422863700263a04002895b046201fc74a827f1d3e02c403d804d009e3844a888e5881631d5c21c8de70a02120c058809315ba3842280c4390a3d09fe6d9802f0c6e081c621887b107621f4485807f1d2a197413390cf1d361c9c71a42678cba1cbc343407f888201ec026804f1c2239646ad95110cb63a7c3988686802736cc017895b0462001c74381ff188621cc43e88752596242c44e82671d2a039c0098e9f0e7212f41638e5904fe3a3c7618e970c6e1104aaa40139b66099c74a80e7005e07fc6218875113a21f4485887b11fe20ec4ad82311b4614840098e970e92110403f868b103a0b2a009cdb304ce3a54073802f03fe310c43d883b0a4e199c28088c70372004c72c804f00f610e421e95a71d25140614d855684cf36cc01781ff188621d444e887925be0a6c4ad81bf0cbe10e43308e970a02199c3a9871d1c22036c4d58e590372231c13349ab92b608c413c82c3058e26ac74b8667000e3a1cada88c70f721f2c0de88151d465634742471d9b660a6c32f86611d2e14043a98439000a2b72280cdb30536197c3308e97087200bc0ff8c4310e64b2c74f84bd1cb219b427f85010e5a3a6a32fcdb3005e07fc621887b10760a6c4ad81bf0c8238446f3826701c201ec0278e5921fe1c7474f87370a033a5c6d9865f1d3d00166d98a3f024a140474b8661000943fe740895b046206fc6f382670e3a3a7c39994fe8cc3256c0df90cf04cd001651f8db3005e3a040ff8c4310f620ec422895b0462379c070807b000a02b2280ce81005e07fc621887b107621cc96585010c8238443308e9f097a0df472c466183fe00bc621887b1076190470895111cb2013c330807a93571d0c74d450188723a04280866181c2379a32fc02f03fe310c43a889d10e64b2c4ad8231000e3a1c25e89ab1cb23b0c74745019d0204942808e9f0cce13fc2abc95b037e0992280c02f03fe310c43a889d10e64b2c4ad8231097a396433684ff1d361cb416382811ab6384227fc6450eb21a8225ec27b2be504962d785590c0101fe07381ff005e) (q (ReplayFast.packedGroup 6 0x46ae95f822aa31f20546ca518ba1564c8c8c048b5916a42aa463c2690b4508fe31a88c683a308fc0e849258cba24928bcd4e904c90c5e8f99159062e47e28bbd1690e7645aa4bec97d0b45457e28995d6a2ab01cc27080ee932b26546c148e983d244ca419c83311d1454e2178722a287538428d4c478b8617141c948f78b62170c40244bb82561ea4623444789f2162403980c110021cbc27c8429097623dc47d88e510a6111c3a380ee93d7199c3ec49e993d627a401351418dea272a896c6f525e944a6a889266982b1b8460a51218c9619543eb511d89a203aa889d37b0fa50cfe1ae879926ae0cfa4cacd25103a362a19fc35d0f624ddc4ca87991d221f4c19f859b16164cf22c3c4e10b0d17d628885f4a21f030c25b5089a112443c89a82592049443e12a825720f14226844914304a648b27c2c1ef1f0944062408388828b4adc0a249e386620cbc4f1470f9afa1c3c65450ff89021722867c1ef22b142ce8cb82852169425e5fa8c2b102e307a82ed32b1a3d40ae8158c28a0af327440e8ca6940727c440e8a02a057207460f4f6b8b6a0e5a4c1c9831ed6091c124907e9ed753748eb4983a2764484126902a8467260c7b5823b04653dae7b59132a09b013c33194968c6718cc3dd88c6a09315742af8676a06f46a414090a2a04f401479f813f20a140663f483969143473482b82412309034e38b80d29097212c4504f6b930608d488d4233a34608cc8e74f2d87f60ff426480ea847308e42d14f259e4a3cb4828824f20d93cb612c824d238d3c968de906504a248025b0d261100d23feaa88b6111fe2daa78ccedd09913c0e2ae96809dbb544c08c84ca9d47595c25384669d3f0dac9fa48d38ba2234a74dc88f133e201a74bce972246465c11991bc9d2f3a5c8bf8247220d3a5e11d8235222d1e3e3b386670ed517862f087e50f1e201274ad52f173d3a362f695b29d071e64a2f4df7a31e37dc83f8237235537de1268235209937b62e194f3270137a66f48eaf1bda09047414de99bee3a341268de89bef08dc11a8df68473417411c8e95046e42ca74ac239234e09348244239849e094411c903e9d2709e48a34c6fa6521f5211fd027047d1b6e3d89357067d08fe36d823f04ae31ba11fd019047e40e2747d47117513a2e6bf86a29d0f4bdc0464e858d1e3faa740c5670aca0cea20dc123083539e620084e91db9388e30993d6967b01cc59e483b9076388a72cc055019e03340d094aa9c8321dc7654e358b8e16d4a4c46cb981e30943658c2a9c671794b0b4e2f9c5e28d42778a2c9c5f13ec2788c089c23592c5e54ad1a63e2b426fcc8131855379eac98bca98cf0bac3bd4b5f96be080c104911c96bf47140ff91288beb4bdc34d85f495e7165c77d46dba04e46c2252c63b18be129436d43b98456046411481790b910eb61d68c6715e60ee41df8b6895e758ac5af4ac5979e2b141a8834515e5373e3d09381064d36ce74492c51ed530f60828c3c9b47167c1b69384888b1624472886327f21112393c7272601317e31d80370811314e04d80cc979f2f3c5648ac515a52f3e6298bcf069e2fc2629c347158a2f4a621c7550eae11ba620cc83076e2e0a5fdca831a8e03045c14bb784c24a620e2c637040e0712593c6af050e087258fc6131c5d2b76324844b0aea1a742c88422947f16442ba419780ba065a4d5c1a52a81256e325869e929b17942544911963e51dc2bc857f164d23fe1dc8b5491bb3f543f98fd091b7204c66544e389c650ba3a4c7491f0d00460088088918f014433182792a2d1d263a4916891770a14146916c916b453414991d484c7098c44ed47f0b4521d615d8bc884cb099478185a2906b3e940fd91d08e93081c87d472d9cf203aa395c50527390f661ec8f191e491c7606b8281058d1c361288f048daf3c9c79a87bf1dd10b0e13d82c28d8f097c2d145578e5a1aac24786d68a5306ec29585290aad198672582011e01197e3fd8f2c8c0716f429385af28224ac422a84ac8aaf1aec9b2427784ee49d21ecc489206d0b2e194956c858707c4189866503a907360e685a28397072c2d1427f83ee21720ccc7fb1b81055e13a9556816301045fd407991be211c05b400791b62442002c0051c8217042d7958500f2001c7408e8702ae02c40f895a11cb102c62e085af02fe001472081b7000e3a047458de7049a01e474380b104d2055c6008e9f000a390403c80411bce001c74081172a82383c7088e5901ae0a4c51341579d0e001472080790082379c0038e810aca156474b820b00fe0c0c75187d70f7e054caa08e1101ae28da058c0071d0200147208e5f176e082c74b40799bce36cc01580071d0203840ab83d51d1609340028e410aca156413f826901623a1c104807f06060bdc7518e8500f23a5c3eb87bf146d01e60038e810412001472081cd036e0f643dc8c011d3e01e472c866d000a39040db8c011d3e001c740820907b21ee43b7852b0a52149c31693cb0d521ba4350941108723a4c1fb863f033220d445a807b06b2012c1878940833306d4452894d0c2201ec41d88a105861c341654079800e3a0403c92cb097901e602780071d0208240028e41106a22d403c8359027e0c4c0cc8e3287b3001c74080051c8206dc19283d91d3e396425e827b18bd130e25e827b03e6317a1ecc52b0a5219b49e5869e84ff) (ReplayFast.packedGroup 6 0x58ae7a280e506915866ab48d13151255f407380e10966146483b4a89951229bc1f48e989a273d147e88fbb1f960fa42478d12aafb038483e907b2afa40cab01d6031e8a035c7ad426981c241d211cc2690471585e69383e91ad64194900848b23f9584e0708078ac1f597c7a2560381b603847fd55ff81c23f4a91bd235246e1aac7ea923725b645baafbc8dd0fe657d6070907aabe7200c5e2c3030c4d0af615e8bc497772eec64f55e99fd64ca43ec855d0ced578e0a6805701092fb65f693d314615766044808d0b3e04ba5f6c6a708ca37245f68aa70576349a611cc2317de20446104d27a7b2349aaebc20d03e645a28abc05d019538868ab8f871f9607c47dd82ff05fa0bc446e8fd51ed238847d9515783e608248b5916522b200c431d82ff05fa0bc48b790d922ae250e29a87f31285575617f8802a6bf36749af8d9e954f2a9c54e880f1549305e7b488dd1faa3f2c29a8c16aba358bc434c869283156fe51d95bd95ae01cc6025433943228cc14c8a368eef1ddc1844e399e1a3be429a8e38a5574abca1944bd897a09ec95555b59eb6083486055b3a3c62aac40e8aa0a3c720448f155b194e629c44078a6ca98b14546c4543f94de0a9c15e4bc397863f3c10491fe978708341058fba978350fc5f74bbf8cda1f3ca624b399672289c5e18bbf280e2f02413c19d019109d613a8826a06f40dc13a8273218956a68e88205237907fe0ff8f77041a44d20ffc20103fe3f3a628cc5103fe07a47c3559590e23622ac9c1a70119227e13d82812131209e32e87c307d2209c44f82c4ab1b45947c3845728164fcaa5ec5e711f91826a5e916a82eb3bdc35295df02ea1822abfc439084154fe07380db217d1c4e33287132a7d55f635592da90f71aac33284bd04f621eaab7c13f021555a63a18737246555965a59305a7024c12163c0db058d0f1e1e383f4aabf096c16855578eae594aaa6c45d0955551602680dd018d54f61b7808caa63118ca98410f821e5042a9cc02f2afe0712a9bc455256d54c63a98a7ea4b71d6492d54038e9e500aa93c3310ae9547e3af925a89eb13d469fc4f11a7d4b6e25e95f71e2d24ae96d892b0d0d546e12d809b11f950e632882611cb54e2612d9512a20b00dc0728489287202da204c037220a102203cc03704a2123c03c8c5e94ff199c9c444f589ea13bc53f4a77887a59e2520c631091e290227aca8909ea29daa62c7c72989545e0499544aa2b0f54a87c2a5057953fe32494eba58a05faa74d64d27f138f629a8a1096e708c416b4b538d864eda543c4eb150d2cf650d8ab900ea2ac2525ca4b00ee289a50dc07116790f5e50d8e3d07ad286e50d8b7301862d4a586ca1300ea2c325c0c6bb0bf22ebc1174ab7970210045cb454988ea152249dc93b156e2d145128071216d2adea498ab69277538449d95f500ee42daa70d493161142e65d290b91a6523d60b495b88a9317bc414886b11ea152273dc7210d82027c73d54dd88f208aaa61d065224608f48cb549fa0ca448c12b9200a933185cb3a4d319a621b343678d169a6334c43688d12a92f44e483e823d2351306615682a71831525605f9646a927524c514807714cd524e039807117c9521e8de8249224551de22091cea8e30be480c546f9f4a473c21e91cca8d755942d1499b93362a82a2fcfa528870354855541b83ae21eeafb8710907720ec43d4af1903620446c84a4f801e506a522ca45149e0aa41528a3295df2bbc2008af0a87f0aa45e2543b83622222a0dc47b28352e365c6886ea86f01cc03a8ad6986b1bd461a54178b9a505a78bc6652c253a9e7968ea68e4f18c43934ac587aa2b12767c7311d9d3a762b38e9c94633c5c51841c5805e071262fc48f18bd319e3f58c6695c3005c570447d8a1611f2262c5b7098938a62418e28a85f1e5cb1e533381364cca624c7af1891058626d81608da707dc36952eda5da200a767c28d1d9d50261d8965a9003138440050b796020ec45604c8f896a0a4c85b417982f211ec99f4b8d91f24f125accc8f16b2030c5c647b58be61ed4b0153c588ea4f1288ec3fb07fa44729ffd203232e0a3485a53f987662d72503c817140d4f1626a93c4a63f4c7c5cf411b86da1e7408d53f5876a334208dd357023521d6154887493370aec60e459380e20d440a4411b8f3a266c08d859306da5984a7387d2a6574cac6c14c89991233040e98c0c9ad74fd440f88171ad54fd66b188151ac94fae26580eaa7cb1ec41b08f7aa7af4af438053ad8dea168a2a0c57b09aa15028afc5d922bd21562f68854a21f139488753858a1611f4a7987a0a6f70894111862d004e1ed4abe53659e5a4ca29b1c7590ebe27229a7d3292a4d4d1e3d787ad27954c8e3d885970fa94c7e40b8baaa63703548324a4585760aa45e1429fabfe291414f8a56a613359c40b8d72a60f332460f81d319394c0634d8c8ca5f3489489981ef22cd15ce2b085730fa14bd634d859b19194b3e668881719914afe59b881716550ece1db83b316cd4a5e40f8c9ca4eb2fe4208c4ab095a10449f252618a0a4ec292fc57510ee54f28f9c5d904d612bc256850f256147ae03495bc82074be409882e302060cf40138ecb044619d4a568396a3d304dc4aa92f92bc53c5eab78f171b3d2fe637d8bf894870adc1608a42a3c7205c54f472b8bb21caa8d8c9172c85))) (q (ReplayFast.packedGroup 6 0x57cc22c93ee88cb57cc6c484598d1e0f8632583e10bce06dc2a292b1095e54a423c817f265218b498682f70ef50f862f385c32b5e12bc022812108450af60418baa825f04bc6cb8b2b1aee2e7c6a78cfb1992162c25d412f8106203c5d440819392020409783e1034e01043b195690352550404280590b5a0af21f0d5f30ec608e4ab483e108b20dac9af4459808206dc99981a5033a4474046808500b601642d684650fa6166c32a87d90a8a4ca4a088a49295d0f86af983e105fa1162232cb5719320a6464f43e1aad20f84232845887c3349cb0b83e91ad653ec74c412f81021d8c11c89c9025e06a409795f32ad24d7c1b58518825f55a44cd95692be6137c51885970a32067cb01809b064204bcb3680cb00c20f84236412fa56e04bc25985568a332f0c61244dfabe655a40a7446586061f4a0d5c5452821053e69981951022367a097d2b709be1464912921d20ee489c1a4843f2c2502064e482390102053c0d58e5f059208c4a7380410c9606dc0978f2d2bc629a41b58a3707ea10e423284530d26299c617819d11b215d2534c6a70d3e10e42328d7f14cf37d47828ef91dfa18ec88241abaad206ac7488a3708c62fb251bce5f0592010432586a101120234334805706da167c66281bf1afd06aeac086a727a211946e4414f9392053c040412f88c64cbc88e8089011a016c02b815b0356145c52484d10b7a04bc9948e8a829f1d9c231814f121b0694046414f8ece0104231864b036e24340a749d9a63a3422486d32f223a0224046805b034e167c1b6851714924d3a0a7c463011a069c08b814e91b34ca411283d2913f227c09f963c913f43cc805848f21e121ee2c885e3028916b644f916d04f2431222cc6271461053e3138d88810327240a7808107c32764a0840819392053c17e85ad08720204ab483e108b20dac4e4864b2ad221ec34f8a350cda283a43dc7670a2a189c9f74459aad2580c070837d20fa41ec43d9032829f16b404089c9047255a41fa814f28224a6422a84590c06236416487670a8a58040cb9603269a2a9a0cbc09b032d053e04083f50b5a10e4ab489c907c2053cb2d8209146a1d9c34d8515033a50ca2d6c0810b5a0dac4e4864b0b5a0bf495b80810d4e1a8c9cb87670cd619b44868a3b141e3d147e88fcb091e2a32507c1f3206645ac8b28079091e01dc0d28a0e921b4adcab485570966145c2f88c7105fe38f47a28fd11fa63f2c7b488dd1faa1aac206c48f006e14d42064557aafa3d147e88fd32c1e3f2c7c386ab0c763c5c48685568b5b272495b80810c9655a41fa85ad029e299c3b38a370352145a533c6a1146a19b42604a37939208e404083f5029e1a3c4a484c1147525261be8ebd03c60f0c03285f909a1053eb01837d029d16b695b864b0d4619b40a784c1146e06a40ce8a3305322862260c4c11f7607c47c344c18412524a0a7d5692c060574259957d1c423d147e88fd31f963e1c247827b177902064e48081029e03ac26084390b361a6c2d687cb10062524952941092930acc118956907c225244cdca352a1e29ba4a4d5692c0603841be907d20f641d483f90330d5618ecafb81f304f652ec96145ad8d3610e432581b70b5a504446c8a668b5b55a41f0894901c241941f4820917dd13060a7808113924adc26087cb0f9e0bf4401854714d22a6c0bb85ad133629ac0f98a3a94d745bc8b2853521b129a695b87cf0c960bf43e585470f8e29a4350851909be19ac1a48eff1c7929a6b0187cf0f96151c40187c70ece1a3c28b85f1284a305a260c9c9256e053c4a4960306fa58643b38517256e580c1be8be52c85053e04089c90966130434d966d029e1f2c4018a30829f192c0db814f07f25044533d42f1461130625992b7029e1f2c3e787c705fa200c2a384c114ce05de7e588dd02ed299e3e587cf0a8e200c2f984b32ad2266c91b8a3b03e645ac8b287f302ed266e3e587cf0a8e2a6c71c8361177d130625992b7029e0bf42f995692c06305c1be84c12c61053e0a78949854a3d147e88fbb1f960fa42478a68854b59441f48e99145a0a94526414faad2580c1be957d2c8502064e4864b047255a404086a70d3e19b49e8966d11b2053c17f88031c42308a46cd41108aa4bf20a7c6a70b2a17c46898a892c06038404d8df5033e455cb004081939208e4ab4876712920bf4b2580810872115428a83e1029e189cad891e313362074555414fac060df40a743e19e8a3f447e9960f1f96317c355848f0c7623620a7c0e1206607cc0ae907307c22fd2040c64b05fa19e495b86a3272e145c33585f118e20bfc4018c171536053c5388a6714d229ac539877f0101053e71c85f10d4619ac9cb83e126b2053c2ff837106563a2a60bce3d1e8a3f447e58c1711ba123c15d8d169c7b03846fa9075201641fc0a78e3cac971434aea8d889293192c0db964b01d61204b26843908aa145434889492c060df4b2180e1206641940f983e917e92526b2d83e92b62594470093811b82370c4a4565ba0ca480403c91faaca328a453482091d31593632592b70d46145c336964317ca524c10483e91451524e8ac8e9903e628b25f2d2b701c240cc832907503e60fa42ff85fd17ca2f9ca4981450802069c566564b8a1a591eaf98d88ac873d147e88f871f763f2c0f883e9091e2f9ab1ecf451fa2123c7e55631aafa) (q (ReplayFast.packedGroup 6 0x1c7a51aca352a2a50fa51acbc1146930861188228982f184ca534bef903e4f62152c80d1a5505de0bb8081054a08e2571c66710b516b657187d8854b216c33382a50b59283e0d4814e854b1d0c3a3922c82ef020415281770bce272411c961107c221ea4ecc1b70bce5844986487b8d8221d457095f9045d0a7e14f8a751b6a320243ac30305fa1f4a0bbc08104721b044e482a510ea05dc3b5887b113f142c5f7487b8ed606a411c87250a2e52a438b887b06ca0dbc63d808d13b121ee0d2808d182e580c4c58a3a8983227c74c4177939221d4152869b121a21ec34a80810cce08e45f68c17083a580c51d84c10f96283c0bb4c178d8231ec68d8365186608ba5f6c6950ea6199c36081b72a6606744fb862d26524c34633487584722724152808117da1dac43a850b0d822fbe3918a458b362efa43ac081054a272443d8bed0ed608e43928875034e14340cf808d2a3a4d244ecd6031476575cada960f1f0e3cbc7e7487593924adc3b5852f0a2e52a44ec8a45102e21d455749d993b2417453a840120ea035c85e4bed8ea64f4c5d0866704721b044e481b7261a27240db869504721b043a993d317424ca4333862d17da0bf4ad7877b85e21dea5f6c7d50aba319c3bc4be58f620d8497b4bbfa81a0bfc9aa4bbd86c21f4a5d0ce4313e52cb633787228f1f1c8c28b859728190a9615280810bce582411c86c1165a06a4391878f0a222ed49f7890d2c052cb62f38d890a261e3c256847708f21c8a228c01704551036ad995b0854b0a944e48081165a1dac5da82390d8206a49f7930f054e580c61680412bc6580c0d28085011a114402c850b08c22e843918e1d08192ed60ce9348965b199c3a981a927de4c3c59680df1d962e847fd80e5217d09ce13990a304de4262596c7530472039c04d819d2b322cb25d1c19d019d2e8606b8279206509ce1398e9296af3cdc7028e1e965b3f340728f4481cf039c0709076854b362404089c90bba4d14578876b0a1a069c04692b70be208e436084812a3a1c8c30f82a52a6608bc73d9603012237d47828f011df229046e042a59b1217745969457019e0bf4b0182a52c852cb60cf8d8895e3199c32586a28ef354cc36085f92d091036337857481bf54fc7e680df1eb504be711872282230e343bc82ee81031034040812f0222069c93191d323aa1ca40468fa515a22b2e598807115511036088812f010227242068e9111be47548e9872906d630941ea85e723a646f455481a5033a2b2c54487f323a2475c32583030a8a05fc2e29529095a012422a8422959736440418ba291bf3a44518440d825e02044e495f311be474a088c1111d222724040812f022210340d481a723a647543948af123aa1ca46cf87f315952bc636591bd1a660d44598440da3a63a448ea8729146210341b591d1237a06946128a89841e07e47d2914d11af0104707440da3aa1ca42064111825e02048e991d50e52272446b91d10222069c4a195d5237a06a43e18a891841250e0d38fb123ae06a4611894315131f0c6978351165904468e991d50e524f4446f88712baa04424a4c2ff0221250e17f91bc822346f41fa87c3154a06940ce83ab1ad2363c67e84f1165a2e842e681112751237e8ea872926bd116669384591b1e205c6cd48d7825e02048e991d50e5210344e444df92aa0cf2206d0531ada123c24591cd2a6e473a097c9c90ece1d8c097840d0a0e03ac1f0c68f0d360f82206c763025e27243b3808123a6475435587292a6e473426f87cb05fa475c87290530fe6103226fc7630d3621ec3b39537239a1a3c32591d3036e46f426f88d707ea145c0d2808d1f4a414c11c848f129245340fb854bab7a28b226fd1bd0ec61a3c34d87671d5a3abc28681a70bba165c075808d260a3e942a590e502f608e424084df0b91152e09f854a91af1d9c3b19537239a474c82995f3091e14be9848d18825f27243b1864b0ece02048e988d707aa237c28985070a22179c82995f327de250c0ce82fd21ca05fc0d2803302e654a417f82f106ba012421191d7236e04bc29793ec92870fd40d2808d1f4a0574a2148df91ae06a44e487630ece02048e988df1512250a565c2ff23ad250e95b91cd05fa250c87248df939257cc46b81a507ea02048de89c90ece1d8c8e98acb0872142c22a8463239a3e940189053091e317c0ae88df2156211c06a8093015d2b2e3b1864b0d4602343368fa5229a4fbc0fb95bc91af1d8c3b389c911ae144c283851101d6119246bc9c90ece020446b82fd21ca57546c48515034e4adc04691cd18e20bfc7d28a110a6a475a544c2fd21ca11548e689438c7600ec17f82f123ae250c8db48d78ec6192c3b391d3237a591c28a81a7256e4734351808d0cb619b47d2914d03ee2f3c187956b1102235c829848f18be2b2c0398a2c94d336249828a679c7627ca51bc665283502de930855d1df502ce02484ae800702cc00180b6933757cc9af48d98196455c5da4081810255a42d6caa9184a0a9c6514557895e14662a292b089bf11c4361954318dd12ee2f388030c4e201c29f93f688b3207457842bd8f324f42040c0810bce27243b387630a26141c28880eb08b20bf4af98465034a05fc1ea819d07de05ccb16835d27de04bc15e8d9888b31d9c040850701d614442898763139211941fa81a502ba1164046960288b3) (ReplayFast.packedGroup 6 0x388e917829124293886710829122722a3c83e4e21a25e2a3c8394e058cba32124a4c55512923814547c6630c6e1a14a4e94fc8e932a3c3a44e1f929207bc702d22f05264302647c17704d61d842d181190f660b3c6478dab1ad2095c707930f052a3812707c36525f64b542688516991f168c3d985a31176323c1488e04991f22ec8448c8f1c0b0fc47004c8fa14e07bc6548c8f226d095e8618ffb04ae4242700d12f242e36d612b90729ad3077c0f080171dcd344e2aa894904ae48cc14990c2917722ec8b54a8f951e07bc0fd8f769a1306940424c9f99222d6a647c6d11915321e98e8d4e990b18dc1038e65038930c67cb81c91eb52fb628b85f317824dd42cf940b0f0a559c2de842097832f0450b8077263a29f25e0c07500e24c745864ba38f620ca43ec4ae38a2e17ccade93750b3e1e14ad24ad19f2e3f4c1468f5a952b0a1c7c3491f830a247a547d1351f9e07b48b44a898fe6237489d8207246128fe2938a3e94f3487c7e581fb22c9247e38c82e585ca320238cc91f0e3245b414191a8923f467c90c828722c51e3e8b490fb040a456238cc2910516451a36ac6ab0daa247c31e9134884313449cd8516881b100499543d7891248820bbc26b0ebe1034166811900c213340bb90c32466489c83d80d9096a2a145478a9509d2203c53c8a930a8a169a0bbc2cd02321d7c03084cd0b463cb4392842102ee1e3c38c417788420f5c0bb88bb0aaa095c4a4d1390526424245dd03304ae43ea3c7c1bb1d7a567c00b8d5d044d1c669f7930f0e323fec2aa80dd206656847a2471984ae03648484555a0fa0a4c7fd40618232026c413806109922e8a135c26b0aa91086899825720ed10363af8719244e41ec21090c301b2103434a869b0a5e12249108545083910863af922720f6362429786950d361224910841d08424b142f194a102da05fa38cc75f0f1e2524544871911752a2639283d70a5d283e81980d921310f5e365848b29ce41f480e8f451ff640cc35583d692931d7c3c792292266459c4a4812f052206149094949ad0e07b42978fcd29ce1b2a45dc09b019222ec4a1c69b1b1122ee0b68d890a5e1a5436594ff0bc610723c7d59f0e3300346c4852f0d2a1a6c21086cbab8a122c243907487af07b4647426584ca45b48a3828d21310b7e91491a3051a0a1c85f837d22cd099613288bb050e4312132d1a90526428a0bbcc85149a1394643412fa4520a4c85f4081810205dc1f0812f04ca176c1eb82df23a21b2c8e9873b034e575404691bd1f4a2a2456846cb8bb6327a16fc5db1d5e3ab4700926f1006199c38c95b70f324942132c12f07c205dc04085db100e344c132876b0a26344c2ed880704ca1dac28680eb26fa1fa44018d090caa4e043388799256e47348e881a72baa02348de8fa513161f0c16f42658fca1d4c5a58c31028b067c4fb412f87c2069c097817723a602040a293d3033e09946b491d10d96498c829934917da42aa365c14523a635a48e8873b155209940cf93d320a64d2485580d51f4a53ec8e6848f1ad909960a291d304ca2b8c5e0826527a6069c38f885b0a1219c404689130d9505168e981450f1e474439d89428f1f1774333864b0d3a0f5eadb871e828b474c132814515c647420a2c73b141d04be1f0812f0b2e067c0d485dd12921dac289850d0a2a05dc040934921560f5c3c781450f6216b20a2c3d102891e3e7568eaf04ca342436091010f1e0d840a2d4e9239504be1f089490ed605dc8e88081034e1774289850d0a2a474c4e492b7239a02347d2843f028a04bc6aac7bb0fe635520a2c58d028904be8eb953b025d25261f089490101366e53a8d8f955a204455749498bba4d143a993d315e2272246fc09308110f864a488df07c205dc4e48d8f23a2474c39d81a506d6309454491bc9b1f02046b4c66710b608e246fc3e111be252244fc5e70a32586a43dc59b0b590f864a4887b034a0f843b5817723a202044e491d320a608e43608bb52156227c5f6c519011a47347d28a4181260354520487b87c202040bb887b129129de247840890f73a4411c90531392474c43d852f091e06ac8e643e1810205dc4a489c907c21a6c28c91cd0ea6473c8298239095624345f68fa52156037453b43e182ee02043a991cf23a625244e4869b0a3247342438e910a5e2e841f04c2d817e2cf24a4c177010230b46b493d11d5a474c7578d8f1c02200c43885e924de1c7c38d866723a21cec11c94b119de25226c7d1d320c24d7c39d92e323a135ae0f68fa49ad309948e98d0910e2216c9af86670e764742695d45f20a5349e07a800a985b02040bb8d69185a1dac4e491d32be64c3c9f78d270a0e34aa616c0811ad22724689864b1ad617a440387e5033a30b26b5c17701021d4c6b489c915e2192c33393ef0472473c36091ab0e46414c21680e301b21de47d290ab033a57926b4c0812c8e56546844d2f81ba42aa695cbb5033a42ac06180bf1721349e5da90532156035405f8fa51a4e53ec8e64d27891e06745c54d1b82b605342ba4d13836e06ec1324d0984ca1b048bc477b836e4ca49a7930d0ef533f62479032998b039cb1544318862078a0bbc08102ee57cc2f48c9f900e1af44389178993332640f481f52269326687d820122d130b63a989f71861308e82b8c80856f400421142a385720adc1514bc18e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488c8b2829321791a1649b87268d073f347a280d91eb518f6919916b0522485a097c12f22cd0d4e7c38fd11f9e3f2c7ad8fbb1f2e18ec3e18822851f38ec91790c1052a4852144cac31496282a045cc311fa50206040808b0eae1d5431e8353059a168c94c8289244a489c83b921d048a468c9c48e05217e29041a44289859a1d5c3aa83f325320a243418e5b0862381432a87d32aea1d5416685a30d0a0a3c9f7930f181e283c0fc87cc8d0b48b48d2824520f11a0e94c846b1a8618c65e0868286a718f4040808b051e1d543ab83532aea544453c8631244a0d249139077217e290490e463188d60a243188c850d07487c2208fca8c6311ac1448bc119090d4e31e808101160a3c3aa87570e4a28fc118825b0d0a01044a49225244e468c8b3835324560bfc8fe81f9212d0d4e33186ad0c621eec3f99257125e24cc957892706a61a0c85f8439265d2526297828903563622144c6cb24421b2c4a4428585120a12342ca790d0a425a53cc1b707f2195c02492b72822269c2c7812125451a163428a7897ef487c8b281f923f51b565e08bf68d0b11ac34286d5190b341c69e88171a811b565e086d524492f0621d843d1f9d24b621f8d548f9b42cc8ac46d5869207ec8b3463d8102022c31e82cd04d61b0411580172ae60b3413586c104561d543e682cd0b461d5c51d8c0f0daa02ac83b47cd8e921c860d294aa8dab303c2788c1e8c7b0204045828f04d618f484b86712aea1b043aa8757080631ec0f1892d0646005c3908c472a061c8a31ec08101160a3c84b828f0eaa1d5c97c852f0daa4d4c31e81ef091644da36ad22d091641e235eca0f0c7a036486081ef212118f680e81ef20f118be7fd909921822a3c8484555951e198c6428f44877718c431b9136862f0d84201428fabe60c5a144c28921320a0c8514289851e0a248a3431790e20c5c16685a329620eea18bc5e9100e1af443887550c4e09ac11780171e2a3a440bb95730e910a1685d9163050a467a048c3170f1d022e04595f3011617a440388710102024416685a3133e0eea29ec295051246a2048c08b0bd2201c3f385c310e2200c04887610c4e09ac3ed822f16a6005c78a853d03c619d421081770602100a29ec7490f3205da201c403226a3ddc10791228807100c10182051f9d100e8ff82071f7502d691791a5051a4302048c08101160b3c11885e9100e1f943f385b90b7e21c44018b4b0ebe3bcc796862704d606ec1178b530d2e3a1404894b91846155429e8e39060200d40bb88030c4e1f6c36a8d43016a210494a957b1ac218bc31e840324411b56b1e96391d3114f61e583cf026a066c745853d0b410c5e0fc81ef224505de8158bf4811702040bb808b059a168c94c83170c96397c6df8945001e01141f8819d29421f34716817328ea50f493b82f917821b5434d8d6114d64d646448de711ba2a3403a8d4297834c3c9f78555015633f23e6cdbf0b461c645e086d519150c5e040817701160b341f992990ec21f349548e2d023206746708e05062e4b542104317862e4fba702ce5b0c2a0694a55822a862f168c987855501560fcc94c83f119fa0c5c17b8336862f168c987855501564a6467e830305ee35c4b1a8317198533f60b995af02fe0e4c2f182f91ac229ac9ac828f052243122aac5552065338635294a11e211f363b0808102ee022c16683f30b461f34522819d15c62f043e98e0f06062fb62d895ac97834c3c9f78bbf01562f0405f8b8a9783430c12290a2977f41f481f828d1ff52b8e6ad94a10c2625123e6c08107e64a642d18ae30fa6195472d894505f2003400783f1033a0cdc06494c90e32379c3e68c8a95c721ec9874a4583c2077c309800d128921ee1f88718886301044d542dfa0fa40cc143903e811705dc0408a3f04b6362429782e50356022c3af86cb05be4882045cd8903560b943b08c8f01160b946c48a4515a221ec51d8ae30b3631fc218846c948b010476580592a0e2efa43dc2e51b122b4452293750f6221ec5e04a459b12077c0f0800d148a2fb2045c52f1b1255b46ad9375148a022c95b8e208d0b29e43428cfd22d5323e1328a89830a1c6251fc2cf01010f5e365922707ae41ea16fc7610d960b7c4a4c48920f51f3653c963d0d0a45a48b590331482426236ac75f1cbe1a6c365963d244e41ec7f992208d0b29e4b1e81fb245a123c83c41778e4a02040bb876104d6323c11882cd1b122524711868510864dd4345cbe501191a16172852f1b121b5451d86851f9e587c86046858f723814342909101aa3dda342c7b90c6e53f443e890b0d0a1a2c32e843915c63f4a36ac6d5245a44d47e790c120f203540498ce08dab1ee47028e3b0daa081c1028dc31b8258f47dd832903be07843c29567001a018c3d78a3f0b36107a36ace4d1c9644dc89c90911eee024c06a820f005602b48918847065220c4ab386d50f9a2a2271dce39040e3f4c7ad82951f9138e689c9091052a44ba702d07d203a38147a24e238a5e3624ab6805f1ab64dd462986130a8a142c046841d1c4358f470fcbc12b7d25266c487b905ca14bc710894922d245ac819916d21f6123c32e8c8522ca3e1c22b8043281602324a4ce1f129138866c487b90a5e38848b4916b206645b487d848f0cba32148b28f8700865632710cd890f720b940c28e231c4207bc89c8291225d) (ReplayFast.packedGroup 6 0x1c7c0b795f303ba0244168823100ce077c8bb893f176a0d4c28181f9087206ac91690792182487c31d848f11bd019e1f0849b063a015c040906107e61c7caf9809102de199c974871b0c4a0e045da953108aa140c9e38067034a28fc1f884c1050a322a033c1b7008a0c0c9ab811300cd0e06333871b0d7e1c7c83092e9085a166c3e681a5033a5284aa0854508d2261c4d384ac8103126c1f083f302de24dc040805701220c741a9846308aa1a4c2cd843907c20b4411895f303ba192c0db849b07021f543d68de50d520fc40d28719147e295c038963d11ba3f447e584a51e890e0649b808106a6118c22a81dd0606069451f83f105f2130438c9649066e0e04038961514990d4e44f851e863b0c74135849b01223a440b7805710b60774333892e863b0244748816f03ba05bc040893709360d4c231890c83bb37e460f409182de015c0ee83e100ae4f44048826b272a05bc31e8a0e83bb57cc507409180ae05bc507805727a205bc1f085e9100e57cc31387e707e612ec9ca80910d9614620b7c3e100ae119418e841105aa4aa4323889f0b360fcc280816f22521c7a0b7c89f0672166c2f3961103720c0cad794ed15c259642e085bb0b8a05bc4ec956708260774013464780ae0c7461283e108ca104416a81ab1ada069446b8acb2c79140628087d28823015c4cd831d84d611941f0805705aa21ec5548c251946249c0ce83650f620c846db831d0822100c9ba88ba8823179c02b83e105aa067419087b106ca3a440dc866d2b3e0034032806307e20cec52086470eea1a8479984110d8a11542574a418bce1ec402b8b57187215642cd8add2c350c7643d805707c2119416a892706ca328c6128aa9063a35b2493c84318f63af4ab68926863b0c742018ecb0ce624b64e688bb8fb20f5e2cd808c863b09ac1f0805705aa3a44168866d06fa5684acf8ebd063a0034032806307ae191c3e486a107e2582c3ba8f330d8a450c2a2898687af1ec45ab8c390ab2294456e83d690f7015c1f0846504d60b549af89810c7b21c42f4880716a61f9c0d283f31b6e08bc45d94ab08051196520863d08ca015c1f0887b113e179c0ce82d11946096c647871f1496499a43dc3e108ca015c43d955f148206ac31e8d6d07ae328cb29892c90f70f8402b863d08ca0b4412d887b1945292e06793492739290602b899b08c918f602b8a312be61196232826b0c7a0f8402b82d10d82538c61286670a651b2e1dd81530d9518f61f0846500ae309431e81a507e61b2e04883bb011a118caa6463d80ae11941f08ca307e218f41f98c2501220eeca8f94e70d9635b2232ca411d221192520c05726be015c9e8826b07c221c42f4880713021b0c0d283f3045e52ac1dd4a3f9b0a2caa507ca0f2c8a365a507c819101a36624a4ce671db60c4c7664937926e2522505cf070e523c2a4a4d22d0e5248ba49fd2010e7647fa49bc72f0e7648ca499c08103be0df43e64927994630941f6c28f07da100a45dc1b90cda559243ad63723f9208e1428bca87033e5c7c38fc907023eca3e6c6670e3e1c6c83086bf279a4ba23d9c51f0d264fc23a0c3f307751a163428819101a2a82342cbd7153d14ce1f980908a33015c1f0951f16964b8c1a944bb81024b640ef449b80ae0b541f042a597de0a948c78d28854b206c152446580ae28c2226c4f9127d0eee1dd8c4d22b10eee1dd81ed2c72448a1ddcf7703d63eea1a9c3530e5244dc8b581ed1fa10d4e8b6913903da3f4a0efc1df244e1cec91241df8e821d149164081810248a4394922681031cd43a0923280af0f8404085e700ae077c9548353059a06746df83f325322b8c25784ab0b8a06943ab851102fe023418187d3124d0d4e0ef95f301020eec22685111b12179c28c84af0b8a21d40bf41df80ae02042f3960907c209ac0ef82cd033a35a42d181191bc212b425782b70ebe144429f946d09760d4c1b287d286a709aca8e87b30b6e095c98793ef052a2cfc700832908050ade2f3817f15c2170447e41df8102179cb04805704d60f843e683530b6e144425d8757059e08c484b82e508ca126c0ef804329f1077e201828f065214cc771892903be078473a816d0716003430982b688cb179c24184af0b8a05fca3684648b6f017c6294465a12e100c0aa8e1f1e8a3f3c7e98fd11f963d6c04980370d090d4eb04951d0ec1015e04085e707c2015c1a9825b25320464257435380ae02042f396090e4a0f8423282cd033a0fcc94c80cf095606943ab875f0a220234411835288cb015c1f095f3010211343ab8c8f05c911361dd95f30bce12b42e2817f06060bf43e98d88877706dc2f396110c961194348869b14d1015e04085e72c121c941f0826b00ae0b340ce85a30232033c45d84ad04ae1d5c3af851100a2252484484bb07764c3c3dc96830e9254f404840578102179cb0483e10f9a24cc28884ad09561d842de85b70b86171423c880702fe24dc78a844d08b6015c596857492670f8404087cd097624ca4a4c7b30522344c0c28e00926724cc84b494382a6023249bc749212d1f362f3875f095a12ac2e185c5100e05fc4a180470f9a3622499c74904ce0242497c36b012124b61f88284924f200c9f7930f15a230b485e90c1218e24b48614823834a21ec144478f9f2e2a547e940918f1e02448ff81eb22691f362a295a68e4f)) (q (ReplayFast.packedGroup 6 0xb7c56e4265906a015c2b884b3037e19440db82610eba2514796800d001e0dac3e992d504ca033462493df0cee4c3241ac0570ae212cc0df875b0eb230c451d84c186d60f82259c4c1096628c23e7c041106912ce2b884b30982247c0df80570a8e01545d080410f9e29ae0208651036e2514a8393470b591f3e34d80888967130451884c1123e12cc39ac453212d151e13982e48967130448f81bf00ae15c43ac869b212e321c1f082fd0f961f3c25986f50a5e4adca3785472656103453581f31f9512ce17e90970b464a64a37854706da0abc9958b09086201dc25944c1923e06fc02b85710e6a1304020878f15be2cfe02093732a811e3e32886f31289130639a891f0f1e2764229c4c108a645323c7c571037e015c379878e8ef70bf43e593908e6b015c55386e70dfa247c3bd8adf037e15c432881b70e6a0104aa0925b26ca368a39ac77b037e276402b8aa70dce1bf42b8891f0ca20f8417e87cb265a504439a87e5064d1cd60db8bc10e6a37943d98b3e978306dc4cd89fb18621ecc3164bb5a39a12248e74aa7837e015c3c785708ef706fc48f80570ae219440db86df0de61d643478e5f1e5a4dfc9c0877b0f9e0f84565498180ae15c40df82610f1f19444a287990eef01149c84713a3aa1cbc8e846978e6e1d1c91744538982114a342c685154d12eeaff907c896708dc7cb41bf837e2ed45a984b3271626045e382ad15b912ce5a984b3054e31aa259cadd18d5114eaeb8f868863402c83a853520fd0f8625d8f8722b208248a642df85be03843c741bf837e2ed42b880571782114c1f088a727de10c426093931f0e03848a643e18ae2015c32886f3128a0104022800f001a2ed42d183e108a62f040df8725033a4e4406582ff0966262c51d86970e2608dc0708f968e2741f4819903f1e8a1abc96d4697a29a46048ea8fa50d5e1c4a229c0570ae22ed45e081bf036e1d647968c2f114e4fbc5e186e318620104aa0805505920da404484530d2e3c542958d1b0ee21dda618ccc51f4a414c07191ce985f015c3ac8f2d0ae22ed45e08651036e1b7c3798945001a01146184bc184e62f045e58a570de62f0a3e3c7c71f492f0e32885a3128a0ac4020914d1f4a414c26080e30eb2473a0dfcbb5037e15c21f0cadd05be08dc5e141bf80ae362437985a30ca225140bb8045008206fc17f9390837f12ec0df83e1046e45325dacbb500ae15c41308651128a30bc626800d001e209a626cbef00ad30c62f48dcf02fe1714a798db0985f015c2b8875d28720996132868314ad2fbe13082ce97af09cc6354bc3a28e09ec8d44bc184e64c3a5a9cb5315452eee59f87358e6a1d2c8ea4b3fa39e1cdc9144b2d955e204c55148b7994632744098ca888b3450c22c85e90b8622da4c6c78925d9116638186b922850a9615284588ae315c413148758e0e0dac5854719a26a41e411e91a48cd344bc8cf823d20e515c62b88c8f179515c61318b2d0a662eec596836b167e2cb402b83bb17822f0c1f885710e3231dc43a45718c8a15c42318db9131a13fc3348d1a978745b489c81eb24052f067338e4b03d63b6a5ddcb3f176b323c6354b57a91e2cd25a9caa910322ab2486c69b12192cfe596805704c61d6c2994b2d923e098a56fc2731481140652584652b0e3ab48a691190a02126a544c5e915112b768a69181050e4752565c1770bd2263c544c68f1d0a4f22474d1cf11d2459a525cc99229a53348e8446588ca31448a6491f9496247c5448a40923f015c52582cf0de6247a54fc4f31acd2a569e889f91ada13b42f48d4b0d2629e67f593c894d305fc0b681ac949b05642f481ad031e05fa525c265141f283c520cca3252e3202507c05705ca282e37982ce93b32fd4612881f183d266ea958a9c870312741c0498d88c602320efc1df1d79252e33694b6927f40dc8c549339776260455482a7231524be5e191d1237a083c7d249279776260455482a72b5244620ffc1ff22323e9410391d091bf064c190489f852a472a3e3d1cd087e474206fc0df0f8e3e9235fc463008253e2341c6bf0d05077e336959f00ca077a43dc29519450a3e2018329051d1146309861508a2078a42dce5b0c263b2a41ad5070b591b761f9931b2169022e0458fcc8db34dd44e681e681173d6c7cb8fcf01163f4c9b48ece8c0b1b6430286dc8f9b580c695423fa0f23feca5f823e8f8f34bc8e746cba346533c83b46c5830a485a35fc6bf20ee035485f46bf81c603747fd464781b653da139c27315bd18f67578ead1a3514661488a368a031f1c3e78151271e5762260c83503ea07cc7e744bb897607cc0f88fba89773e940fb91bc894b29cc03a8d0c893707ac0f491bc88cb31446b5911888bf37944c644138caa1f4a208c285100d0f86819906503ee3d121c0c4d10a390d4e2c8859b25610c762d9894a850b16cc9fb41dd8b6a50720dfd147232e07dc7cb41ab83ba30920b7ca0f26bd02468b391fd03f24892040d50b1d0d019e2cd9657258e454a02bc067012205bc02b81ab04d6126c040867118f624cc0f1955d06ca1ec40328063037e166c1a941bf8a0206fc2ba41df80c630ba0d5c06700ae1fb4040c05700ce05bc4998091126e282c1be959f1d7a018c3d8808108aa117c2d785bd095e450a040c51d2a46147a033c31d00ae0f84aaf83e109360c7402b808107e6) (q (ReplayFast.packedGroup 6 0x63c069450180ae02043a8874d08a605da27fc75104c5135e2f39606897f2ed482944b39f96487c220921c837f015c0408751037e12cc379825f0a8d12ce02b81bf0ca202043a886b509660b948d582728967015c0df84b300821e3a259c05701021d343a884530f9a28ea097ca4b025e5362232c5910f161f421e6c16d07990b5e1fd83fd27d506fe04080570e9a1d4452590970de606fc2d18a4b08ca425a0dfc05701021d343a88a4b04e62f2a040c057037e117c040408f8d7612cc4474081811e12fc525808f01024e5416b84c19d3e06aa16bc08f097e09940408057037e1aec0dd93d1146227ec26082d6825f04bc4c144c19462015c4ec8a4b08a6097c0208c60897f015c0df825d01020b4216bcb0b05ad12f6a958aa289770bfc24dc2fd272108fe8299033047e41d2040c057037e020422fc25f0ca249521ebc01718b102061eb805701021bd404787690a0e03ac2888a4b0de21bb40df86bb0376425c4538a3b26520624046845e87af06fc02b95010eba020437886f50dda023c35d81bb07ae126c25d82df85be052a25dc05701021bd4167412fa0a640cc3198ffa8103015c26081bf046204bc04784bf1496229c3dc909707aa1c9451d84bb06d606ec9998081223a4d1a25dca4b09ae12ec27f80e1097a40ca27fcf771f0e15547e744d79496453488c855523a11306097808f097e292c84b88a700ae06fc35d8874897f015c0df86bb025e097438395010eba023c24d895700ae06fc12e83d72972052a1ebc1bf00ae54043ae808f07ad126e45392f90d7a4fba232c0fd1d72113e35d849b04510b7e01194ab26520622097c0570de604bc047876905be06fc22785a301fa3ae4232849b8fd217a40b9928a88cb015c0df86bb0e4208b2227c5a3011e03f475c8a4b1476015c0df86bb0f9a08a41f0cddd097e120216fc12f00ae1bcc2d183e11d7203f40df82df00ad0f86047812f149628ec0df80570de6168c3e6809b2ab63ae407e872d00ae06fc04786f314761f3404d955b264e05dc35d81bb0dd64ca43f487ff1fd619dc0b9843321fd0b5eaf487d2825f015c3ae8f2d037e1aec0dd86eb011e0b5c99495010de60f840c48119029652ac26687490d0628b45198a27145e135c09743e180ae1d7479681bf0d7606ec375808f05ae4ca463295010de604640a5888f141e133400b800f0fd204bc972872707c2541c3e887ff1fd619dc2b1856907710f863a4846b0da90b5ea80875d0de60b5c0a5872107af1d243418a3a85af54043ae817725f21af40cb41e984be191435d81bb0d1e4ca44a2862d261a003c633955a811f015c0df808f0c8a015c12f9254832f29d4556881d1545023e02b81bf011e0b5c1f08465032e0f5c37e81ab03d205bc2278463093a147427f808d0cd60dbc99984d0889f06ac0b78bbb11d22aa4072844f0a0251cc3e5803f0086177c9b08d8687af023ca7380570c8a0f840df86bb0dfe0b5c23281bb24b62eec1eb93951ada07a44748489291504462e487fd02220c1a232c1bf07c2015c12e82d087c3023c02b81970dea539c37987590eb60b5c48683e0889f453424d911887c3229c0f488e9291612246b98d71101e359a1c0c3c30451065e02b82d7011e06fc0d2819685af023c1f08a3100ae0b5c37e81bf04ba191435d925b1e5a2eec4cd838111d227621c0cd6d146213c454a42d787c20e0404780570c8a06fc38986930f5e19ac16b82b30c7a023216bc2d707c30e040478057037e1d643ad8f2d098223a41f0844f0dea539c297948b091207a2227c3e100ae1aec32287070d1e1d6479686bb03761914316844f0b221e2c952444f8eb253bc76f814a87c3015c35d81bb0c8a1d647968a888703015c9e8875b0702023a0f4d053206607a480e438182ee561c02b93d11b121bcc2d181bf01fa0b7e2f4819702a656bcae58d44832f52ac0a5408f8e821a5c1c0846507c206fc047857081fb392c75682491be9023e02b81ab0c8a1aec0dd8a3b0f9a117c37e851f0a362944349844f0be614a416f8575011e065c1fa836f06ca1f2c0c880fd27211d0634b838108ca2762389ca310d7606ec381898d12f6493a34bc38108ca015c3ac857181ce28ea260c0570c8a1aec565909687030f8402b8645037e1aec0dd875b04ba54040f28701223a263431686930cd60e0402b81bf0d76097438085e51d3604640a58c4f129a003c21143e189820f84232939489671fa41dc43e189820f843a0939481cf12cc2b891cf01ce3f322b8c0e301ca3e92260c0570eb611940df88a70de6117c51d44b3a0a6039c7a2445f8d7608ac04d87cc87c3015c9e8875b08ca05da132c6970e2506fe2b8805704ca50e422f81bf07c201044d584b2837f13042b8805704ca50e425981bf0ed2010432881b7128a0dac0409347003a03ac28580888983117c2b8805704ca50e402084b3037e13044d583e08ef7414c81981f120c9130672f82c9008206dc3ac869b0d1e3cb49e593470a56576222fc4b3037e3a7c02b8571037e09942598651036e397c37e86e707af496c79693291a76368c1eb43e184e622da132c45f07c2099425981bf098206aa22fc3e104ca323c45b43e1896606fc74f898100ae15c413284b3037e2a9c37e86e70ef6015c32881b707c228ec618953714a21ecc69d82df8f5a117c9944265906a09942298a3b1796) (ReplayFast.packedGroup 6 0x18c765867100b2567c032805700ce4c3c45393ef127e0a9c22f90ab23aa474488c8295040a472c1f791bc80cf3b2c33980592b3e210c1b286d911750196040806300b2015c032957528721cfc421959f223a022c37982cf00ce024405ac90f1a11024616783f30b461c64a6187c3194e08f4614408b8102018c0329575223a0164acf88430e7e015ca1c82d505a20974033939518d612fc05a820507e64ffa033c365025d0196040806300b2015c0328ecb2b3e19c404586f10de6168c0338ecb0c26396c421873f00b2098c227890f07ea0d8c042408b84ca4e544998c6b08be06244934067832e426c27f8c2280cb0204031805900ae3b2c39f88432b3e18843388675025e4dd42aa832906460234a5580850b36098c11780430296599c62384670de6450a031c05700ca018c03393ef02de1d74341406780ca018c3e693ee80c7019c040805700c602443ae86830115037e309853281171d6c3ae8a3b14ae037c167823104ba098404580b5040e12fa06fc75b059a168c06f845f051e35a206fc4c1047a0d94522409180c6019c032805705a2097413082d5035622dc0698ad1097e080c36e406380ce020402b87cd223a06e451d8a57127e1aec22f8b5103fe19b4322959f1d7a3bcc2948425002e018c92f822f0f922232033c0650102015c3388067064a09f43a880910d09019e040867100ae1ad414f808118f6015c11f874d0e9e037c0338365125e28ea14fc7510e350a760b9839484fb1ad438d93ef0e9e037a033c0570e9e0b5c3a680810ce21ad40328067190e09f414f8fa528ee474213ecc87010206e402b86f5268e4f2c2978465081a5734259406580ae108404080650eba1bcc16787510eb6168c3418a3b14ae0fb495484c70981019613e80650f9a065a13ec05708421bcc2d186df0dd602043e6827d1476295c14e893f21564754227889e88430194040805712962d4c048c7cd05aa0b441f9939504c2100a032c05700ca1bcc04081b918ca1b7c37880910eb61d44167875d04021a0c1f98a9b223a100c96a8569145a28ac2678e29145d024602b806501021f34048959f03c619c421040918de6003400b878f0296098a032c06505aa1f3425e40658102015c74f866d0c8a567c75e86a1001a0074032965506ca166c04892f30dca1b9c22c89868aeb0fcc201432f865e549a2b8c6611d5915a6585932925ed04be0dc8b0b025e4ca44964555a6e6235a210c7690102015c37886f3147607fc497929906c21e643c288f70841151e2068c868a7b0d9420181aa847b1c645df84bf098208f410390a315a214f442183290cd114ce30e87068a0302040dc80570ca22514020892f02ee425c74186df025d131e1ae8a44897f12fc89c4091837219b4350859b0121130605a93ff041e0814568885b292e12fe848828d221108066df8e9e831309940ff8843065238e40c490ab04024302229cb571649113e1c08d6884fb19c463d8b4f1e6509e6851823d212108fe04080570d6a312a0dfc2791e8906260c491d510f6472a0c4c28104fa4862097cfeb0fa5034e5968aa881233fac63740818122015c04086b501a604bc0df92f3031201543e787af0e35062602b80810122034c0c4823f25e6114c26041bf825e062406987b90122020402b92f3149606ac13195132a6608c437e871f2ca6313c26381bf089e166c751444f9812304c5ff95cd0802151a139d2251f9a10fc90e423f825e062406980910102015c51889d9047e09cc59f845284e74bcc02b423f93b24bcc525412f812208fc4ec80d3025e13020dfc1bf0e961d148e8423f825e0624069809100ae292c22986510082251412f8273047e3a7c45b423f94621e6425d87d2837f473c3a392248313020404880570d6a06fc38d866f0e3e10ccb29812f01a60b5411f818906a61d242604353811a550416fc59b0086119a0dfc05701021ad404880d3025e06fc11f853305be09741f8882285bf024416842799f2e08f47bb423f8ca2098474f8700837f024416a412f80ae4bcc04040d380ae02041928091272a034c525865108a601044a2825f27a226ac0488bd681a74e549e8832505a209842994091847e015c0408751025e126437a8091098a1bbc069874f0e9a06fa11fc12f00ae02043a8874d0de6229c52584530082024402a8d0901a506fe35a92f106d61f4c0ae81930f1a53cc4fb862c8123015c09781bf036e02043a782d7047e4d1c3a8825f04e61bd4069874d06d616b41a98bcb191602443bd848917ed08fe02b80810ea204bc0df825f04e61bcc98741bf80ae04bc37980810e9a1d4452588a70f721bd4607823101a61d3c392836b0fa61e742d395cd179618bc25f8547047e09e42449166825f015c0df8501089e020402b874d0ea2292c45385a328fe544c0dd81bf01a61c9435a8a3b025e1bb416f412f9496168c3838c0f0c9a02ac097444f80ae02043a885a301fa3ae4a3f844f00ad147602d8466837f015c04087510e9a114c3a7857081a7015c040874d037e034c3798d891742147402a8a6b00ae020406986f30e9a1d4452590968a8f41d48b29131151e487a28ec6f30e9a1d4439a40d3837e015c04087512a26034c13185018ca2396a27fc0ab2921034e04080570e9a1d4422990970102015c35a8501037e544c27f8651036e1e3c006800f002a01142f48a7902fe)))) (q (q (ReplayFast.packedGroup 6 0xd8a337ca3f16490d8e0ce8362897f15fc29d436387de0d741b18c1f06d60fcc25f8363173e4c3c551959d0cde01c415388431f4d19be64e8aa3260e56748a744bf86c60da4595436f95820a6459a4365824618c21b1c19d06de0d9429484bf06c60dbc1b28343084e048c9f788a70c620a646b744bf86de0d94294836306de0d941a184270246203c9f788a70c6235c21b1c36f06ca0d8ca59436f868612fc1b7866f16ca2f54091842719822964318c5cd0c6119be1b784bf17560dac9f7930f0bbe229a1b7c4bf0cde0dbc59b466f834a52ca330cc8b18aa295a31ec813166112fe1b584be8c6313c473544bf8c62203c2948427097d18ce5c58c55144918c61b494b28c5f0b340b745df8b0a16a629292592c4d169e7e08db68aeb0c342ba83088b4b322c1df8cc28aeb0bdcb37457184a2473a00cd4171ae1004600c80108adb38343cc8da30f5a534c3d7935709fe0c24b3082ef1cbe0094b3145558a1614f22a7d12d0b4d152e2998baa8a8f1fa417183c306ba38dca32930b1d02424ca8c86df077114f697b869b222514ce4098ba48a532ea44078baa8a37541493488d28a030afc1568bb880fb013403e411b91c2046c6c444ff837a4d9a273c5f709b3521468144c799a2203c66744c1a9a619440e7444f889e33fa25fcaad185212ce6678c551ae10ca6278832885cf174417340ed89b203b2169c4db05a50806118820088f711eca6e439387320e4a0d0c35103411196015951688c315b474e417983764dea010c02102f111660fd904c88a709144d2444f9032340a212d47f2ab62d22210c8111a0510365bc82991a6d0fb6338876887d7134c27284f727be351a1e3c81319fd0e4e1d882af06a223421a6d0eb23c214d48f843398f1a4f8a194c5cd01564db2192c4f709e2341a191c7bd0b5103b615c80ab018211d407688f1109a169430d431790222e2216fd423250e1f4a164c35100ee0b22016c02d2add0b4e06093af109a02acb10427584ea29d2164c589106657aa14fc6790efa2d3213ec81b04f90a562a99342851f1ec40988367067909f64068d3884eb2aa440a8aae84e7205459b4269966a204459b426582460ed41f5425fa76a12a202dc05b24f508f69c3954909bd080652182b5154907fe2739020837f17540b4854e834304ec1a6834b196d04d627c807305a63eaa097d1d920aa038c7d340b590ee356a04ec34d179d022e5388d0b09da3452040c081208a03747fa408181aa038c852406594562264517406384be4a6202bc0570102018c02f806506fa022c76588430cea027416782d50eba1bcc05a409d8102019404580631d9619d402b9575025e1d7404e412f8102018c0458ecb0cea55d4097809d833a033caef809d099104be040806300ca022c033816f00ae0b4437e939500be210c09a8ecb28720df428d851f08c21ed41ae812e826b04d409894a1010904be7808e4b040a3b6a045c12f034236240408063025e55b40d0808b06fa0c5c84b41a1825e015c0328a0b025e0b54032412f8116018c02b80652a0202041be812f03421d443ae82cd1ab6168c309861d0cea1c1c9d88e6f07e6100c51d8c1f09ca30420d0c12f01160204031837d2ada14f40b7412f8116018c02b80652a0202041be812f0eba0b34378956d0b4606fc38c8e6f088206841f987190806530c51d87c3183613c460541a186ca4bec9ba840317fa152c2788a2a825f022c031806501020df40978575272904be040806306fa3a7a045c08100c6019402b8bef1ab619d430e865104c22514007951100be022c38087070eba4ec4066408b84c229141ae8d5b0ce619444a28b47008a003c94c837d00be0804168875d0de22b8c066846b24fa04d40d094f30b4216f492f40658102018c02f80572a22022cab6959f00ca07fc0978a310ed2098c11e85b726ea142c046412f80ae0204031808b00ca07fc09786f31b56098a097c08100c6015c04580651ab6188439f805f2b3e4f4478a8a4d025d07fe6ad86730c26017cacf8e5b0f9e362437993d080cb356c309956d2a22017c78a94cb03fe01941f783630646098c72c808d2a1a4a0c19c839326a2311c2df87e9283e4b020ffc6130082396c46b94f92bc6056c164807f2741022e040806303fe017cacf956d0116362484b8361125d07fe04080631ab6188402f959f0116015c132826303fe522437989d884cb12ec0458057125e2764379850081170204031956d06ba0fd4040806304ca544402f959f0ed255b413487250652237c0ae892f04c6141c2858bcb1476303c45392b709fe4dd4ade808a84d30994031808100ae1bcc6d5956d04c62b8c26383c684cb0994040806300be55b4acf816f03560d9449742658102018ca88805f00ae356cab6959f0ce60994139939518d62d4c49782a706c609a47d2427386ca1f4c1e387d90ffa1ffc94280c884d301c4229423f887e09a211ed4890de636220c4c5470a5d0246318827281173f3c7d28f971fa63eec7e5863504e90196999826280c7020402b806300b201940458ecb1086567c33a809105aa1d7405acd8926ea023416f80848123018c040808b00ae50e4032805900ce05bc16680b500b2567caba8090811701940458d89011602040318ecb0ce619d433880592b3e210c03293750f9e02342cd826317461f6484b82e52af215c4197408b8102) (q (ReplayFast.packedGroup 6 0x27340f041379a7e113200cc1a9003104aeaf3962e803304ac0ce83630c7a006409b8ba7144606945ad8abf0a8a059c16692fb04da2e2416f8b43011a286c55b874a82cf006409b819d0a962e7209bc0190c7a04ac0ce8363026e0b340b38b9b143e4bec0d28b7d157a01cc5aa826d170a15145c982df16820234200874a82cf04ac09b8019033a015c29487f525f609b45c18b8b0a3615145cc4137803206745cf8533003318f4095823107aa015c0b380190e4a0b343a481a5026e4bec13681ab0d7a20820d5c19d166e161431885850ef62a0454580d109d21734a1041379b2a2aac6528b3509ce020c2c294171add00660b3801909662a8464d8d91017e0694594813719f205a41de8497031a21bc6a6885109f606ac6b2807109e65152259c01902ce12cc2c2813701a6311431844b382ce069459b416786c604ac02b819d0fea00640b384dd024614f416692fb2a321d241d584b310d609b42a2868d0a9f360c6b388d31a9d09b6166874925f6179c37a823904da17e42ab453d89ba048c0b38019033a034c45b80bf026e54bc259886f10a214f40d58c1900e203be0778a9f1b2514f60ce8019026e059c26e80d3024654bc259886f10a233ec0b488b7017e13ec6c9818d1a9d13ee2f38363025622dc0ce85a701a6166c3938c39035630643c6807101de134c93a964107e2126226ec54f02cf006402b87f906c604ac0b384fb059a4beca8c87490756137462286051cfe034448a85450a7a4ea2302cc7919d202fcae844dd94ae2a0c532893d09d21374546934b152d13ee0b38123102600640698545026e181465186dd077a13ea302c167188a034a0b3c01900ae1fe4095819d02ce0b3497d8749034a285c30294491621006631e8d9702560694317863d07aa52cc2c293ef261e139c0418018889b11346a584ed1ac504de0958363078659040958133033a0d8c1e181732a324b44a32930b0b4e04dcb148eee8c7b06743dc863d0e7e04ac3dc81a50c7a18bc14c8aa1165233e464d80bf13a2307231ec19d101e2e7c407812b0f7218bc9f79485261e069405f8b2b13a2229a318cd731952505c6824605a98e2b02095c1a9025517ae54885248aab496461d412b833a04ac668812b0aaa33222efc7f500ad173e0848107001515560958b6714b631b405f81a515ee236c091836307aa54641d58083031621a4661412b833a04aa078c07101e2589a095c7b30aaa04ac2a28b9f154632746c185250afe21b44319627183d1556095854f834a2caa095c19d0aaa153c09587b304620f54511854b00ae0ea446588310b9e2e2462a8b428b9f15145cb85cb059a1c94511813b06c608c424186f50c0a272c3188b428aab06742a7812b034a2afa2a7c19d0f6604ac51281a51582173c29982cd0a9e50642f58b8b22822e0a2a7cac1144a2464431963b168914ce0ce85328a7b134c27884f70a9e350a27dc813078e361c6b68169267504ae0c087b3025613ec2c285550a7a0f4c97888228aab13ec09581810f6614f41e992f110261f3c0d5453d89f604ac213853d0cc22f2a29ec5850bbe206227dc7b3030206942a2853d09f6109c3e4453d83021ecc29e83d325e2059a29ec12b0f66151421381a515d22c5c7c68b2282cf069431e412b955e1ecc0c0878b02560f4c97880d28257151454d896912da04ac1b1823107aa0dcc2138a8d00ae034c3fb87f507420b3428d88c91506211429e855509a62a5c6f98f0f1c7e059c64a4823988a22dc1ff8d729033303c1ff8bca89f713ec0b48afe8c63049c1a5863100e20234a3c8b7b1f8a1bd45bf47cf8b0a589c2ef885f28a231d227dcabf142a2b9c1df812b16421f24a038df3163213ec9a58b2e8ef7288c3bd8e7f14c51f265908b15157e28547c68ae68f671ecc6cb87b3034a4fbc59a85850f9107760ee94ec8f6706740d287b327de2cac664881910da1f3c5cf4819824e218c79588a68f9f149498747c9833a0f542638529010635c41ff8c568f670a6429444b39cfe12cc0c541dd8dea07723d6c5ef11ea39fa3c7c7ad0fa91e2e52d8a25077e295a3c2d27f18751dee53183bd14a91d2e1538fa88c5f18bc3a4c36318651d063ce8f7b0fa61ebc99847278f5e166cb1944b398e6297c05f8b6a86c706741b14365854e4e521b1c365096617a4a4686f310061f9c166836305fe391a1b2c36b06c918ce5b38ac10c662d12339c6e7249a4ca497743699d1e2e7a1b2c1a906ca2e7c747836583524e541b4874106ca365c1b4874106c61cd41b281690e4e1a0a1b2c67306864e543a48b3506ca35c23a4c81916ae0d946b6474183522d4a339c4b30dfa0fcc3394735889e33ea259c19d06d612cc0d488a689670dac1a184b3034a06a439a8ba715562ccc6ca8123188a18c46b74735835212cc39a873f8a522e7239ac1a90532366235ec95911860ea2259c3630d7a06940d493ef0e6a2ea40d493ef1b2e06941ea808306ba12ca39ac80f16562e7c0b4872786ba554437244b3896652ca372c1231e5649640c346bd86c60d0c1b481a90d7a1b9438947218efe2d32389cafd05322ad2372c80f16da29840918c450c62339236ec3c719e91b6603a82e68dab1fdc7f746bda90a33da34bd18323b60a34856436387de1a5c1b187e902e64b2234bd32706c51a1617e92a68d072d5c595467390060bfc13643638352) (ReplayFast.packedGroup 6 0xda442d900e86230064aad85a310460c4409f90dd21c20dd41b490e310b7083c70843118032556c8cd919923220dd41b48735233a1d7421f80c908d6020452e40078032168c1ea885b04823e547b38f931f320c441ba800690b73d0479e8f431e723d1c1bc8311000f001c1d2482390461dde3bb824d046a3cf2411c85b049a0904411485ba04e08d481e813f200520d65068ac700ea2be2419d55b16c1208e8bf813f21b51dde79f82411f211c0e00c88030ca21ddc4a24431a4021efc916434d90460d34126824f210a423429a901086cb37dc1b29361086208dc86f853523410d361a682591e910da63ad94050e6a563c931870286cb0d941b48f48905b0dd481d4827a5964aaa411d3610862094487992210a6a48d20e3ce31038d2086a598b2a84db1b043164015802a09b227ac01509e919ce00a8672847b005411e41e9802a07a22b4c0150ad1137e00a84de903300549a74179802a05e2081c0150205204e00a9384901f00545fc47cf802a47a23e4c0151bd91ece00a8c148f4300546e7477b802a4ca23a9c01527951d3e00a937e8e9700546244749802a1e823a1c0151ab91cfe00a933e8e5b0054a784727802a255238ac01527011bd600a93988de700549d146e5802a4c3236ec0151fd51b3600a89508d7b00549354471802a11c2337c01524e5198600a924c8c5b00543164027802a009a31ec2592256440c0fb8f8083d7095431e8fc503d63e3a31ec20303da4582318d1212cf518be31782551e9a080c836462f9e7640540fb901a8c5707e480a4629840a07bc81846258c4a08148674625a1f607e489144c7898e33220f3c6130c2a08b400b81e68c4300645a485a28c33095412c901a804300542f380208c0b10e4350450781ca38921e3ccfb078e3412260cc411a1d1266a9a8b2887fb4454129904a87f7332c36786cd19810fe6a25866e87d34624823824d23490bbe71a85a285af1d741354295837606dc24c889c828b1fa4afd40eb824658bc095886d07d24e0a043c015037630da012c7e9133d008e1299110803b00544018b0b0bb6165caed401585ae007401180151401008e01189bf002b55ec00a401d8fe200744df802391d6005200ec2d71409005616b8025003a005440a92d2802b0074012801505ae259c500401d804600740754025a6f2008e16b8015004600944df8a00804b0b5c4078a048047005416b89bf13dd005604380eb002a00762868144802b005416b8a66802b1cb40438015004a008c00e80191ca2067407583fd07f60bba043c08713f6188431586290c3218946f280eb07f606a414a927b033e3f0214ac2d713ba206c4dc408785ae03ac31286290c56188430c82951bca176cadb869d034e0fe40d4808687f30b5c40d8a04810f005400e808705ae0fe44e089bb136e25bc4af867d08023a8214ad44101d627b44f385db2b6e273c20086190c420b5c34e89f50afa0fe400a801d034e2594043897309da01cc7f187bb0f86574c482890711ce20b414a887e85af0b5c4f984c10b4e03aa16bc2d70a0e1fc472145079412130431785f70c0a0b5c28383f9002a0094011801d29ea27a44ea89e11cf204142f48a688c5f03ac1fc94451411181607583f925e9169e2ee95dc89834f840cf85a6867f10ec7ed42ef93ee3f04268874f0eae08e216bc2d705de00641fc801507fa189430c89450c0a1c1c38085e70eba12a216bc0190c4a008c16b822b04710b5e17780190c4a008c30c801d0e0e209c16b42ef804a006439686291d220dac3cc833f05de130219fc019002a186419f83f1128a18ba1f3c3e700ad18be3968023084a168a302c625004608ac1354557a3f2449411d91988a0f167c07583f9002a0ff41fd8023003a0db408b819b0b4e03244fb930109a21d4ca85808911610b5e0758db70a0e0b5a29eccd919a6100466a453398f22dc41db8cde875f0ec41d78b5c89f71e6c890830c89eb06ec5d844e78e521cbc92044dd8e6e1d0c924444d889a3fc412c9094889b09541298ffe86d308d4801853520850d96126824121b614d48c24363a02e40f410290468667477c874853523d90b36120918281df1854117401981de0064af7819d01de00641b185e90f324d6c166844d07e20cfa166c363003203bc3cc939104620f543f881a900ae0ea446288b9252a3a4437c85452b924a4497281a50f720fd4166830f26ee53542cd8a5105b20bdc1998137011a3edc8ae871506b2070489342cd80320d8c1fa80ef0bd24d6c1e94137826e13d453e8a871539062e3d789ea81df06a400c818b033a2d4c00c957b059a03bc1b481a50d0624440918c6b017e125cb17886d10c64e5403883650286041431343658dfa0d9224bcc6b06d23a541de844e86cb02fc24b962e859b0d9400c818b9c0e17a416686f3178a062a1b2c1a906ca06741b4444d889a200a1b2c1a901de0a640d2868316a654bc26e9394831703bc00c9521100d03be00c967701de006495c96670fd20d8c438819d02e60d940d281a907ea1a0c5a98c6b06d20eac5b180bf0316125e0688915092d03be00c96770032599c273819d03522d4c6358369053203ba273c1a503521a0a26ec6e502d233ea259c63b14ed125e6cb94191ae10d9612e83f1072903be05f812306ca4e540388f2b10ca2144077444d84c206aa136d381294906ae99c94d282cf))) (q (ReplayFast.packedGroup 6 0xf441c1833d0686426c333881117563564a1b925c843f14342ee86010b4e0f5428681a70be211dc04d85dd114a04942fc8185188e0dc40cf8321294256642e1889f0b8a230c2ca858d0962107c56282db27f21e2c32c95f0824b17c428684770136177445288c30b4e069c0cf81252d1254cc478897d02e60e24a8d95df0b9205fcacc94a125fa56dc300838d083e1de4119821f06022b141d982da91e317c428684770136177445281bb0d8254cc0b9872d0dde23c2092c50d024923c60e689b4914b046437e856311e111de1eb850d099616c430085990b1a165428684cb0b624f042e2927b08ee0f546cd865904d11de66538811195119660bf81050cb20cb4333881118563564ad18d8c8ccf355cb478d8a8cb30d54307c351185111de28693ab044a157438b877911fa25f208ecf651ea214d47af4113823a044c013437185c60dc220cc4770dda1cb21ebc55d0a1a37221a0c3db239d0b6e8338fbd24123fcc903426da10e093c82c4225899e13342ae8996843f14340dd822526a2311c39686ef0cb226d43aa93be80134abc45282db05ba0024307821e84bf3ca479385c88467157c1a042018cce09b209ac2e306be0c1202dc2b90bb210e409d84770a0a04d412f805500b502de0398123040210646bd84f9087217c409d84770a0a02dc77d81350ab215741eb8ddd24f625445b993f3008208ca20cc1ff109a0344479841892cf5664067847f283e0f5a1c8c43b006e18d41c84925891224921c8c489072107f60fe8fac92cb24d4299495f96be257c103911692c3128c95a495f841a2d7a277c4ef14da13cc6c944ef89e213bc537495ba57a193c38349598af23a348d849558fd20a724a8c6c1045920ce3288700850747648a88283230d040631d81008f3719443cb93ac8e4f472c8398237233d116631a843f08b1168e0b9872c8b2344843cd830684474c2c11187268adb518408b937306da15b22bac5910f3a15d21bac3750b4508c61188832804b08c401241e78462079a4a6c23118b9252e11894988c6308c431844f589ea168a4a2d64f0b4507760ee85a28aeb08c42ba40198032168a06fc23101bd04d6118813488a308c4228408f8462023a1c0c231070124fe1188d68856f08c415b4061846201820bac23102e911ee118847a927b08c498b4933846252f2497c231280505e60bc85a28207040c2d1492da3e6168a407c80f0b451f3e3e785a2924f08c49eb491fab92168a0a5c2310295243e11891aa921b457c2d14907a936168a47ec2311db923d61188e9a91e308c478c48eb84622c7a1dcc231077123a61188d44856708c415948e78462556a3a9c7530b452386118948883cb08c40f248df84625a2a46dc2311cb503fe11880fe91a330d42d148cb8462492a464c231133d230e9a585a2917708c477b41198462046245cc231278522c667785a2913f27942d1489d84624a2a447c231111d2236118957690ff08c472f487b846238b243bd4c10b4521d611894b090d308c4a89479f84622b6a0e7c231039d1a9611886a48d9b08c436646618cc2168a374c6e90b451b9e37385a284c309842d1425b84b6168a12ec25d0b45089611285a28f2f08c44a242cf84620b3a168c23105a1089e11882268dc71b8c2d1470584621c12383c2310e0d08b6118822c845708c411546fb8df6168a37cc6f90b451bbe37785a28e0308c438046fd846223f2111c2230b4519ce71985a28bc31bf42d143758fca1ff41ba4415a5fa175c2c6932d0f2e53d42f0879f2622200c02387e7094250ac3398414802b00542d1479fa7d21e7c744447388e6170c9b8485b8f2e53d49f48db2906b06a46c9482d87864c2a381c0191d223a7c1b586f3163e4c52344c2f905ee0d92341c173264e572c17d901889772c2c3cc8715064d109600c82d086eb1be433942bd857a4c9a1b4d6230b4508a63bd87d68223067c1d6409f800e00642d18b490452027c0d48a3b272a02ac3788c0e813f00642d1821704a6001c1268e45169251fc35d8eb12c5a08ac1c0801f013e02841b485e902210da61f7962c845300642d1800728fe2d2435d822907022582114c00704520dd4344891302b200642d1800706d10dd600380190b4635a4a3f4369a956375c21242299d7a00642d1821704a6001c12690f728fe2d2435d83691bae08a21b4c0190b46085c129824d000e51fc5a486bb222e08ac0fb8017001e34247b9431185c60c1a10bc1a900ad0296336895a800f00643818655128a003c72d879905f20c0c25d92990fe2168c0ce86272b9606940d4955b00ae0c44052836f07e2001c10b82410d060da21b7c36f209e08d481d436f849a09048be40a580321c0c3cc8303033a19544a295cb034a06a418887131cb6015c00786272ab600a417c84bb2532168c0da837906ea0da43bb836f12e22b3c509806b056245fc86d9039005a03d405292ea86df1c0c3cc81a5062206741b743698fe20fc4003836920811c4e3898afa8d070dbc74a4369a35a1a0c378875d0eb611ac7f991ae842f00642d186830eba1d6c23588350512085c41690408623006438186551cb60c0c0d48057128a003c31395cb2ab60674014800d0f320be425d92990fe2168c1ea882307e2001c188824106d204fc833906920c60ddc1fb80f5074a230404b80c91ff10da600c85a30482401c804900d06f2) (q (ReplayFast.packedGroup 6 0xd6a04bc3370062098c00c8303042e0bfc0d28651012e285c0558b16812f00641e08262807700640d4803b046a015a01dc3770062098c19b82f9209e00640188263066e0c0c1bb900520a606a40ce81a50ca203d417f88dd07d2037c1e9879d282222841fb803b11b61ddc813802d15ae215c0fb809713aa356c7fb43e98062001c13143d384c60bfc1bc83030ca223f4a3a87130783236c4114377803206a41208056866f006401882630e320cda1b1c3e9048208dc8e8435986e60f4a19bc03104c60064a6b94111bee0d940d4800700ae1fd46c6408192de094c84740678cd209044e5403180320f540d481a5033a0fcc1f8805700ce020406f87050e4a1d443ad80310f3e272c1fe8023113e273432e833706ee1abc14583c1119a03ca19bc363202e18dc1ac40318eba1d6c3a887250ca250e49b587190f2e11acad7800d29420a740f18337006240b219bc3eb21063d1c81a82870511020603381a900ae0fc41f983370dbe02021f5c37707d62c047a79013027e25ea1f5c3771ba90cde1f8895500ce06a402b83f3033a006400389cb1d2a0cdc1bb83eb0ea237541fe43ebaab22c2c2274337803207941b18e1081030064382800713961a0c475888d0c2a1c0c34f8735272a0ddc1b140678352015c00c824104a60fc41f9819d034a0cdc21a80810bd220143f381e50fa6001c88584970ea2019a040c337086a0fcc0d48057003209041f8819d034a1c143a8875b0eba25741f5806728721e5ca5093ef261e02047b143eb8482094c328864f07d510d60d4805700320904002825307e20fcc0b98955053a528c6a887050b7256bc0f287510eba256c38c83eb8f7a44341fe80231cde00dc492433787e20064326833702e625546a88706866f00641f8864d11be06a402b824107e606740d282d10eb61d740339439000e4dac38c879705f2037c383846b001a003ca5086b903c610d419b86d3086e23fc3c583eb01023e6a033c01905a2090412983f107e62604885802312a238444da8625011a259c0338899018a423a369c99f21c246647cc91930da6215c01649b7914208dc12691a0859b26dc16646898d12098a4eac9d52059276e4508235208522fe82388bf20f127568178235206500c68238f3d2086020401849cf8e4e26dc82a49cd861e0c540f09015206608ec81649cb8cd2410411d901e93430a8472b49059bd6091c6ef47758eea241412987bd93421ef43e191449203240400c49c19382521c129824d222d27068289065048e406a4dfd1cf04a6446a4ddc79700310ff61fe8241047640a24dccc1d073a2f724dbc24d046a41020c1c20f030526d64da8205047626024dac9b504821e7c1078f3a936b26041078f7093572eac1ce8b708f3f1e7c83249a5a27e420412992168c330fb46488a22880718648448205041e3cec20182591f01267e8b18241229118ae7178d93180e13cc5194629800e24e2312c6250c52094c120898103f243d2314c79f0c5218aa4cdcee903f239da4cbd20103f245aa4c6d22d1fa2083c9004987a10e09048d9496da9f20104135427984f225ba38cc651008a1e5a30cc619293d008e38c8023048225b24c0d107207a094c8cb497ba406090483749739e0a380c1298e5292e352545c880c316b925be7fa8ff104763fea44fc019113e1f0c38c489f8032254444f496d847640924a8c01904a60904724490d82320e243a74905920a422c3de906a920b1eec9ea490193061eeca6c454982d2152247ec94b2a490b5e16b826291e341f4814824720bd23be35d86510e0d237681e9051046a419245fc23520b5186630c906d04a644aa44fc7c3204a08ec823479fa07a08ec80d4775ac6a47fc3dd92048e9f04644648baf044d1b560f583ba8047008c823444d8d7617e212bc44d04ad18f62cf940c8c5f4c9cae582fb25c107ae31781eb0c79199e2f48025804a201a311d0a11eaa423a289c61d0c46144a32fc3e500ad18c6a1d81da845313fc114450785fa18c222cc7390a0d00c6018845888f711ec00c4659807a5782100c1bb04010e061c080188bf308ac00c44bb837a1dd4316435f8f32200c74184ff0975040e1af81028a93136c2a4406180c200620bac09b02e9124e48289db120a23bc48088f30802174424980d5278915de5c6962e8abf0fb42a045138e9e1c5440344c58bba18042ac83710be21fa40b993271bba1204b0640c596b22a4c51080c514a506862d98f6a813b027456281a1179d12c60f78f88894b3f647c582911fd106860d08b0688ef2aec2708ab886b322fc1ac43ed971e327a1d9d26d15ca2aca1b8d3350b2a16342898371118624349d681dd08f212ac02395a708461d84309872286e34cd42c685950ab206a42ec85130be20b3c5278321126651fa1a0c66d07d90c869b584ab09521e6c2e296288497092c7228e53049e392a125c24b048e095475f424b9e0a092c75642db9cee39f43fd8e6684bf16fc2de825f0cbe3c02134c8dd0fea1b52119cd1909da343a10fc1190f3e10d2097cd0d1a2e348c5398bf3094a15da008d26500223a9a092c4770be2143404d85dd114a049446184c52cda177409285f90be2143423b809b114a515c082821f033e032402e83212b32170c44f88c30b4e02e42ee86010abe4bf40d383d51b1e1de41548233025e426c62084ed068108ce13483d50756) (ReplayFast.packedGroup 6 0x7341e080a3000a1b1c75f807f05fa3ba478283e306063cd42b2856705ee06c419e80190a4e1fb479881570ad6082c0528f2682af07341e080a3000a1b1c75f807f05fa3ba478283e305ee06c42b28567067a006418185590fae1a4c1be8ecb1c4e374c14082091771028e2b2856700fe0bf417b81b1067a0c3c0e683c1060606dc0ab80a31db63bc47748ec90ede0de41d182dd180222ac77688930435055e7628ead1d4a0de40049588814701fc17b85650ace0bf40d8833d07820c0c0228439036e158c2ac81c31e0a0ff410a85650ace0cf42e085bd0a5a30043368d5b014608f40ab41c38aca0c3c00c8045036e149c2ac83e303863b6476a84350fae3b4c105856a886b08542b28567067a17042de852d180219b476b8d5b0d5e028c11e843483870f8c1bc800925cd06c60e181b10009070e0e683c1003201fc17b82fd0d8e3c1475f8ee91daa0f8c21b81c31ced10de2b185591d7a210c23643a38ac6156423680591e2906c60db809700fe0bf418182f7078207340d88215118e00642b185650ab23af423684670fae0e8ca629546886b36ec70c82090c8d055e77c8df51b823c2470e8037012a08240ab8eab0c810ff6236811711ad06c600c85650ab206c43eb81f5066f045c04e41f58aca15643eb85bf0b8208541cb85271db63aa47788ee51d92398c1bc81f517b62f843bf8bde83630854463801918020fec23183371be23aa47708ef11d92398c776809507ee18fc3b786af0362225c0ab433787fa0cdc21a84371bc50cde2df85c1042a0e5c7528e5d06f20cda21bc5bf0b8208541cb83e3086a39847368e7106f2122466a443587c609bc0f88bb887fb3ab476d8df51cce3c2477e81f108b10fee21a83fb1d5a37d47338dc107fa3c2221acdf11d52398c6de8eed07fb02540f9885c87f700641fe83fb1bdd0ff62df85c1042a0e5c1bc83fd07c6397419b43fd97b232ac72e8313041236ba1fdcea51b76398476b80e107c6130a19bcbcd19560d4408b8aea839b0f040e6801900fe0bdc18182fd012e10e40db85c10b7e15942b385af04b60984002839710120fec19b833d018a3c147748ed51c0639dc1bc8313195a2f341ec81f708c6374a19bc66d09fa29ea062c3371df203146fa43378aca159c19e83fd086a1fec22783371bde10dc6f1444f9da239b421bc379062632ba21acf21066e38221fecdf1066e3b821fdc5630ab2119c2b2807f05fa0c0c3eb85bf0b5e0f0413088090032531416a43eb8aca159c19e85590fae3c847708ed11cda3c743fd83e986261efc66643d38aca15643eb8ef91e1a3b6c7808df51cce123c3df81f918150f0603f82f706060bf42b185590782073c23694390782156403f82fd06060bdc0e785650fae025c1e983e904b2091477c8f0d1db63c04002848f0f7e4aa460581f91ccd0fa603f82fd06060bdc1e081cf1e0a0fa41ad92a90009073e32581ce87d301fc17e8ee905ee3b5473b83130aca159c19e83030ab21f5c36b8f2713362f4a1e9c07f060616fc2d7880907820bdc17e80970aca159c7048df51bde37c46fd8e0306b61fec00292a9067a378c18983fb19824e942438ccd1bfa1efc3af8dfe878301fc38c837786ee37d4701824f1bd50dde1bb870d1d590dde12682591d7d0d6e12182411c050cde01b848f08a6317a161c2bf17e507960f282bb057e34820f2cbeb0582304a0d5c0df091e04e679087fb1df1037e6fa87fb1c11031604a84b2812f17042d7817f0b7a16bc2578719012d027e002809f1bea08d46f5409f848208dc7564097812e143c28881b70b8216f429585650b5e156400c84af0bc2203ca7682fd0606027c050c7d70549027e34982a4812f16f42d784a880cf223c131403b80ce442c12989ca8063006444782d104c500b600c802d007600c43828dd1013d00c601d83f100760064016888f012e06740d4814b001e05cc08c80310eba1aec0f29501034a52ac02b80a1035657f4235862f002e007c09c87510eba13340f280df12961c1c21b864d16160c343ba85a10f6e05f406294ad0ab6172470582531bb506ae016801928ea223a050c097003200b4447814b002e151c06f81e325ad025e1f9803b805a06ec00c80970bd200ec2268017001e1af4181809fa64e223a01dc02d00321aec04b83370bd200ecaac864d07ea4c9c1c081aa80fb241407e403b812e0cdc1af802d066e025c22680a1013606a400c80570dd61aec75c803b02f627040d285e90fe206ec1ea835b06e64bfc3f48ddd0e7e1f6c94783a5118a20e416194d90f8652ac04f8da718fe060c6ed8ddf1bf600bca96843f00f90b0e1ad8373066e025c0d4801900ae0f543f885e9005a0fd422680a11d72377435d803b02f60e9446288830dd606ec39f8383138224f4336809f1bc623c46f582c31bdd0cde19b80970bd20d6c18092fe86b700b44478018812f0d6c00c8031005a1aec383864d130619140ce81a9034a177c04b435b889a00b219bc01900623ae401686bb035200ec38386450c9a24044c180570fea0dac6d04097813652ac2288913147230345e48b430156268201dd5af0bd2572c0bf85c111d100c601686bb003219440038706805b00c4131833705fe00c4131833700320c0c17c821706de00ec04b9003207206a40ce81a50ca20f5446e88db0eee208c0168209159e2ac44178299117a))))) (q (q (q (ReplayFast.packedGroup 6 0x1242031c5db2b5a53ca01cc6c10ec5009e01685170ecd002643892dd0059001600485c10b7e16bc1f8817f277216bc00485c102fe006438c887b02ba0012004c52700124ac401c802700c60b5429385bd0b5e12bc6b080790aca15643af87d90b7e149c2d788071a4a36344088d8a80f30f646fd8e03090e37f2031c5c10b5e098438c817e804f16bc01385c102fd009e013871904c1009e04b80271daa16bc2e08f0500c600140bf92a91cee028c01c8ee90626096c0da852700124ac478f83f7060603e431f876f00f20dcc96688ad1156221449180a10d521a9471340a38a5619943318f311e4e192c10040a19cee014400485650ab2076c0ec829313363cc42838af11e4d01e63b7831310ea22ec7988e270cca0a4c02886310d523082031cf051daa00e4774852700124ac478f85bd0b5e12bc2e085bf042a05741bc839700320f9429e40278b7a16bc2938009256212bc2e085bf004e4aa4002839702ba01fc181880900c6025403c86ad1df23b4409c8cea80f30c0c00c92a9000a00e401b848f01463b6c07b87f31e19018e2938009256201e2013c0a100fe16f42d7852700124ac425785c10b7e009c12d8005072e0c0c404806300f337ec6fa8def01be0de454c40638b7e170412d8397000a15942b38039067a16f42d7852700124ac4257880900c601e477c844f1dc101e62b28567067a00dc24780a312923302031c5bf0b82096c1cb852700124ac401c80050b5e2024062809503560b6c0ab802b0272028c031827f1db5018e01585af0b82096c0028009087e10f4051825f1dfa3c243af8a7e804f028403f85650ace00e419e85bd0b5e149c00492b1095e17042df802700c601e418183131012029412c8ef91b82123c65d8cc1087e073c12f40a58a4e00249588dfb01be33042008cbc814301fc2b2856700720cf42de85af0a4e002495884af0b7e15641818809014221fc03c850707a603e412c87fb0149028601c80a10606149c00492b10b8216fc00c825b000a0e5c0628405080204040518def01be0de467341018aca159c19e80091db63b34733831317a232cc1a8811715dd028e04a929d107a211c957883129a204041bc87fb1db102861818069020a15942b3833d0a4e00249588dfb1df23b447908e6d1dc209641f587fb0626006433c80f7197a122c48140799be2096476d40639d9a09646f740279cce09646f14009814600243f880790092149ca0881b70aca159c2ac936b003206640508063000a070c22e81b106060bdc3eb802703ea0cf40a9809c804f17042968059004e58940a99540838701e40508063000a149ca0881b726d614ac40784a1033217042b1855908de300433694ed0aca159c17b833d07f5028603c936b003200243f88527282216f42b285af0ab2180c25689450a1e06c418180a0836301e429394110b8253b20ccc07926d6006429394110b7a16bc4a282d482bb0d6c78282451be903e670482591e690026293807928221704004830329d9002600480a380f2149ca0885c105fa53b2004c009012f17042d795828013149c03c9411012e028c9d685bf0ce600640048ca1146a0b0c53940a38a4e01e4a0885bf012e19cc00c85bd0aca16bc2ac8603095a25143eb850f0549025e9b58078801301e404b936b0a4e50442e085bf003219cc0518ea91d5a3a9475f86c70011028e29394110b7e19cc2e085650ab22edc12d8f051daa180c00283970fae1b5c1bc8d00812f149c03c94110b7e16f42b285af0ab21b2440480971db63aa407c8019014503e612c8df0812f01e49b58096814b38246f78dff07d2378a04bc6c9012e00642df85af101201e405286031d8a15942ac87d71d761efc69a40a5803216fc2d788090a4e01e4a0885bd0aca15640514097803216fc2d786c9101201e429394110b7a15942ac80970147096c3018945125a028204bc3e51d5901e621c809700fe0bf418183c10032073405280a301f201e4759966b01ee123c6f54009800a0e5c1bc8cdd17c20e9c1a28009118103de68b8c0d06a2045c58a40798872025c03f82fd06060f040e680a5014603e436485c10b5e03dc03c820b041207c412f82db0cda3b2c0abc1991bb101e607b80a501460f0400c807f0606025c03c81ab17cd01e607b8439012e01fc17e83030782073405280a301f20f8c1ee8ef91dea18ec0d580df081201e4882809305823bf470e815d0a16302207bc439012e01fc17e83030782073405280a301f2006421c815707c63be46fa848f01ed055e3648d1717e6082c10481571bf63c746e3846307b1055e243848f1bfa37fc2318da681f3006476d8ea91dc23bc43fd8df1091e345c07bcc0d057601e2052c1cd078201fc17b830305fa10e40db85bf0a5614842d787f110121984363865b000a06cc0528edb1d523b847788da51d9237c41fb863f0ede0de404a8037074e231446088a9253e251c49092af00120b8420587810d661ac410c80f701f214c43d4890904e209bc45940a58b7e01fc17b83c1060616bc40481b70a56198417e80a50aca159c19e801902ae1a4c19b4157803215942ac87d7066d02962df807f07820c0c2d78809036e14ac33085630ab219b41fe40a3839a0f0400c807f05ee0c0c17e85270aca159c0d8833d014600143638f051e6a3afc77483e3014a4e942b5820b04123c9cad08dd2814b) (q (ReplayFast.packedGroup 6 0x1924032820303da48048b5866d1d7a567c2308331001a0a5422595a680cb430c25a870b1e0a3c1c19d916b00ca077a1a2c6370cba1cc4103844112550cee0288293110d0c069438295a5fa015a144c1f3041a0a168b5837d2459086604682191fa109be47783711271091e12394b4829f008c0a7406787ea0dac03381a902dd019e016802106e20fd417e836b07aa06744c1805727de0f043fa80831b310086326830304c63ae403e86bb043e1c1c010806708f609bc181821f04c61aec32685e70e0d019e181806684df0e2418083f480430c0c13186bb0c9a087c38385e711720dc403e8eb9052a308447086fd119600846c4877b0d1e05541b8864d060220642b093db0359091e1378247049a408a10fc30304c63ae43ff81e180fa023a0aec35f0f32126a09cc75705a903fe07f835a823b0e0c9508c2081ff272407f81a904d604e46f08057023a05f43a74139939209ac08c8de1014a0fcc0d4817d00ae0c1c1c685c9023b25cc12a82591bbd03fe1f9830c814b16d42e081730e9d01863e98061014a0d12030c0610d2a1d7c9b182390f2e0114184838301fd029605286950eaa08e44e486c1121d029603083f10ecd018627f869b0d1e1a5419d834507ea4d5c3aa875f03c20f6443f879726d601142ba80b7095603fc2388061047a014e401805304d2303451c84ed180501861ec936b095601140308139050a02940fb815c814b45d412c903480c30f649b58045001e06a4401805702e60e540ce8061043e1e2c14486191b1a029408e428984d21fd43fb8289185a435a1ecc157061a0f644a186d487b306746f3433b8d2a1ec41ec826b26ae1b6c19d959f05c6005c11343d98f2e011418482e301fd0d161a2835b859e27221a2c6950f2e4dac0228575059e03fc1a68803048a4caa09cd06723f2096490540ff8c961e5c00683d301fe4d5cacf80b7059e1e5c007822702720d6c9b584ab07c6165c1f886db2992067447f878b09e2169431940ff87a60c2432583d9267a0d1407f83e907e21b6a1f4cb7307a50f6632583d887c730e41f143d98b360f641f1c78f12990f662cd933687a721ec11c40fd81fa0f4a152c95f05490f4ea6f83d31f0a3dd21e9c20713250f3695f8b08878314a45cf43a3a59e32e201cc03904710d9e9fa8baa826b176c09a43638d761c021adc6cb130e09641219044868b185c30f86a0867f17b4ae184750b550cf63d9802c865b11e4059415582aa542a192c325065a3f6219bc32506920cb691c843f24790c961928fd7088248ea192c43d067d092e412824b12650c8e1918979116a09644bb432392fe254a190c24f04b23cfa11ac2351f3d0b9e8e9922d0e6648ca07bc0f7213e090485542dd86c622fa166c727059a273a16dcb3d084e2ff2161ca33084e286215dc2bb00e201dc53e842714390aee50b8b0d010611da07ed4df040a03f2146c2a922fe472414690a8854b3f0c7898f74851f179c2574285a1de3f2490d921724222c4c839427fa382471421f8fa284fb0064a2b817f02da42e2138cd43162e01cc546419585f64aea076c80306ea201205bc36d2cc221fc186405b8d6e1fba011c72527a2008c02d81a71669016e0118d3700b61c949e88023065a02dc0cf8ba8816f008c39293d1155a498c6ab8195016e111c4588d7a80b71c949e8802300b60654556819f175203b46c585d104e2340ca048c2884e3362c0cf8ba902464c9c30785db0efa05cca2d929281db008c39293d123ee065202dcd3700471c943dc827d10364f442ed80230e5e1d143e1867d0f82343cadb92631a3a426c53a8475034e067c5848b790246219ca1a84b88047008c39287b927a209f402d89070bc20bbc93194ed100614fc142405b903629d43dc881b0e4a4f4413887b92136206c0768d250e4a4f440d38b0909e609f42ed812300b656dc687807308020c8c173405b834e2c24b02858b00b601c45fa40ed8e4a1ee49e891f704f9016e68e81230292217c9fd961c80471c943dc93d104fa176c40d80230efa016c84d86cf033e2de453a80ab09e603b468e95b71a1e4eec8fb8d2480b71ee440d872527a2498c68781a7033e2c245bc8a7500b6111c68e4271833e2de2011c7250f724f4440d827d0046498c68781a7033e4e445848b79020a29d44b1827080471ee49e893110fce200caac8b4b0ca21ee49e893110fd2176c47a802284e3016c68e41c38c1a2e044e4403b807619a20d5c1c3035509be4df905884bf26dc4ed41b18e3206c2122c5dd28ad08f6adf8219150601c458842318ade236210dc93114e9073684d81cd032d0866adf943700ee285a107c7a10e0d08061ed805683f31ec40fac5970fb1076e020808d010a14542ca851c83b356bc95d41cf879a05fa0e6c4db09e235da0e1c1c322e607b47ed41c3840e12c20d5c1ab2279047e2cf869b023e119a0d8d36b0bce05fc190875d2a51029603880a4835743f40fd8f7883330dc402b415d9e8e09647ee4157934a055c12c8255203d055e6da912e82731d7c3e9413590e208c2081c00f0f2d0406192878281fb07e41078f6e81f3103469640f79fee3fec11a8ff481bf3c6c3a384dc818b048c2aa962e80fb01f407e824d04a63912052cb0f00ea2b52051c371166102862cf83670f6213ec0989661092a0b8c09a828f0082236c02c8102812f0e646d440798baa) (ReplayFast.packedGroup 6 0x41ea005c19f001600049a492328017000c00591d28007085c000923300223f4427e80032459004600092330022430c83d80e32aae489a001c0112186000491995570022430c02a800322d6198c01582cf20f600bc89b826b006a18dc9cf8fe110fa242c16a87250d0e015c21c80c6805f0104042815b1b92015a015c001246641ec001916b00560b5489b87570eaa0664913922d00ae0a54071899728223f440ac81da802341ec06c8011244d00ae000923303de0b543aa922c8007085c0018011800204e49194003800248ccaba8fd10ce2489c06e8d5b21850006000802b00ca474c001800ba44e039483d40018006489c000802f1e0a3c1c83d800b0056039407191d31fa2096c0e0804100aa02c40c291a72a82022490092170d5e02542ce814d0516087405a889122d6220cab8400ba0f6000c9138001005e1c2c8618093096a03640058fd1009a39cc8d3825b23a61ce414082c710965512005c1b700820042001c0031fa2002c8e995f50057000451d4003842e002c11c800b23a60004017802b20f600dc8b586650066012c8618c9301ae024c440883f0005012e02a80b0806f00bc83d80410016474c000870b1e0a3c1c02c88d729f21afc2ce843908ae48b417392210c6a555448588a30e3a430c043812d1c8100ce015907b0016474c0198881107e00dc86180d70126000a01bc00b005e00ac01992cb1136474c13d920100820004385805518c6485c1ee82c51c360b9a019d1d30cca480400082772aa6485c63190c28057002c8e982b3005e21fca31400b805e002c032825a8017002c8d34003800600ba005c00100ae17fc0158fd1001628ea015c02f042e0b3c83d80950d5e0004015916b0cca0a1c5768b272186224402a8185110602c490b81d5062a4802015c02f00ae069c46b400b842e0b3c83d8f051e0e002c06a916b218602d40a88191019d002e000885d012a41ea001c0ad000600dc24194fb2441000601590c3001600cc10b82cf005e41ec12d91a70002012c9134001839222544228093096a036405680011ce5012e10b82d50ebe015c916851512da099c4cb4033801600bc032803304b6469a019c00b0056430c0328fd120f6072444a884508c9002e8e980511fa2002c900820b03e248b4ad0916a801700bc0288fd1008200ac86191d320f6035c03d82fd05e243cc8fa80f5036a00cc06b896b01264c0c42088590016042c025813b010901ee17f82fd26d60d3472a8a9a80a300ac86191d320f6035c0178209041a07cc900922d22d6192c3368ec305fa01443cb82af001a25041ae8a7480a3485c230802b005e006417881d9282a086a015c0511fa200ac14491d2805700bc0288fd120f60704015837d22d607dc90083f3059e096c8d386af012a0a1c10e8897119e0b54392871080d7243c12d402b80a23f44017907b005648b44c681fb22d64aa416582f1234e485c8fa838f232a06cc357809505fa0a2c5238221133a43cc0358d271121014601780412a82013e0d38056805f44dc028802f009e03347e88055139201ec13540cd840e07b4142404f9392068c7e88051005e09ac0e080cd02ea45ac02786a50d52061490b829103ae2224467821716e64d8c079922c82eb04647828f0702ea17f402b41c18cca197414240cda0f600bc0289137019a48b43af837d21f245ac938920100a2080c89b40cd83463f4489b81c510fa242c31b805104d6026c017805703821c9428683710a2a1a1c066843f1056003491093b32469070600c82d482a3054416a41a384d6014402a802f00f7314c03d81518a1a015a017c0510e1600bc7e8826b00aa026c629959900ae59b4063c1a3011900be028913700d200bc06391d302a2077c1be81c722d648041dd81c1226e014443992cb0407181c36241dfa44e1c2c916873d0c6e26a20e3c1510032031c8e9922700a244dc385837d22d607b40ef91a7038e41ec87c80e3033228a402b81250901077e0f6802f104e21cc0e041c781365a240afc19f00ad0546063806523a5031e14d89c880cb085c1674051a18644dc4e4826b00a201943af807b842e0b52032c9c9226e3c14783922d00ca081410381ef24023f448b582171d96210c16a867500ae0cbc28a815080cb0194910922d226e18dc83d803500f63f4406a804d087e071a03dd22d0cba44dc83d803513923c14783807b1086085c16a80c700ae480428a850d13c605460af808c818f18dc16782d5273e1c94384407ba26e48b431b907b006a1822032d22d00ca01ec7e8845704cd01ee83d80d5226e024c4e483f3059e54e2032d137245a18dc83d8035240208140328fd101aa01340a890f303be01ec21c80c70a7e48d20efd1372402081483d80352cfe20da0a8c205006a04fc41d9446818f48b490082050cba18dc2188c6910fa242c6e540af887214fa032d1370086115ca7c860880a306ec861907b0e16489c06c84b500ca3f44028922d0e7a0e449108043015e48041028011802228ba057c0431e0a3c1c0a88011145e07bc8b58e4108b653e2028c0651fa2430c83d922701b212d401a80932b4245ac0288293018e212441f81df2442122405741df852a53ba032d0c3244e12d483d80d901261c2c1a2922d03be192403284390602066499e916b03da0cea0efd0c320f6489c06c922109563fcc2449265150901969138f051e0e))) (q (ReplayFast.packedGroup 6 0x6c9d34027805206940ce8019000e09ac02b81bb0e8624fc1f881571bce1e2c0f594ab011a5664020897104ad001e00c8007009a0dac04a8027035200a401d806b008a0184181804a808b109401340398fa61f643d786e4804f06a400c80390c961e5c0068095009a0dac1fa800f0bf218740f186c100de1134022887f000e00a402b83c501920c8c45b8a5717961a6c01382b114920204a098ac280df02540378629003200e4325807a80df013400c80390c961e5c007809503d202b42f3832c80730254026806f016a00e43cd800f089902d6314836b00321f4c32a807b8f2e11ec2f380b280df0254026836b003201bc1fa83c310f501be00c8095016a01341b5802d007201bc49f898a80730dac00c80390fa602b432a810280df00b405a8095009a0dac00c936b036e01ec2fb85970fa61f6432a877b0d8201ba03dd3f10c5601ea05ac04d06d6006420988da816301cc16d4095803202540168719035202c4a764095809a001c11c83f1035200a401d838e809b02540d4802902e60134ac28019035200a40638095016a1e5c06681a526d63954488819d000e02da066c019105a114496b40c7834a06a400c936b012a3954488819d0052001c1e180b7914e4fbc98784c7078216a4410404d805205f402681d907de0c2204ac1a9005205cc00382f906060bfc0bf804b28ea53b40d0953b005a025205ac045009a0c2204ac01903520134014800707ea3c941d583c507020252056c5f9047102569f780570472085498783c1098e0a8405f942910de1e4c14b8313209e09648dd408381365a22037c0df1069018e2e487fd124d0166866872f2191013601482f9009a200c97f85e50059013601482e905c60bc4041806f00ae016401d82f905ee0b641b9801907aa05cca3a819d02fe06941d289110bce23144609411128e0134031809520da41c483486390a6a1e1c5cb82991b01025612c8095241a358204ac2590156483454d4063a1da0964804404d80c60132037c01907ea047411c406380320a6c0568af5053235bc4ff89fd15562ccca07832900c601bc09f89172b8e059407d40838052020c01682f105ee0b8c174801907ea04741c28387013e37a44b0849f09ad020e1f8802900d6156c058809480b30be4178802905c60ba402c855b010602d40358173012902d602b87f50fee020c01482e905c60bc417c805900760064907908d248e09048da92a922f60c54263406b8ca21aec03540b182e600a204ac651005a528c0028019072a249c2e1875d26d612a2041c02905d20b8c17882f907e2016600c83f5023a177c6fb403b85f20bc417b80190fa64d5c43f8575016e4dac01d805105ee0bc400c887f26d60b4401d40518fa61d6c030403b80ae00a417182e900320fd408e82390d12208c3bb802d00762c72025c3f103b100ce0e88031005900a60198051005202540258057005a00640d88059033a0f54041854a812b00cc02880290032012c01681b101a5012e028804b005900a601980070051022641989390d6e1ae46f4809f0b9101561ea8acf142e020c558402980a200cc328802d0906006402b805507ea0bc417f82fd13764dac570802911ce097c1b78df706ca1dbc3fa894e80ab014401981a500ae1944016801907de1c6446d8ae111ce208c3bb84990077069450b819d07aa52cc1fc80830bea2cf2019c03304c6006444780508067014400c888f00ae0144016803300320fc41f981a5033a00ec02a802d003226b402b89b9078e1364370875b0ad23a5404680878636155a01dc19d00ae0144016803300320f5401d839d1356020c532403b80a200b401983d50076020c557403b833a0fc402b8051005a00cc00c8b6f012a00ea042c085046a3eba042c243049e3e42031d41901562352028c085034a018c0288087011102b65d38abf06ae2d0a044c19d0536015c00c83d50112025463c89ab14ca2c0405f80830b0a0ca46744095873a32a41de89aa8113532443d8156810f0fc4042c019047221ec4e4408186423eba03dc07b010215c483b408184b209b203dc05723ca093484340638032018c401909d0c4d018e333801880b30f1c02ac39d1b310146028805507e2188202ac01907a60fc4028c19d0032014443d8e95299101460ce80191d2a055a026ccc716520d3c6ca404b8032179447a803280834bdc34d859b191a142c3a586530fa500de993817328e100ce00380318066098c13586f100621fa4015403386d20b3c131402f92de09e4120808080570fc414e40119c260e82005c1a9034e285c0cf85dd06e24d140088a7515062a3451281231b3600ac2d38a9b00162a5a015c0110a8a366a008c5dd268a069c50b819f06e2004440188710efa29d410d8a83151a28945328e7f02d221ac34688d31536216c5568c3d0c4d00460d38a17033e0dc436f86eb14ea2a3451289690246004428695bb0b4e1f2454d8aad262217441aa877d2526041403187488023067c51281230bba4d145418371151a2a5cabd8a9b001710041648a3a80071aac13d8a368003000c000800b00ad000600080031552085c011400180ae000c0d48a7502be000490b8a25076e295a000c15f00ae06a41e7800124663c1478380570bba05cc937815f0352165c38f871b07a21ed4195818a8017069c2ee934504322a0a001c0570006474c00590c301ae) (q (ReplayFast.packedGroup 6 0x33638385f1223e176c04740c7800e1de464040b7863a241a02dc05b0b6a17042dd85c7015a02dc9b5826302e623a205bc0ad26d62722030c7a31005016e003936b00b612841ad405ba6d6016c0568eb9139201f424f405b800e0b3c9b58263063a0dc4447805b00c102d60038d88815b001c1674097800e0b9204ac0070a5d021e2f193cf0f46395473494ea80f716c42e1880680f3001c53a8079000e200c3be85810a3631f45ba941710e2336203cc0070172200c3be8a7509d217342c0851b0bf631f448e819b10a62c0c20b82a717d501ae2e18473100e02ac88f40678dba2012020c4d508ea148c2bd840110aa01e201bc03700f6338c04b8d4f034e2c4403380411aae08f4a29404180ce01046a980971a9e0dc46a1803719c6274c03d85970b4e1bd46a38a830aa23562033c097019900de03d803700d50156382839f00cd00de01b80411aa500de003808700f60dc46a180370b4e067c6a38b8315061304169403786e2069c58889d30bba05cc043807b1aae0d544088d590fd24c444388095024a143402a901912aa00dc11282f5030a3a5a04ac3711a86021c0638a83015601ec15a88111ab221c46a384c505a61d741ed9052810f01ec03580411aa6025404385dd015a355c9e085a709a6320c5fd8b83001604ec03d83b7055208f409540ad815a3564408807a810f021c0d38b10812b025403d40b1876e5132020c07b0082353c058881b1aae3c8c05b40b1950602d4082807b0082353c0d38b1101a6338c058881b1ab2355c9968d492812301205ac00700f601046a781a71622034c05a8cbf076a0d1c4e98725102a008c6ac84151a9215fc56c946119c5034e02080cd9a9e031e0cf8b8280831c94020807a816f20546ac40b580f601ac0588d5900f6206c61f8d568163205403d40ad80f625f403540a381420b8c1b0838b06721f3c0bc40a184464b4200ec4ff0039025e03d85f700d502560cf806a810f01ac03d40818542030c194407b800e343a02ac6b50c9a5564497872d0e2e046402a406f822e0282035c0071a9e2074004805700d64c746ab809719c501ae6a7881d1aae001ca308c8680cf1b44000405b939216e42df85b32b5e008402d87eb0e9d016e00395af0d8606ec376877b0de20dc43d9805b0d1e0e2c0aa8573035a23849ed4061800e1fa46c44055897619ba028c007212d012e0038be91676258c564404582e619ba018c007074500ae02b8097001100a60d380a31629006e09193428013001c9e880071462002448f80091d221e64a3093910e32223c018400980ae006c0228009073200a467d400980a2011401580090bd2166c4f8804a80a3001c02280231b25011602280070036207c015800900ae16cc3f493d113f233fc2cd8399009501160228dad0011011600393d08037001c02280090bd200ac9e880270b360134028856d1d221e649bb86f311d60c9c4ec8cb900361c5478193e912ae4e6c2698069000e17345d98b0880a3001c026802b27a2166c00485e90095013600389c4808b001c00485e900564f440268007008a066c5828d1109de12f401593d10b36364c00482a3015655ec9bb8d1f13b232d42bf80f0808b001c02281ac809b001c2cd89bd00971e640764045800e4f442b680088057001c00493d128c200aa020c81f1aa500ce1f3865f237d00ae00393d100123a4401681370a3e00ac992866d000e4f444ec87991d2215b4019836126ee4e448ae82f72a9d00ce00384bd13b2023419a8a4107960a9c25291d904025382015c0070a3e04dc25e802d00124f443cc83270fca3a442b6802b177a15cc4ec803314820f2c1538283000e0f2c04688770ce255b4944941512761a5a019d4e512522642017c28322e209ec91f402d800e0b52015c00727a20024014856d1d221e6444688eb064e1c5499289d90ca22ef41688715011a00ac48981e729b500ae7c181e704c500a600382bd0011009e0038d1880372d2c3e5869300331c5440240099462001e0d480070036009c014800902e60fbc1f98019139200b42f3806702fd009e00d836b0352006c0148dd702dd006e013800704d6001c01381a90052006407f81a5033a00ac00d802f28ea52aca9d822a805f4fbc1e088a7261e1b5420180bf06fa095a015c1a9005221c4013c1a9005200b400c85e702e605fc01387e9264e00841f88194804f00a40b9802d0bce05fc00d80070032009c0b78307005600843b983f1257500ae37692ac804f006c0b78057033a06f401586bb003200a41c183f50d4a0a6c0b9802d0bce069400d80070eba10641158027114e4fbc41094ab04a601c44b88f528057006c01480070032098c01585c30fd605bc9f7833d0eba53cc4b880cf005d009e45383c127de4c3c4108427017e01c409180e9109e218c7958d96803700a40038019004e006c019866700774c9c10f95ca8037009c00d80070032098c4e48b0b06c5009e212801b803600a41fa80070032009c1c18305060e00844e44027800e098a00dc1a5004e00b4370875d0eb6006c2fa801900a21e74014803b0e862c2c40c87510f1a18b4824956d127e015c96a93b1033a0104014800700320f541f880870f1625c43118f6104760aec7a940418052379c59c83f1058601540588f628077009c01686e10eba1d6c00d8007037203f44c7401ba5aa02342cd856908ce) (ReplayFast.packedGroup 6 0x1f1c03982b9166106c60d180e70eb20b7402b8515006e4adc11f87c6835b002c47087cc83471f340738fa51b82370c7a281a3049208dc0008f771f2e1aec04d822d035a0f8447741ad893a06646ee89388353144401b41a5ab6e00da0d1cfa504a23d120c8cf87229a0384819418985fe1a120c2c26f0d8d057e2ca8dc882b7002405a911f10e205267758d0282673e9c82a80d5215904964e4928304c502962dd80a480571f1432c400b805604940059461155904be1318eb903c1002e3dc812f0016008c554412f8f72057a015c12f14ca0644092802b02bd04be0978a650266296c0d38a1703220d1c989886d10c625a4091800b155204940118597082a2a6c2bf81490f323a441938a3b047a0e4c1ba413380162aa40928c3f004504be0cf8a24824b04940c840a39392552c131404582660b8c0518044824b2abc40b815b00162a8a080c05b1185036621680368107165401b4011a68200da002c00527ba00da002c4392b260044286837101b204940808037034e169c0058005011a1a0407280370cf61a0403981891efa3f9c7e682550fee3732002c00b000a069c08080d9024a14341b8803701d201cc0c48fe4800b020c00280110eaa2722080c083000a0044216859518862722041c5a70bba069cadd80d9024a00442868371033e020c2e185c5100e56dc3b094ff047a4dbc134812e81b30014008826a803f069c11e40058bba04040cf81a7000a007c286801106e24bf4adb876b282252840c2803727e6096c06c824505ee0e3a080c005003e004428680ad0eca21a411c4005803e143400880050ed5001e0038100829f001c0a741a1800e14020cec00703c9065e00381ce832b001c0e64191800e29d2011c007004503e600380f88317001c4ca4189800e08ca097c007025d05f600392808223001c0884179800e24d20bbc0070a6505d60038a688237001c08d416f800e4fea0b2c0070311057e003819682b7001c13a4159800e308a0abc0071a610556003932a82a3001c1e6414d800e05da09fc007075904e6003909a826f001c207412d800e562a08ec007138d042e00389c28207001c4de40ff800e06b207ec007197103ee0038d1481eb001c68e40f3800e335a078c00717e103b60038bf481d3001c58440e5800e2b22071c00719b503760038cd481a7001c69c40cd800e0f3a063c00716d102760038b788123001c1e8408d800e34da045c0071901017e0038d3280a7001c696402f800e337a014c00719b90016017850d0052001412d8007033e05cc6e24005800e14340178029000a17c40cf8173113a3712014c5c3005100be9a2801f06e24adc01b850d034e067c04680d8803f14349e09345003e192c3518af10cd6133a014d3bd0995007e9a2850d27822bc400f809b002214342f888a504b61d9a00fc0b9268a192c28693c1002208e430086a3030a1664a79808d0b8617141ca819f0a1a4f0497e93450022192c35194f300f64dbc2e286010b32002c01b83710e4a05fc11e82fd069209a402984ed171200a467389d11add0046003850d00221d34112802f03260f3c00f911f0fd24eac470855d099217146e2401f800e007c017850d00221d34112819307a20f3c1d5966d006e02e41b892fd2b9a191433c82e307ae4f7c26485b10b7a170c2e28601072e16640928c6301a64dbc1858105047a002c097808b00be3492045c007160e03145bb405f8e42009a00fc007005e1434008874d044a064c1e793c10b6216cc2da9253003e3712017c5dd005d007e008874d0a1a13242b794f3044a191435d86e50d764edc00f8c6709e900be28680110e9a59b43008599011a001c008874d0a1a18042ae84c90b8a170c9ef859927820dc4b3692fd2b9a08943ad805f005e04949db817f25760bec17182f3047a02740978fbb0fea3f1a02fc5c5223e23dc10f817e805f001c008874d0a1a18042ae84c90b860a74005819f0b324f04b3680370eb6022c039802f216e2c22017c50d00221d34112819f0c021574264847f0192017c0058599278259b401b83710eb6031c13884ed005d022e7d080c6802303342e285c30a1a1774300855d27be15640cf83710116520497e95cd006e17c406c925300220a7462383b904ba1da438b82eb0ea5004600383710a1a022ca40803725fa57340cf80d906e603342e285c30bba18042ae93df0ab2069c04885f107a20c3c071876d01ba0bb409283b9002253847da8fb908763eda071c0cd0b8617141b8850d0116520401b92fd2b9a067c06c92530bba18042ae93df0ab217c407183b90ea6097438b83412091038e0038dc481b3001c04883cf01b20c9206ec007072e0e5417683d0819b14342ee86010aba4f7c0cf83710116520497e95cd006e13242658751147a033413186510b46001c04883cf066e03661ed8964819b21a4a9986ef0b45020e04184cc811714341b8808b0dc61bbc97e945d019a023428685990c0205640a985b1061a0c14a7984ba819b0dc428692fd094e069c0ed408b8a1a0dc404580cd036e50e43b486b50e2e1b3406c8706819b022c1b880dd0ea21ad4131807d01990376003850d01b9022e003850d0116037616787688117001c32686510a1a0dc43a88263048e53644c185dd27a604943dd95b70115007e35d822b11c2003c00f8ea681b306dc3f285db0e922012069c3710d8e)))) (q (q (ReplayFast.packedGroup 6 0x16c003819f001100ee056803a80d7069c0034025815a016c012823880c30dc4003405b8bb6001a02bc509006d01462fb8006807316243c2853880670304a1389990aee23ec1ee885322a900c618b8b868013023c04d80cd0599001e0048007006236a40568e910bd2057409740078062002400392dd0fd204e42f49327028a21c40b9946b0efa193436486df025a3b04107818b001602ac7278037085e1a44ae587db043e0bec3ae901908ce156444e40078066014c018800700660024abd818b28d217a402685130f42014401c80f480a3002c003805102720564018957b031615e404040518062002400385e90de2016c208403993ae04e421987170af2172c00584f1281e02ac48b88ed00d6507c268803700f21004364891a8067001c02b83990291001e0188009223e200c03d803309a6001c50194690f2200e42f485130c5a53cc0ca40078066134c0188009223e01ec40180510c2618545a586550ec2002c05b8723000e4ff4a99826a80a3134c0188009223e200c2f4880711a204e4005819509e2040c3e44039a23e01ec2f284ac806700c4004911f10061df403d85e9100e1f7446881390066056c030818b0016415c0a68a03007200dc40980511e1e0414ad740518ba2148c6cb857d1aee030c028855300de2cac0cd8549173d01be2c9935d0885014623a833f096e05a447d8b9f10a6066c2218b2a8073146c36c86811b2d00ce005808d005e014c004803101f2066c07494690b060024018911f100617a440388d1027217342fd89170d1a24544798087001200c4085811d223e200c2f4880711a204e42e6804d0fba1df403d87f100ae062c25f851b075200dc462881301ea11d44ac8159221e05ac21585ce8063002405a803300621ec41b0806f007204c431e819b022e598476580cd2b3500e602b803900a201bc03b80330062002405a8be5006e0d8432f83db0016025c0a8807301fe1a2c7de81931eb2030c04a88c31aed025600480b5006600c4028868b17ca00dc005815100e60d8409a865f02ca0b7c7df407787320e7c67c406f806600c400480b500a22f9401b865f00ae0f6c005809700de0f240a8813b017e106cb1740518072014a019c0330536002c01c8097016a015c02880ad03a601dc1a180531b320f6c3fc87f5073604d41b68cfb02aa05440b9857f024e01c49c68593020a0424083885f10c22194a7688af0d1a222c04a831f063214dc10887ab05c2101c305407780a2002c03b8151012e04d40aa857f0b5204ec1a5812703a600e405a80570012014c6cc83db0b261fe43fa938d02da217c4308105115e1a34a76831f0a9e1e9c97b4077812e01440e9830f007202d402b816700a60f6c32f819b0122456a019c00b012e00cc15380508067014401c805300ae36641cd87f50ff20e7c3fb865f07b604d40aa830f0016025c05a81d300660db40a8857f024e01c494985930212041c42f8865115e222c18f83190422084c3d5947d05c100ce32f805707b600cc8e3914b0122064c75e884318f60a34363810e807301dc01b80b50012046c04a85110072054408f811700b6077201cc077006e002405a81010a8a05542e58be50062205c0058039022635f208dc0b50a8a05542bc8077006e00245f280310016025c1ff940f027624640cd886302a258ec02841018016002405a8077006e15145f281550062172c080813b0336054401c80f502271394a168050807301dc01b8009016a2f94018800b0226142c01c926700a2315404a4101816a15140aa857900ee00dc0048be500621a6c2cd809728620ffc272809501ea04042a640398d36166c23e92c7085a00e41b6835280ef01dc27b800a80ef01dc0a8811b00ee054409e819b027504f60aa805128b224744298097001605f405f8bac82774c7c04e407780ee014209ac545016901de03b81350062055c9d4891911ca05dc05a93e502aa218c48b868d027616040a0815f020a050c29d8175027905de05a93e502aa160421c809502ca146c22481758efa19e45de4141816a04d4018843900ee055c9d4891927ca218c09d844502820594082815f8bce05d20abc0b50b964f940aa4135816a58fc2e5854502a9044e503804c821f0a940c18b5f03fa3dfa073c3610621026e04d817902ed032e1df808a81370ebc0bb4099a73600da036c43f05b9019608986bc80c71f540a7404f82be00da000c0650001007e23680368003002c3e6800111c2002c3e681a3035a000400f80e7094612740cc80570be21414131804f0ca2018c04c818f019600343cb404f8016068c02b80e7003e00042508263130a143c01b80730332013c03682fd06ca2842036cb3100da0074011406d9662000e13980e88003002c3e6823910d2000400f81a3035a039c02b85f10a1e1cac2ec80370b6e01d40368191121a026c15c80e1000641f204dd1d523961aac3948518803f002c0d181ad0f9a039c08780010472026c09a801f02ae0ad475780570bfa1bf200fc00b0346039c02b8515003d04d600587cd021e08e404d813500ad043e087800b0f9a2384131410f8016068c0d6810f0e0a23bc0d841ad9d5a03846fa410f8ca2002c0d681b12ab21adc4758de90f9a015c08785db26224af43cc8099036a1a74ae0818f019d06d602b8de90016068c3e680e7033e069c2ff81b5006e5204118846c836b) (q (ReplayFast.packedGroup 6 0x17fc1b88021002e15940314021800e01e41b89357029d005e00385f100021bec17e83030dd201e42ff803b06e20024114814e801335fc30240018002018416840018066005c000800b04c604644e484a3111e238475c807d07120094003800906e2053c4478eb9056e008408f89830fea039c0854033806600fc1bb8047044e232409685e72519011e01f81190bce05cc2578657008e025c03d403f80120202019c017000200cc250810304be00fc3ac806d035100fe01980170206001c25180890016015415c803b0a0a01cc0cf8173034e033c1d980aa8067005c0008009007e00cc030839f00aa016c12180070a0a1c7c387918c80b700fc03080550012001c282871f0e1e47ba01fc00b0572019a019c017010a002c00381a7007601cc03a80e4802f179c02d817302fe00fc0a9803304c6044c00b811f2ce600ec07f403380b605cc2f3887f000e0dc401d8505011200cc60b804680f706a404f808900f5016e02d82390176098a02dc87b111e2722023c5e70472046405284af016604cc0614043848a00a2007c815185500360068007016e011c327800d000e015c005819f019e177402d8055007617c404a80430dfe25c435b86bb022238ac007829d0135010e006800700ae002c0cf80cf00b6015404b80430e6e1cbc4b8802d2161010e006800700ae002c0cf80cf00760254021809b8136033408d4047800e00340cf805b00aa002c02b80970192035443880af0136139c02340d5926e033c06a897121a2435206ac0cf0e521cec3fb83ed21a503260068007016f016c02b871e815f21c4066400f8c9e003c9604047a4861cec92240438bd2573ca2b400f82e605b4066400d800e001602485dd000a193c250957f01ae003c02394572b2e0b5c02a8545004500162ee80b7015e515c00580b7015e189c2ee817f02e256bc03f804904d6067c08481a70be2316c04d80cd045e1874077800d0086032408d80d50e5201541b880050ebe078c0d58971168a2b5c60785771821035684090cb01aa3f7208dcfdf2106035486641118e1e20540b740ef8ca6030cabf83710f3a053a05bc049253609ac08480b7026a03ba05bd29b021217740b99629026a02da077c0b701ae003c07741098092272203dc07b00a903de02b800681e7065c088802480f71c7c06f4049800e069c00380f3009250442eb81890e8101260798657009255fc07b807b00b604e203dc0f70cae01244d380f3282255fc03d860081ef03cca0880ff02da04ca079c0490cae001c2ec80f3021203dc0934109800e176408d800706e2195c02480c302121d0405a41098016195c02480c3025e1e743d1800706e201540358013026a03c4084807500e62b4c4068ad482130dc402a81091f5903c61b880550cfe19f4613881501e104d61b8802c8263004c098807315aa0e6c07241319f720de47ce412f8cae0124061929b000d049e061811a81ef0bfc17e932081e7020c2c680c281c73c8c01440d986c24c8a01bc08301b200da06ec00500a9031e3ac866d0c0902ee32888da8067037c0194081830a001a038c2e30051019e030805480671d8c02a402f8e2a019a014c00b025e00a40388be28053001c0408055005200bc0198cb1187e20546824081805217742a2803306e232c46748cf301020042055ce171c2a1d3c07b4033823e02ac063830f027e001c0558033025e17741b880050016004406e80f3018215da055c033025e001c1a385dd033e0014005801116e2266467640338066047c5b84033800e002c0c0830f005204fc02a812f27a6134c0178033058234144d889b3135e002403c810719d233cc055805719da4ebc060884d08862f8a055c347024e01ccac88265028e02ec05e80ab074d00ce40a80548053001c09880330052038c09a81398046015209ac5e9025e067c0028011018e03cc2c3800a806704bc00380230bba01540cf8371000a2dc409c8ced002200cc005401180b60042099c5e3024205fa098c421005d04be0358b008157173c4624037806e238c055405580aa047e0cf8006823b0364265411b810600ec30041178fbe06fa020c5d30081022600480888227052c125410f8af6124a050d5ed0141042e1b380d281970ed40654085810a0002081c777000101e6081807882130b040d0410798ca1052081c00905dd0406004870481f3002437340e18012447a06dc0090df1035e21c841c818710e421140b78872107a05ac4390d4d00de2378036815711a401b409f8a0600da04bc455006d025622b8036811f1a4c01b408d8d3200da03dc58f006d01be217803680bf177400340158012005202ac05500be001c0d38b3100f615fc554806f174a053c579926327a6519c6bc803709a601cc043c99907be03aa02acc251ada2e940378d9f00be001c55481a7166201ec2bf81230b26217c068886510a201c41a885dd00de015404380370b2a56dc30084d328ce110a043c12327ce041413e817f02c6061a040c36103f20a7c991407b9b0e01bc2a2814e80f317a400485e10822498ca76853f100501be02f806f19fe2e9400381a716622aa4abd8d8728123092037c00700de2e9203bc071025501be00581a71662328ca3083b7017e367492e80711849016e28a80368077143c01b40258266009406d80e11ff900967a380d71eb90026012803b111e02b404f8de90076) (ReplayFast.packedGroup 6 0x1c0058005033e25c401380250056000443788f9001200a2000c0b10001016e989800080a750240004051abe20002004c085001101362008008809711d400440498ba20022023c07d000101161d88000808701b40044029805235f2020c3b7000100b60228000805700a4654402580522eaa002c0f7000a001c0128ec7023e00845d44025800e067c0148bab000b00140054021804a0002002c021000a00b4000800900ce01f4024807520b100860008009000a019c03e85ef0096098422f8049239e3ad48ee9059230e0fdc05380a9091a12140d9802121ce2fb401e83b102d20dfc01588290f5a02e405e886b023a4acc2008129021900f60218006805700042f78169022a0dfcadc4021800a000400480670096098403e91cf05fa0f948e14005805a00144e480010012019c123807d1d6e17cc3278061004205ec0998094804317a4ad7805b00410016000800900ce01f401691dd000a098c00080090052019c123807d2236473c0158001001200a403e8067048e4164242848d0d76446c01e81af0c860fdc75a91cf0bde05a40318659215e21cc43c95c725be04a4959886b10520dec3f087e323721844012865b0f02479c32684ba805f17740d2402980ca0006035800b0002008c00380e9011600a49e9819f01ea015c017809c805300240118007034e03a40cf809d024600040b4804d00164f4c26985970bba11d408b84b90c36034c006807b109a007404b400f8012019c03b40018002002c004804b015a026a000c00900a2014c0d380e90046165c2ee804d0a8a003c005962900ce067c04e8043020a00043d8836100ba01c404583ab0b22010405f80c5010200a4095808f00de011a000c05100a6010c082819f013a002c2ee800f2c52008c2a2800901fa019c0d380e90116032c05f809f0a4a0314034886f000223e404380f480eb0024a2791e480ab036c3ca9318806700cc011404f8cee2e8c0484027800e000e0d38002803b01a403980188037002400d88d306861df400e4009804e013c004800a809f0194013404780d20262017c169077a024a00fc0f90bd200ba000c0570001006600f8011802202340478018803f00c400f40378f323a4440287d10fce036c3bd40318f323c0a004c0070012067c03c4009834e008c023803100aa041c03a80e32812013a002c0090009000e0018004805b00b40024001800200da030c0050002018202cc0590009012e000804b0009027e2f5800481375584002409783fe001204ac0012a11024e0c68004811351540024087ab560012042c9a300090206000947a80ff558c002407d8582001203dc737000901e60008b8a804f0004013407580023582036c4eb0009019e279800480cb20540024055800235ca027c001181d011e0008b16808b0aac0024041855a0012018c00113bd008e0118004804b206c0024015800e001427c84d3009d00465a58789011e0052002c001000e0374005819f0bba069c0088025008a2e2c5608073000a2e644b88540800b15140228007034e067c56080070bba004401892fd024216342ee80050a8500c60328045004a001c2ee8011033e002c0238031020a010c0bf8163008100c6018807300ce01545ca406790220d549f38b96808f00040058073008e189c5d48b8b173204141aa93e68083001c2ee8011001601cc0328045004a067c06e80310082157c5cb4031800200c2020c8110fbe01045ca4065808a001c0cf809c80ab100408786f6808b000400385dd00220094214800b008a01542c4812312c626644008587020a0d0c33c804302d2058427180fb0f4e07d202ac045000e069c07440458002002c00385dd0022009402280c109c2069c58b942711f6214c7a58ad6808b030427080730b12021a012c00701ba03d40008045000e177400881a7033e03740058d5f163613b4039858900aa00944b880ea80ab00040228007034e037458d81230bba00442c4800b00e6357c0078043020a050c430868d0dee04cc6ba4045800e067c06e8b908003019c000800727a6008a004c725001100460088054805b1c940164029808a00a2031c3730249018639280a280bb0284014405b86e6070a025c7250201011e0708054807f0514014403b86e604fa01ad401005100cea308028804b0dcc09b4021ab9600a200bc7e90051003e0b98028801300b44e44001800e00ec0d38013000e067c28280cf002e001c1b880550002003c07640018012001c1b8805500760004006800b090601d415f802d1eae3dcc7d48f3f006a19640499482802f01e400340098002005cafc8029001a585413086c70df6001c638807f15c201e42ff81b706e201540d3803b0be2179c0058009016a03c40e580651016008417c87a502621dc467887cc80430154405802100e6039456682c1066500867d68fe31fda3db429a819c8013000400680172c2a098437486fb000e01fcafc8ae10bfe06dc01d83710be2179c005877b0042031c0048033036e072c03280d9004900ce0db82ff05f2072c03284df004b017407940218002003400b96150dd21bec0db877b000e17fc2d64017800e04d400385ff00760dc40068017051e11e401080b50c960bf40db877b06061f52010c00d002e08e4082800706e201540d3819f0a0a00ec00580df24f20bf44c5804b05821f1c1f2827e802f0bf4181800700f2))) (q (ReplayFast.packedGroup 3 0x48c011800b001201240268039020a00f402d886b10da1a34431801a8013001c000800500463b1c00694f50086002c0398009192d001608f806b1582001c00081a70bb6060402880050106002c01780cf00fe2b940118015007e005c01a801100aa03e40188059003e1dec0274015800a002c02381690002002c00a80830042069c2ed8b3512ea3b1c02b800d1636006402580c10c3647aa002c001034e0604001804523ee008c7638c3f001600341ac8013164650dc0268fd6800700cc000c02b023e001c00580050086000c0398000801300b405f800880030004044802480032134068800100490026020812a800b) (q (ReplayFast.packedGroup 2 0x14000800700d6008c2cb80031312002c763800d003a041c5cc804d01c630fc009803b06b23f5a001c003000e0014000805f0012020c300800d0016011c022805b10de214401180150182025c007898f0039005602f80070002001400480830c02003401194f5001600bc6ba8053182100260008005000e) (ReplayFast.packedGroup 0 0x8f800100be000c0118989000a0044003800100be165c01b400580be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39373 : (runProg 6 (evenMask 217) (s39373,get4 s39373 0) p39373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3205 u128 128),(R Z6898 u70 70),(R u1 Z3 1)⟩,⟨Z1002,Z4724,(R Z7737 u94 94),Z1002⟩,⟨Z1742,(R Z5387 u84 84),Z1742,Z1742⟩,⟨(R Z2482 u128 128),(R Z6084 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z167,Z3500,(R Z7012 u70 70),Z167⟩,⟨Z1158,(R Z4874 u72 72),Z1158,Z1158⟩,⟨Z1939,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1939,Z1939⟩,⟨Z2648,Z6402,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z446 65),Z3707,Z7406,(R u65 Z446 65)⟩,⟨(R u90 Z1349 90),(R (R Z5011 u63 63) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2075,Z5750,Z2075,Z2075⟩,⟨Z2782,(R Z6582 u94 94),Z2782,Z2782⟩⟩,⟨⟨Z724,Z4232,(R Z7569 u94 94),Z724⟩,⟨Z1477,Z5283,Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5855,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),Z6789,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3290 64),(R Z6939 u70 70),(R u65 Z29 65)⟩,⟨Z1068,(R Z4781 u72 72),(R Z7778 u94 94),Z1068⟩,⟨Z1780,(R Z5412 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6140,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,Z7097,(R u65 Z239 65)⟩,⟨Z1204,(R Z4896 u72 72),Z1204,Z1204⟩,⟨Z1981,(R Z5582 u87 87),Z1981,Z1981⟩,⟨(R Z2677 u84 84),Z6440,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3769,Z7432,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1387,Z5045,Z1387,Z1387⟩,⟨Z2102,Z5775,Z2102,Z2102⟩,⟨(R (R Z2838 u87 87) u127 127),Z6646,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z809 80),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7598 u94 94),(R u80 Z809 80)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5307,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2294,(R (R Z5872 u63 63) u127 127),Z2294,Z2294⟩,⟨(R u90 Z2990 90),Z6815,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R Z6963 u70 70),(R u65 Z64 65)⟩,⟨Z1103,(R Z4809 u72 72),Z7808,Z1103⟩,⟨Z1856,(R (R Z5472 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6298,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,Z3598,(R Z7140 u94 94),Z309⟩,⟨Z1221,(R (R Z4936 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2029,Z5685,Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z6480,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3830,Z7474,(R Z586 u16 16)⟩,⟨Z1412,(R Z5203 u84 84),Z1412,Z1412⟩,⟨Z2202,Z5794,Z2202,Z2202⟩,⟨(R u64 Z2854 64),(R Z6720 u70 70),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4580,Z7645,(R Z904 u26 26)⟩,⟨(R Z1594 u63 63),(R (R Z5334 u84 84) u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 Z2324 109),(R Z5994 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3069 64),Z6842,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R Z6980 u70 70),(R u65 Z127 65)⟩,⟨Z1134,(R Z4856 u72 72),Z1134,Z1134⟩,⟨Z1881,(R (R Z5505 u63 63) u127 127),Z1881,Z1881⟩,⟨(R u49 Z2578 49),Z6358,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z365,Z3652,Z7219,Z365⟩,⟨(R Z1279 u26 26),(R (R Z4965 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2056,Z5723,Z2056,Z2056⟩,⟨Z2763,Z6542,Z2763,Z2763⟩⟩,⟨⟨Z615,(R Z4020 u72 72),Z7527,Z615⟩,⟨(R u90 Z1443 90),Z5253,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2230 107),(R (R Z5827 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2887 u128 128),Z6742,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4648 u63 63) u127 127),Z7669,(R (R Z984 u84 84) u87 87)⟩,⟨(R u64 Z1634 64),(R Z5371 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2361 109),(R Z6044 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3124 45),Z6863,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3209 u94 94),(R Z6907 u70 70),(R u1 Z12 1)⟩,⟨Z1006,(R (R Z4732 u63 63) u127 127),Z7742,Z1006⟩,⟨Z1754,(R Z5393 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2494 49),(R Z6094 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3506,(R Z7027 u70 70),(R (R Z190 u72 72) u84 84)⟩,⟨Z1162,(R Z4879 u72 72),Z1162,Z1162⟩,⟨Z1956,(R Z5564 u87 87),Z1956,Z1956⟩,⟨Z2652,Z6412,Z2652,Z2652⟩⟩,⟨⟨Z474,Z3719,(R Z7414 u94 94),Z474⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5020 u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨Z2786,(R Z6590 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4250 u63 63) u127 127),Z7573,(R Z748 u16 16)⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z5860,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,Z6798,Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z35,Z3321,(R Z6943 u70 70),Z35⟩,⟨(R Z1090 u87 87),(R (R Z4789 u72 72) u84 84),(R Z7784 u94 94),(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z5416 u63 63) u84 84) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6156,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z260,Z3557,Z7108,Z260⟩,⟨Z1209,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1209,Z1209⟩,⟨(R Z1991 u70 70),(R (R (R Z5586 u63 63) u87 87) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2681,Z6454,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z525 43),Z3797,Z7448,(R u43 Z525 43)⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5780,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2842 64),Z6676,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4524,(R Z7602 u94 94),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5311 u63 63) u127 127),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),(R Z5956 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3009 43),Z6822,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R Z6967 u70 70),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z4816 u72 72) u87 87),Z7843,Z1107⟩,⟨Z1863,Z5482,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6312,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3603,Z7147,(R (R Z347 u72 72) u87 87)⟩,⟨Z1225,(R Z4942 u84 84),Z1225,Z1225⟩,⟨Z2043,(R (R Z5701 u63 63) u127 127),Z2043,Z2043⟩,⟨Z2734,Z6494,Z2734,Z2734⟩⟩,⟨⟨(R Z590 u16 16),Z3847,Z7493,(R Z590 u16 16)⟩,⟨Z1420,Z5210,Z1420,Z1420⟩,⟨Z2206,(R (R Z5806 u63 63) u127 127),Z2206,Z2206⟩,⟨Z2859,(R Z6724 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4588 u63 63) u127 127),Z7649,(R Z908 u26 26)⟩,⟨Z1610,(R (R Z5338 u84 84) u87 87),Z1610,Z1610⟩,⟨(R u109 Z2328 109),Z6005,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,(R Z6848 u94 94),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R Z6994 u70 70),Z141⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4860 u72 72),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1885,(R Z5522 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z6368 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3660,Z7233,(R Z374 u16 16)⟩,⟨(R u90 Z1286 90),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,(R (R Z5731 u63 63) u127 127),Z2060,Z2060⟩,⟨Z2770,Z6554,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7534 u94 94),(R u45 Z634 45)⟩,⟨(R u90 Z1451 90),Z5258,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2235 107),Z5832,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2891 u128 128),(R Z6755 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z990,(R (R Z4690 u63 63) u127 127),Z7678,Z990⟩,⟨(R u64 Z1643 64),(R Z5375 u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6052 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3141 109),Z6871,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),(R Z6913 u70 70),(R u65 Z21 65)⟩,⟨Z1010,(R Z4745 u72 72),(R Z7769 u94 94),Z1010⟩,⟨Z1769,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3521,(R Z7073 u94 94),Z194⟩,⟨Z1166,(R Z4885 u72 72),Z1166,Z1166⟩,⟨Z1964,(R Z5570 u87 87),Z1964,Z1964⟩,⟨Z2660,Z6420,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z488 90),Z3738,Z7418,(R u90 Z488 90)⟩,⟨Z1361,(R (R Z5028 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2087,Z5763,Z2087,Z2087⟩,⟨(R Z2809 u63 63),Z6612,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4312 u63 63) u84 84) u127 127),Z7578,(R u80 Z755 80)⟩,⟨(R Z1514 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),Z5864,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2979 90),Z6806,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R Z6949 u70 70),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4793 u72 72) u84 84),(R Z7789 u94 94),Z1095⟩,⟨(R u107 Z1819 107),(R Z5424 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3574,Z7113,Z270⟩,⟨Z1213,(R Z4921 u84 84),Z1213,Z1213⟩,⟨(R Z1995 u70 70),(R (R Z5662 u63 63) u127 127),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2699 49),Z6464,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3811,(R Z7454 u94 94),(R u107 Z548 107)⟩,⟨Z1395,(R (R Z5053 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2172,Z5784,Z2172,Z2172⟩,⟨Z2846,Z6690,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4550 u63 63) u127 127),Z7608,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R Z5317 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z5976,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3035 107),Z6826,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R Z6972 u70 70),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z4822 u72 72) u87 87),Z1111,Z1111⟩,⟨Z1870,(R (R Z5493 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6332,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3614,Z7163,(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z4948 u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2048,(R (R Z5707 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2754,Z6506,Z2754,Z2754⟩⟩,⟨⟨Z599,Z3866,Z7506,Z599⟩,⟨Z1430,(R Z5224 u87 87),Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z5812,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,Z6731,Z2870,Z2870⟩⟩,⟨⟨Z936,Z4616,(R Z7655 u94 94),Z936⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5355 u84 84),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),Z6012,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3099 u128 128),(R Z6852 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3467,(R Z6999 u70 70),Z158⟩,⟨Z1150,(R Z4865 u72 72),Z1150,Z1150⟩,⟨Z1889,(R Z5535 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6378,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3679,(R Z7258 u94 94),(R Z379 u16 16)⟩,⟨(R u90 Z1335 90),Z4994,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2064,Z5741,Z2064,Z2064⟩,⟨Z2774,Z6562,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4103,Z7540,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u84 84),(R (R Z5267 u63 63) u127 127),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2239 107),(R (R Z5836 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z6780,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z994,(R (R Z4706 u63 63) u127 127),Z7683,Z994⟩,⟨(R u80 Z1659 80),(R Z5379 u84 84),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6062 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R Z6886 u70 70),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3281 64),(R Z6934 u70 70),(R u65 Z25 65)⟩,⟨Z1063,(R (R Z4768 u72 72) u84 84),(R Z7773 u94 94),Z1063⟩,⟨Z1774,(R Z5408 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3540,(R Z7086 u94 94),(R u65 Z231 65)⟩,⟨Z1172,(R Z4892 u72 72),Z1172,Z1172⟩,⟨Z1969,(R Z5577 u87 87),Z1969,Z1969⟩,⟨Z2668,Z6432,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z498 78),Z3760,(R Z7425 u94 94),(R u78 Z498 78)⟩,⟨Z1381,Z5040,Z1381,Z1381⟩,⟨(R Z2098 u72 72),(R (R Z5767 u63 63) u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2834 u127 127),Z6630,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z776,(R (R Z4366 u63 63) u127 127),Z7589,Z776⟩,⟨Z1521,(R (R Z5302 u63 63) u127 127),Z1521,Z1521⟩,⟨(R u107 Z2275 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2985 90),Z6810,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3353,(R Z6959 u70 70),(R u1 Z43 1)⟩,⟨Z1099,(R (R Z4797 u72 72) u84 84),Z7797,Z1099⟩,⟨Z1837,Z5451,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z6198 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3583,Z7131,Z300⟩,⟨Z1217,Z4928,Z1217,Z1217⟩,⟨Z2020,(R (R Z5671 u63 63) u127 127),Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z6472,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,Z3817,(R Z7458 u94 94),Z559⟩,⟨Z1408,(R (R Z5194 u84 84) u87 87),Z1408,Z1408⟩,⟨Z2177,(R (R Z5788 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2850,(R Z6714 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4560,Z7637,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,(R (R Z5330 u84 84) u87 87),Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z5984,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,Z6834,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R Z6976 u70 70),(R u65 Z117 65)⟩,⟨Z1115,(R Z4847 u72 72),Z1115,Z1115⟩,⟨Z1877,Z5499,Z1877,Z1877⟩,⟨Z2574,Z6350,Z2574,Z2574⟩⟩,⟨⟨Z357,Z3635,(R Z7206 u94 94),Z357⟩,⟨Z1254,Z4957,Z1254,Z1254⟩,⟨Z2052,Z5711,Z2052,Z2052⟩,⟨Z2758,Z6526,Z2758,Z2758⟩⟩,⟨⟨(R u80 Z608 80),Z3888,(R Z7522 u94 94),(R u80 Z608 80)⟩,⟨(R Z1435 u26 26),(R Z5232 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z5816 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,Z6738,Z2878,Z2878⟩⟩,⟨⟨Z960,Z4632,Z7661,Z960⟩,⟨Z1627,(R Z5363 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2357 109),Z6022,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3103 u128 128),Z6857,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z162,Z3493,(R (R Z7004 u70 70) u94 94),Z162⟩,⟨Z1154,(R Z4869 u72 72),Z1154,Z1154⟩,⟨(R u109 Z1924 109),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z6388,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z423 1),Z3684,Z7401,(R u1 Z423 1)⟩,⟨(R u90 Z1342 90),Z5003,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2068,Z5745,Z2068,Z2068⟩,⟨Z2778,(R Z6574 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u109 Z664 109),Z4212,Z7561,(R u109 Z664 109)⟩,⟨Z1471,(R (R Z5276 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u43 Z2243 43),(R (R Z5849 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),Z6785,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z998,(R (R Z4718 u63 63) u127 127),(R Z7733 u94 94),Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u64 Z2449 64),(R Z6072 u70 70),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3174 64),(R Z6891 u70 70),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3206 u94 94) u128 128),(R Z6904 u70 70),(R u1 Z4 1)⟩,⟨Z1003,(R (R Z4726 u63 63) u127 127),(R Z7738 u94 94),Z1003⟩,⟨Z1745,(R Z5388 u84 84),Z1745,Z1745⟩,⟨(R u49 Z2490 49),(R Z6086 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3501,(R Z7013 u70 70),Z182⟩,⟨Z1159,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1159,Z1159⟩,⟨Z1943,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1943,Z1943⟩,⟨Z2649,Z6404,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3708,Z7407,Z455⟩,⟨(R u90 Z1353 90),Z5015,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,(R (R Z5751 u63 63) u127 127),Z2076,Z2076⟩,⟨Z2783,(R Z6584 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z736,Z4244,Z7570,Z736⟩,⟨Z1503,(R (R Z5284 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u43 Z2248 43),(R (R Z5856 u63 63) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),Z6794,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R Z6940 u70 70),(R u65 Z30 65)⟩,⟨Z1076,(R Z4782 u72 72),(R Z7779 u94 94),Z1076⟩,⟨Z1781,(R Z5413 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3551,(R Z7098 u94 94),(R Z244 u70 70)⟩,⟨Z1205,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1205,Z1205⟩,⟨Z1983,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1983,Z1983⟩,⟨(R Z2678 u84 84),Z6442,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3774,(R Z7444 u94 94),(R u43 Z519 43)⟩,⟨Z1388,(R (R Z5046 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5777,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6656,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z4510 u63 63) u127 127),(R Z7599 u94 94),(R u80 Z810 80)⟩,⟨(R Z1541 u26 26),Z5308,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2299 45),Z5903,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2991 90),Z6819,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,(R Z6964 u70 70),(R u65 Z65 65)⟩,⟨Z1104,(R Z4810 u72 72),Z7809,Z1104⟩,⟨Z1858,Z5473,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6300,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z310,Z3599,(R Z7141 u94 94),Z310⟩,⟨Z1222,(R (R Z4938 u84 84) u87 87),Z1222,Z1222⟩,⟨Z2032,(R (R Z5686 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z6484,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3842,Z7479,(R Z587 u16 16)⟩,⟨Z1413,(R Z5206 u84 84),Z1413,Z1413⟩,⟨Z2203,(R (R Z5795 u63 63) u127 127),Z2203,Z2203⟩,⟨(R u64 Z2855 64),(R Z6721 u70 70),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4585 u63 63) u127 127),Z7646,(R Z905 u26 26)⟩,⟨Z1599,(R (R Z5335 u84 84) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2325 109),(R Z5996 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3070 64),Z6843,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R Z6982 u70 70),(R u65 Z128 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4857 u72 72),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1882,(R (R Z5507 u63 63) u127 127),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6362,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z366,Z3653,Z7222,Z366⟩,⟨(R u90 Z1281 90),(R Z4970 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2057,(R (R Z5724 u63 63) u127 127),Z2057,Z2057⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨Z618,(R Z4032 u72 72),(R Z7531 u94 94),Z618⟩,⟨Z1445,Z5255,Z1445,Z1445⟩,⟨(R u107 Z2232 107),Z5828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2888 u128 128),Z6745,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4670 u63 63) u127 127),Z7673,(R (R Z985 u84 84) u87 87)⟩,⟨Z1636,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6046 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3125 45),Z6864,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3210 u94 94) u128 128),(R (R Z6908 u70 70) u94 94),(R u1 Z18 1)⟩,⟨Z1007,(R (R Z4737 u72 72) u87 87),Z7744,Z1007⟩,⟨Z1755,(R Z5394 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6110,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3512,(R Z7029 u70 70),(R Z191 u84 84)⟩,⟨Z1163,(R Z4881 u72 72),Z1163,Z1163⟩,⟨Z1959,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1959,Z1959⟩,⟨Z2653,(R Z6414 u94 94),Z2653,Z2653⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3733,Z7415,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5023,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2081,Z5758,Z2081,Z2081⟩,⟨Z2787,(R Z6592 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4252 u63 63) u127 127),Z7574,(R Z749 u16 16)⟩,⟨Z1507,(R (R Z5291 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u43 Z2252 43),(R (R Z5861 u63 63) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,Z6800,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R Z6944 u70 70),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),(R (R Z4790 u72 72) u84 84),(R Z7785 u94 94),(R Z1091 u87 87)⟩,⟨(R u43 Z1802 43),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2520 113),Z6158,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z263,Z3559,(R Z7109 u94 94),Z263⟩,⟨Z1210,(R Z4901 u72 72),Z1210,Z1210⟩,⟨(R Z1992 u70 70),Z5653,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2682 49),Z6456,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3799,Z7449,(R u43 Z531 43)⟩,⟨Z1392,(R (R Z5050 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5781,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,Z6680,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z822 80),Z4532,(R Z7603 u94 94),(R u80 Z822 80)⟩,⟨Z1572,(R (R Z5312 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3015 43),Z6823,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z6968 u70 70),Z88⟩,⟨Z1108,(R (R Z4817 u72 72) u87 87),Z1108,Z1108⟩,⟨Z1866,Z5486,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z6314 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3604,Z7148,(R Z348 u72 72)⟩,⟨Z1227,(R Z4944 u84 84),Z1227,Z1227⟩,⟨Z2044,(R (R Z5704 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2748,Z6496,Z2748,Z2748⟩⟩,⟨⟨(R Z591 u16 16),Z3848,Z7502,(R Z591 u16 16)⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z5807,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z2860 64),(R Z6725 u70 70),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4592,(R Z7652 u94 94),(R u90 Z926 90)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R Z6849 u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z147,Z3462,(R Z6996 u70 70),Z147⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4861 u72 72),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1886,(R Z5530 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6372,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3671,Z7234,(R Z375 u16 16)⟩,⟨(R u90 Z1287 90),Z4991,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2061,Z5736,Z2061,Z2061⟩,⟨Z2771,Z6556,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z638 45),(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z7535 u94 94),(R u45 Z638 45)⟩,⟨(R u90 Z1452 90),Z5263,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2236 107),Z5833,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2892 u128 128),Z6758,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z991,(R (R Z4692 u63 63) u127 127),Z7679,Z991⟩,⟨(R Z1646 u16 16),(R Z5376 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6054 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3150 109),Z6872,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3278 64),(R Z6914 u70 70),(R u65 Z22 65)⟩,⟨Z1014,(R Z4746 u72 72),(R Z7770 u94 94),Z1014⟩,⟨Z1770,(R Z5404 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3522,Z7076,(R u1 Z195 1)⟩,⟨Z1167,(R Z4886 u72 72),Z1167,Z1167⟩,⟨Z1965,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1965,Z1965⟩,⟨Z2662,Z6422,Z2662,Z2662⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3756,Z7419,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨Z2089,Z5764,Z2089,Z2089⟩,⟨Z2810,Z6616,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z758 80),Z4328,Z7580,(R u80 Z758 80)⟩,⟨(R Z1515 u94 94),Z5298,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2982 90),Z6807,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R (R Z6950 u70 70) u94 94),(R u1 Z40 1)⟩,⟨Z1096,(R (R Z4794 u72 72) u84 84),(R Z7791 u94 94),Z1096⟩,⟨(R u107 Z1827 107),(R Z5426 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3575,Z7114,(R Z271 u14 14)⟩,⟨Z1214,(R Z4923 u87 87),Z1214,Z1214⟩,⟨Z1996,Z5664,Z1996,Z1996⟩,⟨(R u49 Z2700 49),Z6466,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3813,(R Z7455 u94 94),(R u107 Z554 107)⟩,⟨Z1397,Z5054,Z1397,Z1397⟩,⟨Z2174,(R (R Z5785 u63 63) u127 127),Z2174,Z2174⟩,⟨Z2847,Z6692,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4551 u63 63) u127 127),Z7619,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z5319 u84 84),Z1577,Z1577⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),(R Z6830 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R (R Z6973 u70 70) u94 94),(R u1 Z102 1)⟩,⟨Z1112,(R (R Z4823 u72 72) u87 87),Z1112,Z1112⟩,⟨Z1873,Z5494,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z6334,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3616,Z7164,(R Z352 u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z4949 u84 84),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2049,Z5708,Z2049,Z2049⟩,⟨Z2755,Z6514,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z602 80),Z3868,Z7507,(R u80 Z602 80)⟩,⟨Z1431,(R Z5225 u87 87),Z1431,Z1431⟩,⟨(R u43 Z2223 43),(R (R Z5813 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,Z6733,Z2872,Z2872⟩⟩,⟨⟨Z941,(R (R Z4618 u63 63) u127 127),(R Z7656 u94 94),Z941⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5360 u84 84),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),(R Z6853 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3488,(R (R Z7001 u70 70) u94 94),Z159⟩,⟨Z1151,(R Z4866 u72 72),Z1151,Z1151⟩,⟨Z1890,(R Z5537 u87 87),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3680,(R Z7261 u94 94),Z406⟩,⟨(R u90 Z1336 90),Z4999,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2065,(R (R Z5742 u63 63) u127 127),Z2065,Z2065⟩,⟨Z2775,Z6564,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4108,Z7541,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5270,Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R (R Z5837 u63 63) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),Z6781,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z995,(R (R Z4708 u63 63) u127 127),(R Z7688 u94 94),Z995⟩,⟨(R u80 Z1668 80),(R Z5380 u84 84),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6064 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3169 64),(R Z6887 u70 70),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3282 64),(R Z6936 u70 70),(R u65 Z26 65)⟩,⟨Z1064,(R Z4774 u72 72),(R Z7774 u94 94),Z1064⟩,⟨Z1775,(R Z5409 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3545,Z7087,(R u65 Z232 65)⟩,⟨Z1201,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1201,Z1201⟩,⟨Z1970,(R Z5579 u87 87),Z1970,Z1970⟩,⟨Z2671,Z6434,Z2671,Z2671⟩⟩,⟨⟨(R u90 Z501 90),Z3761,Z7428,(R u90 Z501 90)⟩,⟨Z1382,(R (R Z5041 u63 63) u127 127),Z1382,Z1382⟩,⟨(R Z2099 u72 72),Z5770,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6632,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4368 u63 63) u127 127),Z7590,(R u80 (R u78 Z804 78) 80)⟩,⟨Z1523,Z5304,Z1523,Z1523⟩,⟨(R u107 Z2276 107),Z5869,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),Z6812,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R Z6960 u70 70),(R u1 Z44 1)⟩,⟨Z1100,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z7798,Z1100⟩,⟨Z1849,(R (R Z5453 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z6200 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3585,(R Z7137 u94 94),Z302⟩,⟨Z1218,Z4930,Z1218,Z1218⟩,⟨Z2021,Z5672,Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6474,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z3820,(R Z7459 u94 94),Z565⟩,⟨Z1409,(R Z5198 u84 84),Z1409,Z1409⟩,⟨Z2178,Z5789,Z2178,Z2178⟩,⟨(R u64 Z2851 64),(R Z6716 u70 70),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4568,Z7639,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R (R Z5331 u84 84) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z5986,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3063 64),(R Z6839 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R Z6977 u70 70),(R u65 Z118 65)⟩,⟨Z1122,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1122,Z1122⟩,⟨Z1878,Z5500,Z1878,Z1878⟩,⟨Z2575,Z6352,Z2575,Z2575⟩⟩,⟨⟨Z359,Z3637,Z7215,Z359⟩,⟨(R Z1275 u26 26),Z4960,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2053,Z5714,Z2053,Z2053⟩,⟨Z2759,(R Z6534 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u80 Z609 80),(R Z3990 u72 72),Z7523,(R u80 Z609 80)⟩,⟨(R Z1439 u26 26),(R Z5233 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2227 107),Z5819,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2879,(R Z6739 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z962,Z4636,Z7664,Z962⟩,⟨(R u64 Z1629 64),(R Z5367 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2358 109),(R Z6030 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3104 u128 128),Z6858,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3495,(R (R Z7005 u70 70) u94 94),Z164⟩,⟨Z1155,(R Z4870 u72 72),Z1155,Z1155⟩,⟨(R u109 Z1925 109),(R Z5544 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2642,Z6392,Z2642,Z2642⟩⟩,⟨⟨Z429,Z3688,(R Z7402 u94 94),Z429⟩,⟨(R u90 Z1343 90),Z5007,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2069,(R (R Z5746 u63 63) u127 127),Z2069,Z2069⟩,⟨Z2779,(R Z6576 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4216,Z7562,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1473,Z5277,Z1473,Z1473⟩,⟨(R u43 Z2244 43),(R (R Z5851 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,Z6786,Z2942,Z2942⟩⟩,⟨⟨Z999,(R (R Z4720 u63 63) u127 127),(R Z7734 u94 94),Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5384 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6074 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3176,(R (R Z6892 u70 70) u94 94),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3207 u94 94) u128 128),(R Z6905 u70 70),(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4728 u63 63) u127 127),(R Z7739 u94 94),Z1004⟩,⟨Z1746,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1746,Z1746⟩,⟨(R u49 Z2491 49),(R Z6088 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3503,(R Z7018 u70 70),(R (R Z188 u72 72) u84 84)⟩,⟨Z1160,(R Z4876 u72 72),Z1160,Z1160⟩,⟨Z1950,(R Z5559 u87 87),Z1950,Z1950⟩,⟨Z2650,Z6406,Z2650,Z2650⟩⟩,⟨⟨Z459,Z3712,Z7411,Z459⟩,⟨(R (R u90 Z1354 90) u94 94),Z5016,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2077,(R (R Z5752 u63 63) u127 127),Z2077,Z2077⟩,⟨Z2784,(R Z6586 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R Z746 u16 16),Z4246,Z7571,(R Z746 u16 16)⟩,⟨Z1504,Z5287,Z1504,Z1504⟩,⟨(R u43 Z2249 43),Z5858,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u26 26),Z6796,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R Z6941 u70 70),(R u65 Z32 65)⟩,⟨Z1077,(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z7782 u94 94),Z1077⟩,⟨Z1782,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6152,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z250,Z3553,Z7101,Z250⟩,⟨Z1206,(R Z4898 u72 72),Z1206,Z1206⟩,⟨Z1986,(R Z5584 u87 87),Z1986,Z1986⟩,⟨(R Z2679 u84 84),Z6450,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u43 Z521 43),Z3794,Z7445,(R u43 Z521 43)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5778 u63 63) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4512 u63 63) u127 127),(R Z7600 u94 94),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5309 u63 63) u127 127),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z5915,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R Z6820 u94 94),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R Z6965 u70 70),(R u65 Z69 65)⟩,⟨Z1105,(R (R (R Z4812 u63 63) u72 72) u127 127),Z7812,Z1105⟩,⟨Z1859,Z5476,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6302,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z3601,(R Z7142 u94 94),Z320⟩,⟨Z1223,(R Z4940 u84 84),Z1223,Z1223⟩,⟨Z2038,(R (R Z5692 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z6486,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3843,Z7481,(R Z588 u16 16)⟩,⟨Z1418,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1418,Z1418⟩,⟨Z2204,Z5798,Z2204,Z2204⟩,⟨(R u64 Z2857 64),(R (R Z6722 u70 70) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z906,(R (R Z4586 u63 63) u127 127),Z7647,Z906⟩,⟨Z1601,(R (R Z5336 u84 84) u87 87),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6000,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,Z6844,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,(R (R Z6992 u70 70) u94 94),(R u65 Z130 65)⟩,⟨(R Z1143 u94 94),(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1883,(R (R Z5508 u63 63) u127 127),Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6364,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z369,Z3654,(R Z7229 u94 94),Z369⟩,⟨(R u90 Z1283 90),(R Z4972 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2058,Z5729,Z2058,Z2058⟩,⟨Z2768,Z6550,Z2768,Z2768⟩⟩,⟨⟨(R u45 Z631 45),(R Z4036 u72 72),(R Z7532 u94 94),(R u45 Z631 45)⟩,⟨Z1446,Z5256,Z1446,Z1446⟩,⟨(R u107 Z2233 107),Z5830,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,Z6746,Z2889,Z2889⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4672 u63 63) u127 127),Z7674,(R Z986 u84 84)⟩,⟨(R u64 Z1638 64),(R Z5373 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 Z2363 109),(R Z6048 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3137 109),Z6869,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3275 64),(R Z6909 u70 70),(R u65 Z19 65)⟩,⟨Z1008,(R Z4740 u72 72),Z7750,Z1008⟩,⟨Z1756,(R Z5395 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6112,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3517,(R Z7032 u70 70),(R (R Z192 u72 72) u84 84)⟩,⟨Z1164,(R (R (R Z4882 u63 63) u72 72) u127 127),Z1164,Z1164⟩,⟨Z1961,(R Z5568 u87 87),Z1961,Z1961⟩,⟨Z2654,(R Z6416 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R Z481 u14 14),Z3735,Z7416,(R Z481 u14 14)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5024,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨Z2794,(R Z6594 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z750,(R Z4300 u84 84),Z7575,Z750⟩,⟨Z1510,Z5295,Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2976 90),Z6801,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R Z6946 u70 70),(R u1 Z37 1)⟩,⟨Z1093,(R (R Z4791 u72 72) u84 84),(R Z7787 u94 94),Z1093⟩,⟨(R u107 Z1815 107),(R Z5419 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6160,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3561,Z7110,(R Z268 u14 14)⟩,⟨Z1211,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1211,Z1211⟩,⟨(R Z1993 u70 70),Z5655,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6458 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3800,Z7451,(R u107 Z542 107)⟩,⟨Z1393,Z5051,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5782 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,Z6682,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4534,Z7605,(R u80 (R Z828 u72 72) 80)⟩,⟨Z1573,(R (R Z5313 u84 84) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z5972,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3028 107),Z6824,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,(R Z6969 u70 70),(R u1 Z89 1)⟩,⟨Z1109,(R (R Z4818 u72 72) u87 87),Z1109,Z1109⟩,⟨Z1867,(R (R Z5487 u63 63) u127 127),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6316 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3612,Z7149,(R (R Z349 u72 72) u87 87)⟩,⟨Z1242,(R Z4946 u84 84),Z1242,Z1242⟩,⟨Z2046,Z5705,Z2046,Z2046⟩,⟨Z2749,(R Z6498 u94 94),Z2749,Z2749⟩⟩,⟨⟨(R u80 Z596 80),Z3854,(R Z7503 u94 94),(R u80 Z596 80)⟩,⟨Z1422,Z5219,Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z5809,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z6727 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u90 Z927 90),Z4596,(R Z7653 u94 94),(R u90 Z927 90)⟩,⟨(R Z1621 u127 127),(R Z5352 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2331 45),Z6007,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3094,(R Z6850 u94 94),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z148,Z3463,(R Z6997 u70 70),Z148⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4863 u72 72),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1887,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6374,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3672,Z7253,(R Z377 u16 16)⟩,⟨Z1293,Z4992,Z1293,Z1293⟩,⟨Z2062,(R (R Z5737 u63 63) u127 127),Z2062,Z2062⟩,⟨Z2772,Z6558,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7536 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1455 90),Z5265,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2237 107),(R (R Z5834 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2893,Z6759,Z2893,Z2893⟩⟩,⟨⟨Z992,Z4696,Z7680,Z992⟩,⟨Z1656,(R Z5377 u84 84),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6056 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3151 109),Z6876,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3279 64),(R Z6932 u70 70),(R u65 Z23 65)⟩,⟨Z1042,(R Z4749 u72 72),(R Z7771 u94 94),Z1042⟩,⟨Z1771,(R Z5405 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,Z7078,(R u1 Z200 1)⟩,⟨Z1168,(R Z4887 u72 72),Z1168,Z1168⟩,⟨Z1966,(R Z5573 u87 87),Z1966,Z1966⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z492 78),Z3758,Z7420,(R u78 Z492 78)⟩,⟨Z1365,Z5034,Z1365,Z1365⟩,⟨Z2092,Z5765,Z2092,Z2092⟩,⟨Z2816,Z6620,Z2816,Z2816⟩⟩,⟨⟨Z764,Z4350,Z7584,Z764⟩,⟨(R Z1516 u94 94),Z5300,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),Z5866,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,Z6808,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z6951 u70 70),(R u1 Z41 1)⟩,⟨Z1097,(R (R Z4795 u72 72) u84 84),(R Z7792 u94 94),Z1097⟩,⟨(R u107 Z1828 107),(R (R (R Z5430 u63 63) u87 87) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6188,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3581,(R Z7128 u94 94),(R Z272 u14 14)⟩,⟨Z1215,Z4926,Z1215,Z1215⟩,⟨Z2006,Z5667,Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z6469,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R Z7456 u94 94),(R u107 Z557 107)⟩,⟨Z1400,(R (R Z5055 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2175,Z5786,Z2175,Z2175⟩,⟨(R u64 Z2848 64),Z6694,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4552 u63 63) u127 127),Z7628,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R Z5323 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z5980,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3045 107),Z6832,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3403,(R Z6974 u70 70),(R u65 Z115 65)⟩,⟨Z1113,(R (R Z4824 u72 72) u87 87),Z1113,Z1113⟩,⟨Z1875,Z5496,Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6336,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3620,Z7167,Z354⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z4950 u84 84),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2050,Z5709,Z2050,Z2050⟩,⟨Z2756,Z6518,Z2756,Z2756⟩⟩,⟨⟨(R u80 Z603 80),Z3875,Z7508,(R u80 Z603 80)⟩,⟨Z1432,(R Z5230 u87 87),Z1432,Z1432⟩,⟨(R u43 Z2224 43),Z5814,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,Z6735,Z2873,Z2873⟩⟩,⟨⟨Z958,(R (R Z4620 u63 63) u127 127),(R Z7657 u94 94),Z958⟩,⟨Z1625,(R Z5361 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u128 128),(R Z6854 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3489,(R (R Z7002 u70 70) u94 94),Z160⟩,⟨Z1152,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R Z5538 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6384,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3682,Z7398,(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),Z5000,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,Z5743,Z2066,Z2066⟩,⟨Z2776,(R Z6570 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4118 u63 63) u127 127),Z7542,(R u109 Z660 109)⟩,⟨Z1467,Z5271,Z1467,Z1467⟩,⟨(R u107 Z2241 107),(R (R Z5842 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),Z6783,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z996,Z4712,(R Z7701 u94 94),Z996⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R (R Z5381 u63 63) u84 84) u127 127),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6066 u70 70) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u64 Z3171 64),(R Z6888 u70 70),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3283 64),(R (R Z6937 u70 70) u94 94),(R u65 Z27 65)⟩,⟨Z1065,(R Z4775 u72 72),(R Z7776 u94 94),Z1065⟩,⟨Z1778,(R Z5410 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6134 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7091,(R u65 Z233 65)⟩,⟨Z1202,(R Z4894 u72 72),Z1202,Z1202⟩,⟨Z1972,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1972,Z1972⟩,⟨Z2675,Z6436,Z2675,Z2675⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3764,Z7429,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨(R Z2100 u72 72),(R (R Z5773 u63 63) u127 127),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2836 u87 87),Z6634,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4379 u87 87),Z7592,(R u80 (R u78 Z806 78) 80)⟩,⟨Z1528,Z5305,Z1528,Z1528⟩,⟨(R u107 Z2277 107),(R (R Z5870 u63 63) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2988 90),Z6813,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z6961 u70 70),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z4799 u72 72) u87 87),Z7803,Z1101⟩,⟨Z1850,Z5461,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,Z3586,(R Z7138 u94 94),Z305⟩,⟨Z1219,Z4932,Z1219,Z1219⟩,⟨Z2022,Z5678,Z2022,Z2022⟩,⟨(R u113 Z2718 113),Z6476,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z573,Z3823,Z7463,Z573⟩,⟨Z1410,(R Z5199 u84 84),Z1410,Z1410⟩,⟨Z2197,Z5791,Z2197,Z2197⟩,⟨Z2852,(R Z6718 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4570,(R Z7643 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,(R (R Z5332 u84 84) u87 87),Z1586,Z1586⟩,⟨(R u109 Z2322 109),Z5990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3065 64),Z6840,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,(R Z6978 u70 70),(R u65 Z125 65)⟩,⟨Z1125,(R Z4850 u72 72),Z1125,Z1125⟩,⟨Z1879,(R (R Z5502 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6354,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3639,Z7216,Z360⟩,⟨(R Z1276 u26 26),Z4961,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,Z5715,Z2054,Z2054⟩,⟨Z2760,(R Z6536 u94 94),Z2760,Z2760⟩⟩,⟨⟨(R u80 Z610 80),(R Z3992 u72 72),Z7525,(R u80 Z610 80)⟩,⟨(R u90 Z1440 90),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2228 107),Z5821,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,Z6740,Z2882,Z2882⟩⟩,⟨⟨Z982,Z4640,Z7667,Z982⟩,⟨Z1630,(R Z5368 u84 84),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6032 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3105,Z6859,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z165,Z3496,(R (R Z7006 u70 70) u94 94),Z165⟩,⟨Z1156,(R Z4871 u72 72),Z1156,Z1156⟩,⟨(R u109 Z1930 109),(R Z5545 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z6394,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3690,Z7403,(R u65 Z434 65)⟩,⟨(R u90 Z1347 90),Z5009,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2072,Z5747,Z2072,Z2072⟩,⟨Z2780,(R Z6578 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4220,Z7567,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1474,Z5280,Z1474,Z1474⟩,⟨(R u43 Z2245 43),(R (R Z5852 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,Z6787,Z2946,Z2946⟩⟩,⟨⟨Z1000,Z4721,(R Z7735 u94 94),Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2476 80),(R Z6078 u70 70),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3189,(R Z6893 u70 70),Z3189,Z3189⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3208 u94 94) u128 128),(R Z6906 u70 70),(R u1 Z9 1)⟩,⟨Z1005,(R (R Z4730 u63 63) u127 127),Z7741,Z1005⟩,⟨Z1748,(R Z5392 u84 84),Z1748,Z1748⟩,⟨(R u49 Z2492 49),(R Z6092 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3505,(R Z7023 u70 70),(R Z189 u72 72)⟩,⟨Z1161,(R Z4878 u72 72),Z1161,Z1161⟩,⟨Z1955,(R Z5561 u87 87),Z1955,Z1955⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨Z463,Z3715,Z7413,Z463⟩,⟨(R (R u90 Z1355 90) u94 94),Z5018,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2078,Z5753,Z2078,Z2078⟩,⟨Z2785,(R Z6588 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z747 u16 16),Z4248,Z7572,(R Z747 u16 16)⟩,⟨Z1505,Z5289,Z1505,Z1505⟩,⟨(R u43 Z2250 43),(R (R Z5859 u63 63) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),(R Z6797 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R Z6942 u70 70),(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z4785 u72 72) u84 84) u87 87),(R Z7783 u94 94),(R Z1089 u87 87)⟩,⟨Z1784,(R Z5415 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6154,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z251,Z3555,Z7102,Z251⟩,⟨Z1207,(R Z4899 u72 72),Z1207,Z1207⟩,⟨Z1990,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1990,Z1990⟩,⟨(R Z2680 u84 84),Z6452,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3795,Z7447,(R u43 Z522 43)⟩,⟨Z1390,Z5048,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5779,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z6674,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4520,(R Z7601 u94 94),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5310,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),(R Z5954 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z6821,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R Z6966 u70 70),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z4815 u72 72) u87 87),Z7813,Z1106⟩,⟨Z1862,(R (R Z5480 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6304,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z323,Z3602,(R Z7143 u94 94),Z323⟩,⟨Z1224,(R Z4941 u84 84),Z1224,Z1224⟩,⟨Z2041,Z5700,Z2041,Z2041⟩,⟨Z2731,Z6488,Z2731,Z2731⟩⟩,⟨⟨Z589,Z3845,(R Z7492 u94 94),Z589⟩,⟨Z1419,(R Z5208 u87 87),Z1419,Z1419⟩,⟨Z2205,(R (R Z5801 u63 63) u127 127),Z2205,Z2205⟩,⟨(R u64 Z2858 64),(R Z6723 u70 70),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4587 u63 63) u127 127),Z7648,(R Z907 u26 26)⟩,⟨Z1604,(R (R Z5337 u84 84) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6002,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3087,Z6846,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z139,Z3439,(R Z6993 u70 70),Z139⟩,⟨(R Z1144 u70 70),(R Z4859 u72 72),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1884,(R Z5521 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z6366 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z3656,Z7232,Z372⟩,⟨(R u90 Z1284 90),(R Z4977 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2059,Z5730,Z2059,Z2059⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨(R u45 Z633 45),(R Z4040 u72 72),(R Z7533 u94 94),(R u45 Z633 45)⟩,⟨Z1449,(R (R Z5257 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u107 Z2234 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2890 u128 128),Z6751,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4680,Z7676,(R Z988 u87 87)⟩,⟨(R u64 Z1640 64),(R Z5374 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6050 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3139 109),Z6870,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),(R Z6912 u70 70),(R u65 Z20 65)⟩,⟨Z1009,(R Z4743 u72 72),Z7764,Z1009⟩,⟨Z1768,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6116,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3519,Z7069,(R (R Z193 u72 72) u84 84)⟩,⟨Z1165,(R Z4884 u72 72),Z1165,Z1165⟩,⟨Z1962,(R Z5569 u87 87),Z1962,Z1962⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3737,Z7417,(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,Z5027,Z1360,Z1360⟩,⟨Z2086,(R (R Z5760 u63 63) u127 127),Z2086,Z2086⟩,⟨Z2797,(R Z6596 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z752 80),(R (R (R Z4310 u63 63) u84 84) u127 127),Z7576,(R u80 Z752 80)⟩,⟨(R Z1513 u94 94),Z5296,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z5863,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,Z6802,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,(R Z6947 u70 70),(R u1 Z38 1)⟩,⟨(R Z1094 u87 87),(R (R Z4792 u72 72) u84 84),(R Z7788 u94 94),(R Z1094 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5420 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6164,Z2522,Z2522⟩⟩,⟨⟨(R Z269 u14 14),Z3572,Z7112,(R Z269 u14 14)⟩,⟨Z1212,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1212,Z1212⟩,⟨(R Z1994 u70 70),Z5661,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2694 49),(R Z6460 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3810,(R Z7453 u94 94),(R u107 Z547 107)⟩,⟨Z1394,Z5052,Z1394,Z1394⟩,⟨Z2155,Z5783,Z2155,Z2155⟩,⟨(R u64 Z2845 64),Z6684,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4549 u63 63) u127 127),Z7606,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,(R Z5316 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),Z6825,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3394,(R Z6971 u70 70),(R u1 Z91 1)⟩,⟨Z1110,(R (R Z4821 u72 72) u87 87),Z1110,Z1110⟩,⟨Z1869,Z5491,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z6320,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3613,Z7152,(R (R Z350 u72 72) u87 87)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z4947 u84 84),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2047,(R (R Z5706 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2750,Z6504,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z597 80),Z3861,Z7504,(R u80 Z597 80)⟩,⟨Z1423,(R (R Z5221 u63 63) u127 127),Z1423,Z1423⟩,⟨(R u43 Z2216 43),(R (R Z5810 u63 63) u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2869,(R Z6728 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z932 u84 84),Z4608,(R Z7654 u94 94),(R Z932 u84 84)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5353 u84 84),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3098,(R Z6851 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z152,Z3464,(R Z6998 u70 70),Z152⟩,⟨Z1149,(R Z4864 u72 72),Z1149,Z1149⟩,⟨Z1888,(R Z5532 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6376,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3675,(R Z7257 u94 94),(R Z378 u16 16)⟩,⟨Z1306,Z4993,Z1306,Z1306⟩,⟨Z2063,Z5739,Z2063,Z2063⟩,⟨Z2773,Z6560,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4084,(R Z7537 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1458,Z5266,Z1458,Z1458⟩,⟨(R u107 Z2238 107),Z5835,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z6779,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z993,Z4700,Z7682,Z993⟩,⟨(R u80 Z1657 80),(R Z5378 u84 84),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6058 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3153 u127 127),Z6879,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3280 64),(R Z6933 u70 70),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z4750 u63 63) u72 72) u127 127),(R Z7772 u94 94),Z1044⟩,⟨Z1772,(R Z5406 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6124,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3525,Z7082,(R u1 Z206 1)⟩,⟨Z1169,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1169,Z1169⟩,⟨Z1967,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1967,Z1967⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3759,Z7424,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1371,(R (R Z5035 u63 63) u127 127),Z1371,Z1371⟩,⟨(R Z2097 u72 72),Z5766,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2819,Z6624,Z2819,Z2819⟩⟩,⟨⟨Z767,Z4352,(R Z7588 u94 94),Z767⟩,⟨(R Z1517 u94 94),Z5301,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2274 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,(R Z6809 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R Z6956 u70 70),(R u1 Z42 1)⟩,⟨Z1098,(R (R Z4796 u72 72) u84 84),(R Z7794 u94 94),Z1098⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6196,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3582,Z7129,(R Z273 u14 14)⟩,⟨Z1216,Z4927,Z1216,Z1216⟩,⟨Z2018,Z5669,Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z6470,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R Z7457 u94 94),(R u107 Z558 107)⟩,⟨Z1407,(R (R Z5056 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2176,(R (R Z5787 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u64 Z2849 64),Z6696,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R Z7634 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1580,Z1580⟩,⟨(R u109 Z2319 109),Z5982,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u127 127),Z6833,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R Z6975 u70 70),(R u65 Z116 65)⟩,⟨Z1114,(R (R (R (R Z4825 u63 63) u72 72) u87 87) u127 127),Z1114,Z1114⟩,⟨Z1876,(R (R Z5498 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6340,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3633,Z7168,Z356⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4951 u63 63) u84 84) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2051,Z5710,Z2051,Z2051⟩,⟨Z2757,Z6522,Z2757,Z2757⟩⟩,⟨⟨Z605,Z3881,(R Z7513 u94 94),Z605⟩,⟨Z1433,(R Z5231 u87 87),Z1433,Z1433⟩,⟨(R u43 Z2225 43),(R (R Z5815 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,Z6736,Z2876,Z2876⟩⟩,⟨⟨Z959,Z4624,(R Z7658 u94 94),Z959⟩,⟨Z1626,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1626,Z1626⟩,⟨(R u109 Z2356 109),Z6020,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3102,Z6856,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R (R Z7003 u70 70) u94 94),Z161⟩,⟨Z1153,(R Z4868 u72 72),Z1153,Z1153⟩,⟨(R u109 Z1918 109),(R Z5540 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,Z6386,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z420 1),Z3683,Z7399,(R u1 Z420 1)⟩,⟨(R u90 Z1341 90),(R (R Z5001 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2067,Z5744,Z2067,Z2067⟩,⟨Z2777,(R Z6572 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4120 u63 63) u127 127),Z7552,(R u109 Z663 109)⟩,⟨Z1468,Z5274,Z1468,Z1468⟩,⟨Z2242,(R (R Z5846 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z6784 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z997,Z4716,Z7708,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5382 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R (R Z6068 u70 70) u94 94),Z2435,Z2435⟩,⟨(R u64 Z3173 64),(R Z6889 u70 70),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3284 64),(R Z6938 u70 70),(R u65 Z28 65)⟩,⟨Z1067,(R Z4779 u72 72),(R Z7777 u94 94),Z1067⟩,⟨Z1779,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6136 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,Z7095,(R u65 Z237 65)⟩,⟨Z1203,(R Z4895 u72 72),Z1203,Z1203⟩,⟨Z1975,(R Z5581 u87 87),Z1975,Z1975⟩,⟨(R Z2676 u84 84),Z6438,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3765,Z7430,(R u78 Z503 78)⟩,⟨Z1385,Z5044,Z1385,Z1385⟩,⟨(R Z2101 u72 72),Z5774,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6638,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z7597 u94 94),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1534,(R (R Z5306 u63 63) u127 127),Z1534,Z1534⟩,⟨(R u107 Z2278 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2989,Z6814,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R (R Z6962 u70 70) u94 94),(R u65 Z63 65)⟩,⟨Z1102,(R Z4808 u72 72),Z7805,Z1102⟩,⟨Z1853,(R (R Z5463 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6296,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3587,(R Z7139 u94 94),Z308⟩,⟨Z1220,Z4935,Z1220,Z1220⟩,⟨Z2026,(R (R Z5679 u63 63) u127 127),Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z6478,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,Z3825,Z7464,Z579⟩,⟨Z1411,(R Z5201 u84 84),Z1411,Z1411⟩,⟨Z2201,Z5792,Z2201,Z2201⟩,⟨Z2853,(R Z6719 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z883,Z4572,Z7644,Z883⟩,⟨Z1589,(R (R Z5333 u84 84) u87 87),Z1589,Z1589⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,Z6841,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,(R Z6979 u70 70),(R u65 Z126 65)⟩,⟨Z1128,(R Z4854 u72 72),Z1128,Z1128⟩,⟨Z1880,Z5504,Z1880,Z1880⟩,⟨(R u49 Z2577 49),Z6356,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z363,Z3641,(R Z7218 u94 94),Z363⟩,⟨(R Z1278 u26 26),Z4963,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,(R (R Z5716 u63 63) u127 127),Z2055,Z2055⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨Z611,(R Z4012 u72 72),Z7526,Z611⟩,⟨(R u90 Z1442 90),Z5248,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2229 107),(R (R Z5822 u63 63) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,Z6741,Z2885,Z2885⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4646 u63 63) u127 127),Z7668,(R (R Z983 u84 84) u87 87)⟩,⟨(R u64 Z1632 64),(R Z5370 u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 Z2360 109),(R Z6042 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),Z6860,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z166,Z3498,(R (R Z7007 u70 70) u94 94),Z166⟩,⟨Z1157,(R Z4872 u72 72),Z1157,Z1157⟩,⟨(R u109 Z1931 109),(R Z5547 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,Z6396,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3694,Z7405,(R u65 Z440 65)⟩,⟨(R u90 Z1348 90),Z5010,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2074,(R (R Z5749 u63 63) u127 127),Z2074,Z2074⟩,⟨Z2781,(R Z6580 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4224,Z7568,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1475,Z5281,Z1475,Z1475⟩,⟨(R u43 Z2246 43),Z5854,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2958,Z6788,Z2958,Z2958⟩⟩,⟨⟨Z1001,Z4723,(R Z7736 u94 94),Z1001⟩,⟨Z1731,(R Z5386 u84 84),Z1731,Z1731⟩,⟨(R u80 Z2479 80),(R Z6082 u70 70),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3201,(R Z6897 u70 70),Z3201,Z3201⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39373 ok39373)
