import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s16956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527172388865490616350) (lf 57349) (lf 57349)) (node (lf 64325524299827) (lf 6789203534629336137736) (lf 64325524299827) (lf 64325524299827)) (lf 7315742763) (lf 107213927465004)) (node (node (lf 909820593553129611) (lf 918828887084367916) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35738222026797) (lf 7010591491709087449108) (lf 35738222026797) (lf 35738222026797)) (lf 14020088513050675347548) (lf 13087244400)) (node (node (lf 3959676955) (lf 837769594571014198) (lf 3959676955) (lf 3959676955)) (node (lf 1663051) (lf 9002839868166017318962) (lf 1663051) (lf 1663051)) (lf 3522881) (lf 102264245583930)) (node (node (lf 15637749927) (lf 116556688949312) (lf 15637749927) (lf 15637749927)) (lf 1007691) (lf 3473791) (lf 927825091357048856))) (node (node (node (lf 7158066364012550996100) (lf 86869875228702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638441930791) (lf 747687700647411724) (lf 34638441930791) (lf 34638441930791)) (lf 130307497500845) (lf 878304194132918326)) (node (node (lf 13892837519) (lf 927836089560449068) (lf 13892837519) (lf 13892837519)) (node (lf 69823350956087) (lf 7010528450110397169700) (lf 69823350956087) (lf 69823350956087)) (lf 3211529) (lf 83572548419608)) (node (node (lf 4228112407) (lf 918834387863830582) (lf 4228112407) (lf 4228112407)) (node (lf 12322848423038629232654) (lf 9003074058645175894072) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3359055) (lf 109960827486280)) (node (node (lf 12550758539) (lf 954875279644983372) (lf 12550758539) (lf 12550758539)) (lf 778271) (lf 107214867136570) (lf 927825094444171288))) (node (node (node (lf 9597689991) (lf 954855485616848936) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558581) (lf 1062947375842476044) (lf 35737953558581) (lf 35737953558581)) (lf 16577880243) (lf 927848738104918074)) (node (node (lf 14295441557) (lf 900822184887795764) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 8560145024297365651492) (lf 1614019) (lf 1614019)) (lf 3211553) (lf 92368640933928)) (node (node (lf 1400995) (lf 102262098100282) (lf 1400995) (lf 1400995)) (node (lf 113263389507728) (lf 9003056047545201262654) (lf 113263389507728) (lf 113263389507728)) (lf 3490139) (lf 7600770210677578252312)) (node (node (lf 12684992677) (lf 950363985986175012) (lf 12684992677) (lf 12684992677)) (lf 8929278100447367282850) (lf 107212585271320) (lf 7600833264370896437278))) (node (node (node (lf 92919001325701) (lf 92367433465896) (lf 92919001325701) (lf 92919001325701)) (node (lf 94902964506261946789871642) (lf 6936723447322287325198) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16577880247) (lf 13087260736)) (node (node (lf 1253401) (lf 954875276826345524) (lf 1253401) (lf 1253401)) (node (lf 5302198343) (lf 8781695105466144456742) (lf 5302198343) (lf 5302198343)) (lf 3391797) (lf 109960827043892)) (node (node (lf 100616656707719) (lf 927851479636181056) (lf 100616656707719) (lf 100616656707719)) (lf 974919) (lf 3277173) (lf 927825091356950552)) (node (node (lf 1417361) (lf 1062924286097981448) (lf 1417361) (lf 1417361)) (lf 15369543845) (lf 927848736225869854) (lf 7822239229252087496734)))) (node (node (node (node (lf 1138821) (lf 900806795349000222) (lf 1138821) (lf 1138821)) (node (lf 33538930286629) (lf 7010609499510527197192) (lf 33538930286629) (lf 33538930286629)) (lf 15906726091) (lf 109962102112308)) (node (node (lf 1207006484530044932) (lf 94566322012204) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 68723570860077) (lf 7231970434992514236436) (lf 68723570860077) (lf 68723570860077)) (lf 14020088509751603462204) (lf 756688309945958424)) (node (node (lf 1269899) (lf 927841584031465526) (lf 1269899) (lf 1269899)) (node (lf 13893197963) (lf 8560145031993947045938) (lf 13893197963) (lf 13893197963)) (lf 3260741) (lf 102264245977146)) (node (node (lf 15637749925) (lf 7822338331533634011208) (lf 15637749925) (lf 15637749925)) (lf 1728715) (lf 83572547674136) (lf 83571339952152))) (node (node (node (lf 2483134469) (lf 7379472340983537303592) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 846766893925957644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 130307833036972) (lf 927841589735833654)) (node (node (lf 1187983) (lf 954857687458938924) (lf 1187983) (lf 1187983)) (node (lf 69823216705567) (lf 6936777502612443775012) (lf 69823216705567) (lf 69823216705567)) (lf 3195149) (lf 819742003264143390)) (node (node (lf 104464276209814) (lf 927841587118587958) (lf 104464276209814) (lf 104464276209814)) (node (lf 16040714443) (lf 8781505966376422457404) (lf 16040714443) (lf 16040714443)) (lf 3375445) (lf 954876380364570702)) (node (node (lf 24741897609229) (lf 954876379022393422) (lf 24741897609229) (lf 24741897609229)) (lf 1925349) (lf 13087408240) (lf 83571206127640))) (node (node (node (lf 13356032135) (lf 7822239234749645635624) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558553) (lf 1044936275599491084) (lf 35737953558553) (lf 35737953558553)) (lf 68727329415221) (lf 107214866989114)) (node (node (lf 2080579607) (lf 102262903357492) (lf 2080579607) (lf 2080579607)) (node (lf 46734412161093) (lf 8707908128071660404772) (lf 46734412161093) (lf 46734412161093)) (lf 3309861) (lf 94567664091180)) (node (node (lf 88255274378863047984037892) (lf 900822188511789114) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1990867) (lf 3228003) (lf 756688303771942936)) (node (node (lf 1564843) (lf 950363987328352312) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 107212585287704) (lf 774706005782396958))) (node (node (node (lf 6198790635083801870468) (lf 94565516607532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105016045559979) (lf 8560117990604973473806) (lf 105016045559979) (lf 105016045559979)) (lf 2007273) (lf 954875284275494988)) (node (node (lf 3825410057) (lf 113257214492724) (lf 3825410057) (lf 3825410057)) (node (lf 8486430125394151096454) (lf 7231952432688632627242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3408183) (lf 9664593972)) (node (node (lf 31338833174565) (lf 109959619084352) (lf 31338833174565) (lf 31338833174565)) (lf 1728663) (lf 3219847) (lf 819738699360550936)) (node (node (lf 1466419) (lf 8707529810309797806088) (lf 1466419) (lf 1466419)) (lf 7449927719) (lf 89620801880094) (lf 837756396404949022)))) (node (node (node (node (lf 1138823) (lf 918821193724297246) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 8560145008904202862600) (lf 64325255864357) (lf 64325255864357)) (lf 16846250155) (lf 113262784528436)) (node (node (lf 87420906365067) (lf 900814490990870572) (lf 87420906365067) (lf 87420906365067)) (node (lf 68723570810925) (lf 8781505944386189901844) (lf 68723570810925) (lf 68723570810925)) (lf 14093884494345342271550) (lf 837753103238774808)) (node (node (lf 12550660251) (lf 100064014368822) (lf 12550660251) (lf 12550660251)) (node (lf 12249124504285601153092) (lf 8560136028093227171896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3424585) (lf 112159850332224)) (node (node (lf 15637881001) (lf 954873080621727816) (lf 15637881001) (lf 15637881001)) (lf 1663131) (lf 89620802043934) (lf 900803496679899160))) (node (node (node (lf 11074084997) (lf 774711503206318120) (lf 11074084997) (lf 11074084997)) (node (lf 135802505322663) (lf 1071946878649925644) (lf 135802505322663) (lf 135802505322663)) (lf 62129856929871) (lf 107214598438966)) (node (node (lf 12013707411) (lf 100059853537332) (lf 12013707411) (lf 12013707411)) (node (lf 12819325087) (lf 6936804524210208047140) (lf 12819325087) (lf 12819325087)) (lf 3211535) (lf 918821195066474526)) (node (node (lf 4362330137) (lf 954863185017077814) (lf 4362330137) (lf 4362330137)) (node (lf 1071970524325265550) (lf 8707908141265799938108) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3490133) (lf 116557897236564)) (node (node (lf 59926403964941) (lf 113258154393678) (lf 59926403964941) (lf 59926403964941)) (lf 1925351) (lf 734173610880778264) (lf 756691602306826270))) (node (node (node (lf 9740061028098481635332) (lf 918826688061112360) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737953443865) (lf 1044938474622779404) (lf 35737953443865) (lf 35737953443865)) (lf 16443547861) (lf 113260637044800)) (node (node (lf 10671562903) (lf 116553870213172) (lf 10671562903) (lf 10671562903)) (node (lf 117111747322053) (lf 6789167522324991524902) (lf 117111747322053) (lf 117111747322053)) (lf 3260711) (lf 918828891647868972)) (node (node (lf 1026915284316102818) (lf 927843786141843514) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 102762089264516544363790356) (lf 3342697) (lf 756688308737998872)) (node (node (lf 1368207) (lf 1062952873400885308) (lf 1368207) (lf 1368207)) (lf 16443580645) (lf 819744752982736926) (lf 918821190502875166))) (node (node (node (lf 7379454317793767399556) (lf 7600878308063751618604) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 138001394393267) (lf 8707709957593427836942) (lf 138001394393267) (lf 138001394393267)) (lf 2056315) (lf 954876383787122766)) (node (node (lf 101715094462601) (lf 116556688949300) (lf 101715094462601) (lf 101715094462601)) (node (lf 12101532535098123534404) (lf 8707709972986590625834) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3359035) (lf 100065222328374)) (node (node (lf 57728185999399) (lf 112158508154944) (lf 57728185999399) (lf 57728185999399)) (lf 135254024700054) (lf 3441021) (lf 819738703521300504)) (node (node (lf 1089971177395601554) (lf 8781388844198808289288) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1908841) (lf 92369916002344) (lf 837756400565698590)))) (node (node (node (node (lf 1335435) (lf 927828393113272350) (lf 1335435) (lf 1335435)) (node (lf 64325524299797) (lf 8781713103371979554824) (lf 64325524299797) (lf 64325524299797)) (lf 68727060930605) (lf 13087244340)) (node (node (lf 113810124955787) (lf 7822338316140471222316) (lf 113810124955787) (lf 113810124955787)) (node (lf 35738356244535) (lf 8781397866791225835556) (lf 35738356244535) (lf 35738356244535)) (lf 3285391) (lf 927825095786348568)) (node (node (lf 1540250) (lf 900819989488533558) (lf 1540250) (lf 1540250)) (node (lf 129756131049668) (lf 8707718987882426777656) (lf 129756131049668) (lf 129756131049668)) (lf 3440973) (lf 9664692288)) (node (node (lf 10994520700901422022666) (lf 7822347340931912024140) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 8389369941) (lf 10939924532) (lf 918817894384107544))) (node (node (node (lf 13221798021) (lf 92363272126504) (lf 13221798021) (lf 13221798021)) (node (lf 9076626847213796245654) (lf 846770192460890124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 202317723713640) (lf 102265520652346)) (node (node (lf 46732801155093) (lf 100063074762804) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592313) (lf 7010609514903689986084) (lf 4362592313) (lf 4362592313)) (lf 3359007) (lf 86871083286558)) (node (node (lf 319523) (lf 900822184887844922) (lf 319523) (lf 319523)) (node (lf 1679561) (lf 9003074060844199149628) (lf 1679561) (lf 1679561)) (lf 3490135) (lf 9664708732)) (node (node (lf 59927477723149) (lf 8456732784) (lf 59927477723149) (lf 59927477723149)) (lf 1925315) (lf 107212584779800) (lf 756691606333358110))) (node (node (node (lf 84122371432583) (lf 92367298756648) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416639129) (lf 1071986461069115404) (lf 12416639129) (lf 12416639129)) (lf 8523800631) (lf 13087146048)) (node (node (lf 12282159251) (lf 109958679560244) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 7231970444888118886438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3195179) (lf 94567664697388)) (node (node (lf 10846928731713944436742) (lf 102262903799866) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 117112082825364) (lf 3441009) (lf 774702707113295896)) (node (node (lf 1958031) (lf 1098994320306765886) (lf 1958031) (lf 1958031)) (lf 15906676933) (lf 89620801388574) (lf 86869874737182))) (node (node (node (lf 10403045515) (lf 819749698637578284) (lf 10403045515) (lf 10403045515)) (node (lf 9224227824150620029082) (lf 7010501419716539875348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846315707) (lf 113262784921678)) (node (node (lf 828746454143238280) (lf 837769590544482358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490495625) (lf 7010591508201761865778) (lf 13490495625) (lf 13490495625)) (lf 3375425) (lf 954863186225037366)) (node (node (lf 57727112224777) (lf 113258019799104) (lf 57727112224777) (lf 57727112224777)) (lf 761931) (lf 3359103) (lf 837753101896597528)) (node (node (lf 31339638579237) (lf 8781397851398063046664) (lf 31339638579237) (lf 31339638579237)) (lf 13282128667113555558440) (lf 918841537910636588) (lf 954849988058808350))))) (node (node (node (node (node (lf 90117) (lf 7600959365160463040542) (lf 90117) (lf 90117)) (node (lf 29140480991253) (lf 6936804508817045258248) (lf 29140480991253) (lf 29140480991253)) (lf 7449960491) (lf 100066497314868)) (node (node (lf 1206988890263601156) (lf 927836086473326636) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 68723839311931) (lf 8707691946493453205524) (lf 68723839311931) (lf 68723839311931)) (lf 14020088513050675347516) (lf 13087260784)) (node (node (lf 3959644171) (lf 837769594705231926) (lf 3959644171) (lf 3959644171)) (node (lf 5302231115) (lf 7010609522600271380530) (lf 5302231115) (lf 5302231115)) (lf 3547567) (lf 918836588229263418)) (node (node (lf 128104447402121) (lf 8322416704) (lf 128104447402121) (lf 128104447402121)) (lf 614427) (lf 3506559) (lf 954846689523925016))) (node (node (node (lf 872488965) (lf 86869875327006) (lf 872488965) (lf 872488965)) (node (lf 34638307680295) (lf 765702099425329164) (lf 34638307680295) (lf 34638307680295)) (lf 130307833233612) (lf 100066497396790)) (node (node (lf 7600770206283894702214) (lf 927836089694666796) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 69823350956063) (lf 8707628904894762926116) (lf 69823350956063) (lf 69823350956063)) (lf 3293449) (lf 756691608480841758)) (node (node (lf 4228112399) (lf 918834387998048310) (lf 4228112399) (lf 4228112399)) (node (lf 12322920488879339945998) (lf 7231979464182001549372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3408207) (lf 954875280852942924)) (node (node (lf 8633913990596238000266) (lf 112158508449868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 876647) (lf 10939924544) (lf 927825094578389016))) (node (node (node (lf 10134560903) (lf 92367298658344) (lf 10134560903) (lf 10134560903)) (node (lf 31339772813353) (lf 846777889042399244) (lf 31339772813353) (lf 31339772813353)) (lf 16846315699) (lf 107214866874426)) (node (node (lf 14295408773) (lf 918836583665713204) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 8707718976887310499876) (lf 1630403) (lf 1630403)) (lf 3178789) (lf 954855489643642920)) (node (node (lf 1466531) (lf 102262903406650) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 8781713133058793504830) (lf 696403) (lf 696403)) (lf 3318163) (lf 711652311524687896)) (node (node (lf 15906349229) (lf 1062965521542905892) (lf 15906349229) (lf 15906349229)) (lf 7315726437) (lf 83571339714584) (lf 7822194193255813709854))) (node (node (node (lf 110511187370117) (lf 819749693805723692) (lf 110511187370117) (lf 110511187370117)) (node (lf 94905178124558541550665770) (lf 8560036925811680657422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2023669) (lf 927851487487967304)) (node (node (lf 1677893641) (lf 112157702848564) (lf 1677893641) (lf 1677893641)) (node (lf 13490512007) (lf 8707664936990316838954) (lf 13490512007) (lf 13490512007)) (lf 3424565) (lf 112159850332212)) (node (node (lf 12282290311) (lf 954873077803057216) (lf 12282290311) (lf 12282290311)) (lf 974871) (lf 3252619) (lf 83570400329752)) (node (node (lf 1384593) (lf 6936615357632695353352) (lf 1384593) (lf 1384593)) (lf 9003074085041038983332) (lf 954870333990141982) (lf 819742001116659742)))) (node (node (node (node (lf 1204357) (lf 7600977379558972555294) (lf 1204357) (lf 1204357)) (node (lf 33538930286613) (lf 7231970428395444469768) (lf 33538930286613) (lf 33538930286613)) (lf 15906726059) (lf 112161125400628)) (node (node (lf 1171471) (lf 94566456229932) (lf 1171471) (lf 1171471)) (node (lf 35738221977645) (lf 8560136008302017871892) (lf 35738221977645) (lf 35738221977645)) (lf 14093884496544902529118) (lf 774702708455473176)) (node (node (lf 1532059) (lf 954863182198341686) (lf 1532059) (lf 1532059)) (node (lf 8634004080183119200394) (lf 9002866889763781591090) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3342661) (lf 102264246075450)) (node (node (lf 101716168319113) (lf 918844283468480584) (lf 101716168319113) (lf 101716168319113)) (lf 2056403) (lf 89620399390744) (lf 7527172385566955733016))) (node (node (node (lf 4630618117) (lf 7527046293573482151976) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 855774093314916364) (lf 101717107859607) (lf 101717107859607)) (lf 130307430383788) (lf 927848737836482614)) (node (node (lf 1187977) (lf 94566322405420) (lf 1187977) (lf 1187977)) (node (lf 69823216672799) (lf 7010564478907416199204) (lf 69823216672799) (lf 69823216672799)) (lf 3244301) (lf 837756401773658142)) (node (node (lf 104464276209806) (lf 927841587252805686) (lf 104464276209806) (lf 104464276209806)) (node (lf 13893197967) (lf 9002866895261339729980) (lf 13893197967) (lf 13893197967)) (lf 3391829) (lf 113259362353230)) (node (node (lf 59926403964965) (lf 954876379156611150) (lf 59926403964965) (lf 59926403964965)) (lf 1990885) (lf 13087408252) (lf 83571340345368))) (node (node (node (lf 7305658333200028598407) (lf 819747498674798632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953542185) (lf 1062950674377408524) (lf 35737953542185) (lf 35737953542185)) (lf 68727329300533) (lf 109964249595968)) (node (node (lf 3691192343) (lf 109955995140148) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 8781695104366632828964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3162407) (lf 819749699845537836)) (node (node (lf 88255274414891845003001860) (lf 918836586887086138) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1728659) (lf 3342691) (lf 6715371531134182948888)) (node (node (lf 1400975) (lf 1062950674377629752) (lf 1400975) (lf 1400975)) (lf 7315693605) (lf 878296495940796446) (lf 819741997224329246))) (node (node (node (lf 7379382255801213173892) (lf 94566321913900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 138001528627387) (lf 8707691943194918322190) (lf 138001528627387) (lf 138001528627387)) (lf 2007225) (lf 112163273179212)) (node (node (lf 84628054252196339615170568) (lf 113258019799092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1646665) (lf 8560118005998136262698) (lf 1646665) (lf 1646665)) (lf 3424567) (lf 9664692276)) (node (node (lf 22542605918217) (lf 927853678659469376) (lf 22542605918217) (lf 22542605918217)) (lf 2023623) (lf 3375485) (lf 7600878297068635340824)) (node (node (lf 32439284441139) (lf 6936714436824497684488) (lf 32439284441139) (lf 32439284441139)) (lf 15638257831) (lf 107212987924510) (lf 7379535385880762466334)))) (node (node (node (node (lf 1204359) (lf 918821193858514974) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 8707745983091911983112) (lf 64325255864341) (lf 64325255864341)) (lf 15772246187) (lf 116559171977268)) (node (node (lf 87420906365063) (lf 900814491796176940) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685107373) (lf 6936723459416915230756) (lf 12685107373) (lf 12685107373)) (lf 115457101795695841518534718) (lf 83572547911704)) (node (node (lf 12684845205) (lf 7600959378354602573878) (lf 12684845205) (lf 12684845205)) (node (lf 13758980293) (lf 8707709980683172020280) (lf 13758980293) (lf 13758980293)) (lf 3490121) (lf 113259361976384)) (node (node (lf 15637749897) (lf 109959485194312) (lf 15637749897) (lf 15637749897)) (lf 2056347) (lf 107212988088350) (lf 900803496814116888))) (node (node (node (lf 13221568645) (lf 774711503340535848) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 846767993437601804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69826572574799) (lf 107214598537270)) (node (node (lf 12013723795) (lf 900819985864507444) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 7010591500505180471332) (lf 12819292319) (lf 12819292319)) (lf 3244303) (lf 927828394321231902)) (node (node (lf 19327877150) (lf 100063880544310) (lf 19327877150) (lf 19327877150)) (node (lf 1695949) (lf 8781695117560772362300) (lf 1695949) (lf 1695949)) (lf 3539285) (lf 116557897252948)) (node (node (lf 33538124849165) (lf 116556554960980) (lf 33538124849165) (lf 33538124849165)) (lf 1990887) (lf 878288798956634136) (lf 756691603112132638))) (node (node (node (lf 9740205152082650513412) (lf 927833887450071080) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11511025036863824265240) (lf 1062952873400696844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 134706416615636) (lf 113262784528448)) (node (node (lf 10268893319) (lf 7516717108) (lf 10268893319) (lf 10268893319)) (node (lf 117111478853765) (lf 6936804525309719674918) (lf 117111478853765) (lf 117111478853765)) (lf 3309863) (lf 927836090902626348)) (node (node (lf 8412490009117514285188) (lf 927843786276061242) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 102762974726248130400632852) (lf 3285391) (lf 7527046284777389129752)) (node (node (lf 1958055) (lf 950367286265937982) (lf 1958055) (lf 1958055)) (lf 15638241477) (lf 878301993499017246) (lf 927828389891833886))) (node (node (node (lf 1006739467) (lf 7822239236948668891180) (lf 1006739467) (lf 1006739467)) (node (lf 138001394393259) (lf 8707908115977032499214) (lf 138001394393259) (lf 138001394393259)) (lf 8523849851) (lf 113262784806990)) (node (node (lf 101715094446217) (lf 8322416692) (lf 101715094446217) (lf 101715094446217)) (node (lf 12101460469257547055112) (lf 8707718980185845383210) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3391803) (lf 900819990696493110)) (node (node (lf 57727112241161) (lf 112158642372672) (lf 57727112241161) (lf 57727112241161)) (lf 5973385289) (lf 3473789) (lf 837753097870065688)) (node (node (lf 1089973376418857106) (lf 6936723444023752441864) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 62129454227529) (lf 107213926858796) (lf 900806791725056030)))) (node (node (node (node (lf 1597579) (lf 954849989938020382) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 738668406630367244) (lf 64324987297813) (lf 64324987297813)) (lf 62129722466349) (lf 10939777076)) (node (node (lf 13892706443) (lf 918828890305691692) (lf 13892706443) (lf 13892706443)) (node (lf 35738356244511) (lf 6567806592340562624548) (lf 35738356244511) (lf 35738356244511)) (lf 3350935) (lf 954846693550620696)) (node (node (lf 1540244) (lf 7600977392753112088630) (lf 1540244) (lf 1540244)) (node (lf 1695823) (lf 9002866893062316474424) (lf 1695823) (lf 1695823)) (lf 3457357) (lf 9664708672)) (node (node (lf 10994736873683535806474) (lf 927853681746493516) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 8389369933) (lf 13087408180) (lf 918817895189413912))) (node (node (node (lf 1006706695) (lf 900812289283096616) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651826838) (lf 855777391849848844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 202317723697256) (lf 107214866481210)) (node (node (lf 10268876947) (lf 100063880069172) (lf 10268876947) (lf 10268876947)) (node (lf 4362575929) (lf 8560136017098110894116) (lf 4362575929) (lf 4362575929)) (lf 3440927) (lf 86871083302942)) (node (node (lf 352291) (lf 918836583665762362) (lf 352291) (lf 352291)) (node (lf 13758963857) (lf 8707746012778725933118) (lf 13758963857) (lf 13758963857)) (lf 3359067) (lf 6715326495137909162008)) (node (node (lf 11611234469) (lf 116011227922444) (lf 11611234469) (lf 11611234469)) (lf 1925283) (lf 918841536568459288) (lf 756691607138664478))) (node (node (node (lf 92919001325703) (lf 92367432974376) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524441) (lf 6936714440123032567822) (lf 12416524441) (lf 12416524441)) (lf 2023667) (lf 10939760704)) (node (node (lf 10671546503) (lf 109959484866612) (lf 10671546503) (lf 10671546503)) (node (lf 8412634141899923931268) (lf 8560136018197622521894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3244331) (lf 100065222246452)) (node (node (lf 10847144904496058220550) (lf 102263038017594) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 134154714497172) (lf 3457393) (lf 774702707247513624)) (node (node (lf 12819161231) (lf 738665108095467528) (lf 12819161231) (lf 12819161231)) (lf 15906676901) (lf 107212987432990) (lf 6863008537417445982238))) (node (node (node (lf 13624270987) (lf 837764097012875308) (lf 13624270987) (lf 13624270987)) (node (lf 9224227823600260169882) (lf 9002749779680795328532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250171) (lf 116561319690324)) (node (node (lf 101165338640520) (lf 7527109351664846848054) (lf 101165338640520) (lf 101165338640520)) (node (lf 128106595131529) (lf 7231952437086679138354) (lf 128106595131529) (lf 128106595131529)) (lf 3408193) (lf 100065222721590)) (node (node (lf 11342766245) (lf 113258154016832) (lf 11342766245) (lf 11342766245)) (lf 1007709) (lf 3383707) (lf 837753102030815256)) (node (node (lf 31339638579221) (lf 6789167505832317108232) (lf 31339638579221) (lf 31339638579221)) (lf 15638257833) (lf 927848737165393964) (lf 86868935311390))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900806794409476126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 7010591485112017682440) (lf 64324987412517) (lf 64324987412517)) (lf 16040960235) (lf 10939269172)) (node (node (lf 1207006482449645572) (lf 954857684640202796) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33539064504365) (lf 9002839851673342902292) (lf 33539064504365) (lf 33539064504365)) (lf 14020088513050675216444) (lf 13087260796)) (node (node (lf 1302683) (lf 900819985864589366) (lf 1302683) (lf 1302683)) (node (lf 15772262603) (lf 8707709977384637136946) (lf 15772262603) (lf 15772262603)) (lf 3195205) (lf 927843787484020794)) (node (node (lf 12416524453) (lf 8456634432) (lf 12416524453) (lf 12416524453)) (lf 1007643) (lf 3539327) (lf 83570400428056))) (node (node (node (lf 2483101701) (lf 6715389554328785485864) (lf 2483101701) (lf 2483101701)) (node (lf 93694038668630720082395158) (lf 801730896981164044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 130307833233580) (lf 107214598045750)) (node (node (lf 9731956873) (lf 954857686519414828) (lf 9731956873) (lf 9731956873)) (node (lf 34638576148511) (lf 8781415881189735350308) (lf 34638576148511) (lf 34638576148511)) (lf 3326217) (lf 774706006990356510)) (node (node (lf 86441664369572064459407374) (lf 7822347328837284118582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12322920488879339913230) (lf 8560145037491505184828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3457359) (lf 112159850725452)) (node (node (lf 1417261) (lf 112158642667596) (lf 1417261) (lf 1417261)) (lf 106994141370981130044981282) (lf 13087408192) (lf 954846691403137048))) (node (node (node (lf 11208302727) (lf 92367432876072) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813337) (lf 855785088431357964) (lf 31339772813337) (lf 31339772813337)) (lf 9224480056519836713138) (lf 102265521143866)) (node (node (lf 954846693886673028) (lf 927843783054671924) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 9002866882067200196644) (lf 1663171) (lf 1663171)) (lf 3195173) (lf 92368641425448)) (node (node (lf 1351717) (lf 102263037624378) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 8707908145663846449220) (lf 1745107) (lf 1745107)) (lf 3514795) (lf 711652312329994264)) (node (node (lf 1062952877763674276) (lf 855781791305809970) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 7047258181) (lf 89620399243288) (lf 774706004842872862))) (node (node (node (lf 92919001391241) (lf 918828887084269612) (lf 92919001391241) (lf 92919001391241)) (node (lf 94905178124558541550665754) (lf 6789167509130851991566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2023657) (lf 927853686511222860)) (node (node (lf 3825410069) (lf 112158508154932) (lf 3825410069) (lf 3825410069)) (node (lf 13893165191) (lf 6936804527508742930474) (lf 13893165191) (lf 13893165191)) (lf 3506485) (lf 113259361976372)) (node (node (lf 8486322021408760414342) (lf 109958679560256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 103367511432038938879508502) (lf 3449251) (lf 83571205636120)) (node (node (lf 11611218065) (lf 8707502788712033533960) (lf 11611218065) (lf 11611218065)) (lf 7449944167) (lf 89620801781790) (lf 819742001921966110)))) (node (node (node (node (lf 1335429) (lf 7822338308443889827870) (lf 1335429) (lf 1335429)) (node (lf 64325524332597) (lf 8560136001704948105224) (lf 64325524332597) (lf 64325524332597)) (lf 16846282987) (lf 112163272884276)) (node (node (lf 1215988393071165446) (lf 7527172396562072010796) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 68723839311925) (lf 8707709960891962720276) (lf 68723839311925) (lf 68723839311925)) (lf 14093884496544902398014) (lf 83572547813400)) (node (node (lf 10671579283) (lf 100063074844726) (lf 10671579283) (lf 10671579283)) (node (lf 1679437) (lf 8781713126461723738162) (lf 1679437) (lf 1679437)) (lf 3375433) (lf 102264246091834)) (node (node (lf 128105521160357) (lf 927851482723237960) (lf 128105521160357) (lf 128105521160357)) (lf 1728667) (lf 83572547936280) (lf 7600959361861928157208))) (node (node (node (lf 4630683653) (lf 7600833269868454576168) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 1044925280483049484) (lf 135802102669479) (lf 135802102669479)) (lf 1957999) (lf 954870335600754742)) (node (node (lf 1204243) (lf 94566456623148) (lf 1204243) (lf 1204243)) (node (lf 12819325111) (lf 8707664933691781955620) (lf 12819325111) (lf 12819325111)) (lf 3293453) (lf 86871082795038)) (node (node (lf 104464276177038) (lf 954863184077553718) (lf 104464276177038) (lf 104464276177038)) (node (lf 16040714439) (lf 8560172059089269456956) (lf 16040714439) (lf 16040714439)) (lf 3424597) (lf 113259362369614)) (node (node (lf 33538124898317) (lf 113258020077646) (lf 33538124898317) (lf 33538124898317)) (lf 1876163) (lf 10939924606) (lf 83571340443672))) (node (node (node (lf 1122313) (lf 819747499480105000) (lf 1122313) (lf 1122313)) (node (lf 35737953542169) (lf 855787287454646284) (lf 35737953542169) (lf 35737953542169)) (lf 68727329169461) (lf 112161125400640)) (node (node (lf 3691241495) (lf 112155286831156) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115941660810297348) (lf 8781713118765142343716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3211559) (lf 94567664189484)) (node (node (lf 88255274414894044026257412) (lf 918836587021303866) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 64327135043605) (lf 3178857) (lf 756688304577249304)) (node (node (lf 1958059) (lf 855787288863948860) (lf 1958059) (lf 1958059)) (lf 7852564549) (lf 89620801290270) (lf 837756396002246686))) (node (node (node (lf 7379454313395251101828) (lf 94566456131628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103916399648939) (lf 7231970431693979353102) (lf 103916399648939) (lf 103916399648939)) (lf 1908921) (lf 112163273277516)) (node (node (lf 84122774184073) (lf 113258154016820) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259970569) (lf 8707691958588081111082) (lf 57729259970569) (lf 57729259970569)) (lf 3522871) (lf 9664708660)) (node (node (lf 57727112241189) (lf 954875276826345536) (lf 57727112241189) (lf 57727112241189)) (lf 1630359) (lf 3391869) (lf 819738702581776408)) (node (node (lf 63225878454323) (lf 7010501413119470108680) (lf 63225878454323) (lf 63225878454323)) (lf 15503777959) (lf 89620801896478) (lf 837756399626174494)))) (node (node (node (node (lf 1335431) (lf 927828392173748254) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 8707908112678497615880) (lf 33538661720085) (lf 33538661720085)) (lf 1941613) (lf 10939662388)) (node (node (lf 10671497359) (lf 900814491930394668) (lf 10671497359) (lf 10671497359)) (node (lf 12685099180) (lf 7010510435711887654948) (lf 12685099180) (lf 12685099180)) (lf 3195139) (lf 900803498022076440)) (node (node (lf 1261716) (lf 900819988549009462) (lf 1261716) (lf 1261716)) (node (lf 15906480331) (lf 9002857885863061717048) (lf 15906480331) (lf 15906480331)) (lf 3375437) (lf 116557896908864)) (node (node (lf 8560118005452542083208) (lf 109959619412040) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 137453047988378) (lf 94568939913260) (lf 7600977376260437671960))) (node (node (node (lf 11074183301) (lf 819747494782468136) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925158) (lf 801734195516096524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407344877774) (lf 100066497904694)) (node (node (lf 12013756563) (lf 918834384642424884) (lf 12013756563) (lf 12013756563)) (node (lf 105015844192414) (lf 8707691955289546227748) (lf 105015844192414) (lf 105015844192414)) (lf 3293455) (lf 954849992085504030)) (node (node (lf 1335331) (lf 100064014762038) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 9003056046445689634876) (lf 1695945) (lf 1695945)) (lf 3408215) (lf 9664692336)) (node (node (lf 59927477723173) (lf 116556689178708) (lf 59927477723173) (lf 59927477723173)) (lf 1892547) (lf 878296495538143256) (lf 7600815249972386922526))) (node (node (node (lf 9740205152083657170950) (lf 954855485616947240) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101717107875993) (lf 1062953972912341004) (lf 101717107875993) (lf 101717107875993)) (lf 2023543) (lf 116561319460928)) (node (node (lf 12282175639) (lf 8322023476) (lf 12282175639) (lf 12282175639)) (node (lf 125908377247941) (lf 8707691956389057855526) (lf 125908377247941) (lf 125908377247941)) (lf 3326247) (lf 94567664582700)) (node (node (lf 1026913085091496068) (lf 954865383100809274) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 134704470204565) (lf 3375473) (lf 7600833261072361553944)) (node (node (lf 1564815) (lf 1062953972912513086) (lf 1564815) (lf 1564815)) (lf 15638241445) (lf 837759151492251678) (lf 86868935213086))) (node (node (node (lf 2885787659) (lf 819749697698054188) (lf 2885787659) (lf 2885787659)) (node (lf 7010609527555859234970) (lf 6789140490831622602772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8389615675) (lf 113262784905294)) (node (node (lf 84122707067016) (lf 8456634420) (lf 84122707067016) (lf 84122707067016)) (node (lf 12101532535098123534344) (lf 8781713122063677227050) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 3522875) (lf 918834389206007862)) (node (node (lf 31338833158153) (lf 954876376337989696) (lf 31338833158153) (lf 31338833158153)) (lf 5973385241) (lf 3506557) (lf 7379535382582227583000)) (node (node (lf 8929061901273685835922) (lf 7010510420318724866056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 62129453998121) (lf 878301994438541356) (lf 918821190502973470)))) (node (node (node (node (lf 1335443) (lf 954849990877544478) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 846754799297871884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 68726792233005) (lf 13087260724)) (node (node (lf 10671480967) (lf 918828890439909420) (lf 10671480967) (lf 10671480967)) (node (lf 69823350956091) (lf 6789167521225479897124) (lf 69823350956091) (lf 69823350956091)) (lf 3514795) (lf 83572548304920)) (node (node (lf 1302559) (lf 7822338321638029361206) (lf 1302559) (lf 1302559)) (node (lf 61028197556239) (lf 8707746009480191049784) (lf 61028197556239) (lf 61028197556239)) (lf 3490125) (lf 954873081829687368)) (node (node (lf 12550774955) (lf 954875278705459276) (lf 12550774955) (lf 12550774955)) (lf 778319) (lf 100066498052150) (lf 918817895323631640))) (node (node (node (lf 2617319431) (lf 918826688061014056) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 1062942977795899404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852679219) (lf 900827140340645946)) (node (node (lf 14295408787) (lf 100064014286900) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702584) (lf 8707709969688055742500) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 3473695) (lf 774711504548495400)) (node (node (lf 1351843) (lf 927843783054721082) (lf 1351843) (lf 1351843)) (node (lf 1679505) (lf 8781532989073698357310) (lf 1679505) (lf 1679505)) (lf 3391835) (lf 711652308303462424)) (node (node (lf 12684992683) (lf 950363984509779982) (lf 12684992683) (lf 12684992683)) (lf 1990851) (lf 927848735823216664) (lf 756691607272882206))) (node (node (node (lf 110511187370119) (lf 7822338313941447966760) (lf 110511187370119) (lf 110511187370119)) (node (lf 101717040758936) (lf 8560027918612425900046) (lf 101717040758936) (lf 101717040758936)) (lf 2023655) (lf 13087244352)) (node (node (lf 12282224791) (lf 109959619084340) (lf 12282224791) (lf 12282224791)) (node (lf 8412670170696942895236) (lf 8707709970787567370278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3309867) (lf 102264245534772)) (node (node (lf 10847144912192639614982) (lf 102263038115898) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 974937) (lf 3482023) (lf 83567179104280)) (node (node (lf 1071961176328683662) (lf 828737101985054728) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 16443547845) (lf 918823944785068062) (lf 819741997895434270))) (node (node (node (lf 11476885643) (lf 837764097147093036) (lf 11476885643) (lf 11476885643)) (node (lf 1548349) (lf 7010564470111323176980) (lf 1548349) (lf 1548349)) (lf 138004951548090) (lf 116561319788628)) (node (node (lf 101165338624136) (lf 7600896327959819272246) (lf 101165338624136) (lf 101165338624136)) (node (lf 15638012041) (lf 8560118010396182773810) (lf 15638012041) (lf 15638012041)) (lf 3440961) (lf 100065222819894)) (node (node (lf 12416524455) (lf 116555749425216) (lf 12416524455) (lf 12416524455)) (lf 761883) (lf 3408255) (lf 900803493190172696)) (node (node (lf 64325255864371) (lf 6936741458422261956616) (lf 64325255864371) (lf 64325255864371)) (lf 15638012073) (lf 107213927350316) (lf 86869740617758))))) (node (node (node (node (node (lf 1106053) (lf 900806795214782494) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 8707691939896383438856) (lf 64324987412501) (lf 64324987412501)) (lf 16846266603) (lf 13086752820)) (node (node (lf 1207006484530044938) (lf 94565516705836) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 68723570860085) (lf 7010609506107596963860) (lf 68723570860085) (lf 68723570860085)) (lf 14020088513050138345532) (lf 711652313672171544)) (node (node (lf 1269907) (lf 918834384642506806) (lf 1269907) (lf 1269907)) (node (lf 13758980235) (lf 9002857882564526833714) (lf 13758980235) (lf 13758980235)) (lf 3227973) (lf 954865385248292922)) (node (node (lf 11342749833) (lf 8456732736) (lf 11342749833) (lf 11342749833)) (lf 104576584825608356753915930) (lf 10939777091) (lf 83571205734424))) (node (node (node (lf 4630585349) (lf 774711499179786280) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 828752495148040204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1067481769849749676) (lf 918841538581725238)) (node (node (lf 9731956873) (lf 954857687324721196) (lf 9731956873) (lf 9731956873)) (node (lf 69823216705591) (lf 6789203550022498926628) (lf 69823216705591) (lf 69823216705591)) (lf 3178765) (lf 86871082696734)) (node (node (lf 87421510402190) (lf 927841586313281590) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893198023) (lf 8707718990081450033212) (lf 13893198023) (lf 13893198023)) (lf 3490127) (lf 112159850741836)) (node (node (lf 33538124898341) (lf 112158642765900) (lf 33538124898341) (lf 33538124898341)) (lf 1892581) (lf 113262785069134) (lf 954846692342661144))) (node (node (node (lf 13355786375) (lf 819747495453573160) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558569) (lf 882806686598234124) (lf 35737953558569) (lf 35737953558569)) (lf 2007157) (lf 102265521160250)) (node (node (lf 1237015) (lf 102262098051124) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8707745998485074772004) (lf 1613893) (lf 1613893)) (lf 3227941) (lf 92368641441832)) (node (node (lf 29140078370853) (lf 900822188377571386) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9003083094431732973676) (lf 1728707) (lf 1728707)) (lf 3162467) (lf 711652312464211992)) (node (node (lf 1400999) (lf 950363986925699122) (lf 1400999) (lf 1400999)) (lf 7047258149) (lf 83571339976728) (lf 774706005648179230))) (node (node (node (lf 110512261243017) (lf 927836086473228332) (lf 110512261243017) (lf 110512261243017)) (node (lf 94905178124558541550600218) (lf 8560054940210190172174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2023609) (lf 954875282128011340)) (node (node (lf 31337759285257) (lf 112158642372660) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503777927) (lf 7010591503803715354666) (lf 15503777927) (lf 15503777927)) (lf 3359031) (lf 116557896908852)) (node (node (lf 1384489) (lf 109959484866624) (lf 1384489) (lf 1384489)) (lf 2023635) (lf 3187075) (lf 83571339853848)) (node (node (lf 11544101008) (lf 6936642379230459625480) (lf 11544101008) (lf 11544101008)) (lf 7047274535) (lf 107212987826206) (lf 819742002056183838)))) (node (node (node (node (lf 1597573) (lf 918821192918990878) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 8707709954294892953608) (lf 31339638464533) (lf 31339638464533)) (lf 16040943819) (lf 113260637044788)) (node (node (lf 1216014781350232070) (lf 7600959372857044434988) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 68723839311917) (lf 9002857866071852417044) (lf 68723839311917) (lf 68723839311917)) (lf 14093884496544365527102) (lf 819738704729260056)) (node (node (lf 10671579275) (lf 100063880151094) (lf 10671579275) (lf 10671579275)) (node (lf 59928551661581) (lf 7010609525898806263864) (lf 59928551661581) (lf 59928551661581)) (lf 3408201) (lf 109960827043904)) (node (node (lf 12416524425) (lf 927851482857455688) (lf 12416524425) (lf 12416524425)) (lf 2056395) (lf 107212585435160) (lf 900803495874592792))) (node (node (node (lf 10000343173) (lf 774711502401011752) (lf 10000343173) (lf 10000343173)) (node (lf 105015642742935) (lf 1062939679260966924) (lf 105015642742935) (lf 105015642742935)) (lf 69826572574827) (lf 100066497790006)) (node (node (lf 10403094675) (lf 94566456721452) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309471) (lf 9002812838871671652388) (lf 105015911309471) (lf 105015911309471)) (lf 3162383) (lf 900806796556959774)) (node (node (lf 855771350710796430) (lf 954863184882860086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13893165199) (lf 8707746011679214305340) (lf 13893165199) (lf 13893165199)) (lf 3473749) (lf 116557897138260)) (node (node (lf 59927477723179) (lf 113258154295374) (lf 59927477723179) (lf 59927477723179)) (lf 1876131) (lf 13087408254) (lf 6346436652957855711262))) (node (node (node (lf 40134926082057) (lf 837761897989619752) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638497305) (lf 882808885621522444) (lf 31339638497305) (lf 31339638497305)) (lf 13724904574675183108148) (lf 112163272884288)) (node (node (lf 10268893331) (lf 113254932676660) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115943859833552900) (lf 9003074047650059616292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3227943) (lf 900814493138354220)) (node (node (lf 774711505958748292) (lf 7822347331036307374138) (lf 774711505958748292) (lf 774711505958748292)) (lf 102762974726248130400632900) (lf 3309929) (lf 7600815246673852039192)) (node (node (lf 1564839) (lf 950363987596787772) (lf 1564839) (lf 1564839)) (lf 15906709733) (lf 107212987334686) (lf 86865713987614))) (node (node (node (lf 7379454317793767399558) (lf 7527091331768779194412) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103916399648923) (lf 8560136005003482988558) (lf 103916399648923) (lf 103916399648923)) (lf 135256306679992) (lf 112163273293900)) (node (node (lf 101715094462613) (lf 116555749425204) (lf 101715094462613) (lf 101715094462613)) (node (lf 57730333745161) (lf 7010609518202224869418) (lf 57730333745161) (lf 57730333745161)) (lf 3277113) (lf 837769595913191478)) (node (node (lf 31338833174537) (lf 112157702848576) (lf 31338833174537) (lf 31338833174537)) (lf 2023575) (lf 3416479) (lf 819738703387082776)) (node (node (lf 837769598262853778) (lf 8707601867903835865096) (lf 837769598262853778) (lf 837769598262853778)) (lf 9076870068535266164902) (lf 107212987940894) (lf 837756400431480862)))) (node (node (node (node (lf 1597575) (lf 927828392979054622) (lf 1597575) (lf 1597575)) (node (lf 64325524299813) (lf 8781695088973470040072) (lf 64325524299813) (lf 64325524299813)) (lf 68727060930637) (lf 10939760692)) (node (node (lf 10671480971) (lf 7600977387255553949740) (lf 10671480971) (lf 10671480971)) (node (lf 1564735) (lf 8707610890496253411364) (lf 1564735) (lf 1564735)) (lf 3252619) (lf 918817896531591192)) (node (node (lf 12617728148) (lf 900819989354315830) (lf 12617728148) (lf 12617728148)) (node (lf 15906480325) (lf 8560145035292481929272) (lf 15906480325) (lf 15906480325)) (lf 3391821) (lf 9664593984)) (node (node (lf 1400875) (lf 109959619510344) (lf 1400875) (lf 1400875)) (lf 6241820749) (lf 107213927612460) (lf 7822338305145354944536))) (node (node (node (lf 13221666949) (lf 837761893560385576) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 828755793682972684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 202317723713644) (lf 107214598553654)) (node (node (lf 1220629) (lf 927841584031383604) (lf 1220629) (lf 1220629)) (node (lf 4362592317) (lf 9002839860469435924516) (lf 4362592317) (lf 4362592317)) (lf 3408153) (lf 86871083188254)) (node (node (lf 303139) (lf 100064014860342) (lf 303139) (lf 303139)) (node (lf 1695889) (lf 8781713131959281877052) (lf 1695889) (lf 1695889)) (lf 3424599) (lf 9664708720)) (node (node (lf 59926403915789) (lf 116556689277012) (lf 59926403915789) (lf 59926403915789)) (lf 1990891) (lf 878304192119652376) (lf 7822176178857304195102))) (node (node (node (lf 9740205152083657170948) (lf 92366493450280) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416639145) (lf 1062977062656868364) (lf 12416639145) (lf 12416639145)) (lf 8523800679) (lf 10939662400)) (node (node (lf 10671546515) (lf 8456241204) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 7010609516003201613862) (lf 117111747289221) (lf 117111747289221)) (lf 3162411) (lf 94567664681004)) (node (node (lf 1026915284114751620) (lf 954865384040333370) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 134154714497220) (lf 3408241) (lf 774702706307989528)) (node (node (lf 1958079) (lf 1062965523287736382) (lf 1958079) (lf 1958079)) (lf 16443613413) (lf 878304192522305566) (lf 86869740519454))) (node (node (node (lf 2885804043) (lf 819749698503360556) (lf 2885804043) (lf 2885804043)) (node (lf 9224227824150620029098) (lf 6936714443421567451156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8523833403) (lf 113260637438030)) (node (node (lf 101165338640532) (lf 8456732724) (lf 101165338640532) (lf 101165338640532)) (node (lf 13490512009) (lf 6936804531906789441586) (lf 13490512009) (lf 13490512009)) (lf 3350935) (lf 927841588460765238)) (node (node (lf 57728185999397) (lf 113257214492736) (lf 57728185999397) (lf 57728185999397)) (lf 5973286937) (lf 3539325) (lf 837753101091291160)) (node (node (lf 33538930286643) (lf 8707610875103090622472) (lf 33538930286643) (lf 33538930286643)) (lf 108807456308923179341512744) (lf 918828892922937388) (lf 927828389891932190)))) (node (node (node (node (lf 1597587) (lf 86869741010974) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 1062927584632881164) (lf 1499191) (lf 1499191)) (lf 130307900154029) (lf 837769597188259894)) (node (node (lf 113810124955783) (lf 7822347323339725979692) (lf 113810124955783) (lf 113810124955783)) (node (lf 35738356211743) (lf 6936741473815424745508) (lf 35738356211743) (lf 35738356211743)) (lf 3178761) (lf 83572548403224)) (node (node (lf 2080595983) (lf 918834387058524214) (lf 2080595983) (lf 2080595983)) (node (lf 12322920488879339946054) (lf 8707908139066776682552) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3539277) (lf 109960827469896)) (node (node (lf 11611234443) (lf 954875279510765644) (lf 11611234443) (lf 11611234443)) (lf 1040479) (lf 107214598701110) (lf 927825093638864920))) (node (node (node (lf 2617368583) (lf 927833887449972776) (lf 2617368583) (lf 2617368583)) (node (lf 1515577) (lf 1071950177184858124) (lf 1515577) (lf 1515577)) (lf 16443662515) (lf 918841538850160698)) (node (node (lf 10268876933) (lf 102258876825652) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 9002857874867945439268) (lf 565315) (lf 565315)) (lf 3522847) (lf 92368640835624)) (node (node (lf 1368227) (lf 954865381221597242) (lf 1368227) (lf 1368227)) (node (lf 1646737) (lf 8707908142365311565886) (lf 1646737) (lf 1646737)) (lf 3440987) (lf 7526983234382605828120)) (node (node (lf 130303739125925) (lf 950363984912433172) (lf 130303739125925) (lf 130303739125925)) (lf 1990819) (lf 107212585173016) (lf 7527046288075924013086))) (node (node (node (lf 84122371432581) (lf 954855488435683368) (lf 84122371432581) (lf 84122371432581)) (node (lf 1531963) (lf 8707601871202370748430) (lf 1531963) (lf 1531963)) (lf 2023607) (lf 10939777088)) (node (node (lf 12282159239) (lf 927853678659469364) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 8560145025396877279270) (lf 1630279) (lf 1630279)) (lf 3326251) (lf 9664200756)) (node (node (lf 12282306727) (lf 918844280247222336) (lf 12282306727) (lf 12282306727)) (lf 974931) (lf 3506545) (lf 918817891967991832)) (node (node (lf 1417385) (lf 846751500762972168) (lf 1417385) (lf 1417385)) (lf 16443547813) (lf 918841536971112478) (lf 7527091324072197799966))) (node (node (node (lf 13624500363) (lf 900814488306450476) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026805) (lf 6936804515414115024916) (lf 35738222026805) (lf 35738222026805)) (lf 68727329366077) (lf 116561319805012)) (node (node (lf 1269787) (lf 837769593765707830) (lf 1269787) (lf 1269787)) (node (lf 1044945627757707400) (lf 8707691962986127622194) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3473729) (lf 100065222836278)) (node (node (lf 11342766217) (lf 116556554731584) (lf 11342766217) (lf 11342766217)) (lf 680011) (lf 3441023) (lf 918817891968090136)) (node (node (lf 33538661834789) (lf 8707628889501600137224) (lf 33538661834789) (lf 33538661834789)) (lf 1049465172316979368) (lf 107213927448620) (lf 86869874835486))))))
set_option maxRecDepth 524288 in
private def p16956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b325e8c50f0901160e5ab8bc306a114e61cf80cb08b214e42c1848a979f15cc2ad8436979b0c7c415848a9797027c5ae4bc9873202e4226835296f70104035488b8702122a444c02f00d5221e170832091070f5c237488187ae109243fc3050729036606f80d88abf0cf4440833711060cfc43f88870abe2222442c2c906a20c4428d852e8abf105c1cd830305c2222c2398433063e148c28b856d0622120416382c9088e01c4442449d9056123a178c49d0abd024e178809306212d8e06b80208acf11cc24642ff87fa159c17f4b4f86ca15fc249457b87ba0b6a2b7c3c70291103e0828114807300e4207456986060c7a2b3c36b08dd159623782c707e20bc22aec03705b5154e0af82328aa310cc18f454788be11ba2a2c02f00660d622a1c0df0a83011c1b842d585aa01c206cc0d9004114fe20b8311063e148428a427784b209da10dc241169d086610c821a8a0704e45bd419b82e62d8a0acc13902b1056e09c815a82bb04e40ae413b8276066a0ccc13b03310b2e15f82ca829b04dc0a64321873a0c821a9c34306a50d3e1a1834e891b0e7c246412587420492247c39f091d122e1cf848a89270e7c2494325873a0c9218fc39d063d0c8e1ce8322829704dc0a544f58a0613d229ec5450a7914e62a285388a27151428940058ad20012282c5690a0913162b484c48a37157428d43658aca0d92271c56509c514de2b785368a2f15bc28b44e18ade138229dc57b0a7513c62bd84f089ef13dc2a8450b89ee142a25ac5430969128e2a184a289df154c27743a58ace0e92257c567095d0e962a383a4870f14fc1c3453d8a820e1a29dc53b070d14de29e838686cb14dc1b245398a720d9229ac53506c92f1e0828bc581a204a2248c39f09212e3e12c8b8e859f00b41674b7f82762dfa5b5c14316d50b7616082dc888b0d242224153827a054a0b2c13f02c90d661a2835886170b1418542d985820b6216dc2c105b50ba616182e8834705040d141f3828607ca0fac14303e907c60a181f09693050c5a4454982821522067c0211732033c07a4bc3816e0452159c0dd05662d32097c10501ba0acc0974bc1812a2efe08882b102552ef606e83709777030c08a455986de03da10dc21304362ac2288c5590a212ee62ba851d8a8a1472287c5310ae9024e2878516812302440498020976f15942884bb588ee0e7c153845909190d461a183509767155421c49f985c20bd22acc5650ab114c62a2853093e3285c4f8816d13f114862bd852085a30d14168455b8aba156a5d8c56d09f508d617b8370846708cc1b78234975f0a1c242483396b2045202fc05f00b20082418c105024e2d8404880a7173203d2274c1010452099427484f38ade13ca417c34305920d3a416c473173d139e2bd84e68a03140c280482b8b0214962ae852484ef117c06a8277171e0dc417e80bf008e01b2414c02f00b2209e5ac8118904b025c01044bf8a0612fa3d7c0a701f51af60828095025513ae2b284ea8af3117422d83c08a4f209c2bc87af10660a8c2934579904e20cc2bc8b4d01ba209415085268af30a5c293c6bd105e20cc1cf8337067e0cf44168829105620c417083030a4d0d6e2bc857b06b52e365c6857886b713e415e4357868a0d6a168c2d106ad0f3e1e7842480e30d141ab406f80de001c0384bad83d62c0a5d5c24504512ea6082811896c3036c5b04ba7821e024409344ed8a0613b25d2c28d17152e8e2bd857897430e7c22c82a109192e7e1cf8459055612325cec45905422e4a5cdc2b105292e6605f80bb004115b62b7856c8a5b14b424285650ae12e5e0f5821c8a1f15bc2874b958aca14b2157c2af01ba2d425c9c39f08e62e2c246852b8ada15bc2be44b78a5615bc25b4b9181a203da5c7c0d501ed2e362bd84f8971711cc2424b7581a22d42418c82f106220cc2198473091d132e02984cb0ace127a1f6c13f07da2dd2254c45d09512e261db83bb016a07ca5c3c30d01092e160e1829497070edc2124b8181aa09da26fc14309bd2dfe2018b7a96fb02c40f7c14303dd2dee03b819a887f050c21f81f08987133c2614b79917e0aa43e74b7785c60082166c2bf069a0b325bac04902c912a61f68370880b101421244958ad212a2002c49500092d2e1ed8424859f0afc1e6834d059d158609e8b4a8a130f6c0aac13d02a912660248370889f142424c8561089d152e1ef8151827a054226fc0b116d5133e2b384ca87c304f401c83e102a9125e24b84ce8937137c1d2849b0a9510262118407880e10241ca4b73899a13662b484d882af04f40ab44d789ae129a5b8c2c100720f8416d4b6f858200e41f082dc96db04f41ea815089af159c26b44ad8a8612b22b1c4ab0a0f158c2834b6b887e07ca0a7c13d029d2da609e803907c2054a263c563098d1526209807f034510ae24b8549074910a621483a908552d9e09d803f02b512e62bd84b896cb050c083810b03e52d8e01e83e702b52d860498b5c96bf0d141b84b5d820a049a4ddc9bb06e111ee206843488f311ec23c83c096b7043c010440f827a0f840ab440d881e10341ca4b59820e04240104b578ade14aa5aac10f01012d4e18483308a4f10cc2c1831f093b1274293427784b203ea13ac277072609d25a8c11102512d3e0f5827f04392d360828128969700d40ab4b49816207c20a4c1370291) (ReplayFast.packedGroup 6 0x4a44134bef873e2fba4f8c39b13e1124e1b0849285bb0a7c1518930815f02bc01982dd07ba11ba642c2ad06aa08ec0b1806c88630a442184c83889a315a1ebc3d708a53206240820d090d31fe239848698fb0d2c1a481f098f712441b0882498f3068404044318832121a1d2c431074931de183808097ef0d1c5fb4c7596b20e5212ac0d504aa066a639c285128531c612a835485af0b5c1ac404b86d6012a637c1e10abd31b606080fc98d70de418f4263806e098a634c035029d240e151890287b30f641eb807098cf0ec42124c65873214b2631c391023131862988ace98af0a4462b4c558732315262fc3ad004130fe20b8c3e98af10641bd4be98622315c2404acb947a030451c8109020e0b5c010805f17d10b4e1698acb185131761cd848707020c4260cca39183e030401980fc98230aac6084c0581820b4c60c8a39058230125d8cbb10579316e13e82bc980b2d6451e441387360a3c602430b88260c2a62cc41708361b5a5bbc2c316ed21b6146828f10d9315e163844700e1315605c852c98a711cc23a894498a30c0c02a4c31873630c2265c139007a132a565c0d905c5085658a8215156d13d627a8bae858b0ef41dc82c51595313e162830917313136084838d01aa04fc61285431731118611d823308c207ca625c0550af90e1e1b28386989300d40aa4c47806a30da622c3a9075611f2621c0b103e5310617283408af70d5c2bd835894d32c5c0918a6885b70be42a282da85c70b8c5af4c398816068a4f4c9e918712a6654c8572987f10744564069808201a261ecb1f156a05e450349e981ca03a44f44c3b82c608ea61cca8301c6281a29dc3a10a7530de1ed8156986b1074148837a98670f7c0aa4c3188ea0a246024c2f8c5e18c40104c2d82fe01140364bc982160a4c08c4903853e0a6c48147db8fb62f243f84c2b857a2ec41bd4c29817a030c0104bf997f20652613c10902313096161834706e1308e56786de9843106c21b4c1f947215ec60b4c1d8392071c11d413f828604fc11c4c0b86ce0d240f9823897930a6c5e440578afa13cc132405586860e5c29b400180aa000402b45d3886612444158c0a8a77040429d406581aa019412a80fa8ba317442e98020983717a42f580209833034c02e80f4982f03041ab4b5185622d42604c417083a1f125e8c433086d0d461cb835097930a6414e87e696430e6c60447e98156305a109c2a10fd1082e109820a84c70f741314ae188e62e8251ac03114692b3e1ba8bc8904b10cc412848e9533156c21d453f86060e6c29f49f1850630222ffc9f10bfe083410b8ab48bff2c4c59c8211157917e62fc85ff0cda106c34049f196422b3c1048b388bfb044c514452d889a14b41a945f98bf2105c20e85fc8bf319ac20c85f88c0317ec30084330bf9144628889f102e605e454c4acb88fa0e5250bc2c1058a0c62288ca1715c205ac5654145828a28a40da8a2e89130d1c161845f01aa0dc2241c9f90a2210ea1c2c39917a20d4a1aac15f055a08ea131c35505b90986131838504c10dee241837b09110fae20c84368337057c11c41398272066a0c1c18307d5132626484a300a1305e0c981e68957135c5bf414d8956053260ac7f905921fca609c29b0e192ab655687fe98230aa447c43eb87d601140b24c0f880204ea5b8c02f00d9130e2618a9e8fb70a8c150829d0fb512ae2558082833f067c04047e985560a9c3f44ae38246023220fc03d083d2ab615289449547100c09d4a9f807e107e1f4815a8783107c1e043f7807e0f9c0ad422787ee13dc26a40a38082028a105c20b041e2afa112c22706c608922b1c02b0596158c0424a9b85f22dc2520c6690cce008217dc2fb041e07ec55642fb956a080c57f40af85f60f4c01982dc80f302bc03c80208d9b10cc2a884590d9928f60608114947303041ac4a29947a290451c81ab145129060d88a40947b294c55e81a915e128be51781ad03662a8a517ca3d034e28ba520c1b7153d28d60c3814e944b28d451281ab03522902512caad0362289251acae3153606dc51a4c0d87b60542435c86b0832105c432486b91ca106c4354b5b82160462412c381063d04b62c085250aa1036e06b840f169a041409580c301b62092094c0c30235024606b809101ae04b409580db16b5044623a8484821b044409540d7821a035c0944229840208a2605c30306452d8e06d8b628aa30c0c1708550981311d420b8486980f07ac1528287160513960838116898f14f42ba421d86a6139410e44ab898e12aa602c41d090d300e01a8c0187be055a5a7c2e1169d0d46164835097ff143c5c544ed89da1612272c53109c92e5e1438b9697fb019c12a8bea85a70b4c061835897f70024035488586e622125fcc3f108752d2e2058b4a97ef0b141ca4bf5889a2ebe23a8bae821f043c04c812697a710cc2398ba317a6123c045829702592fce23580fc97e30ba41b8453b88ea14ea5f7c0cd105a11641b2857e89eb099427a857697db034c0364beb81aa03ea5f4c0d301e903e602d80d301f12f9e181853a888b116c2224be585c215a25f1c03705b92f8604b809d00412f7e12d8bdd80ca03f25edc4590acd03e612d80f897b303445ae4bd786de03ea5eac0d101f5033e06980ce97a72e8c29084730866122c1b083249063034441846cd8a4a1604248455f8abe)) (q (ReplayFast.packedGroup 6 0x256a43bc407079d14661ba841707360c0c17082c9110a0c4428c8bb701c60bca29fc2e1059214fa0c5c18b186503ae1b980eb06a11f1e16c811485f70bec54140e581ca29fc07489e681cb03940718a028eb311dc13f805681970a9c22c80cb17691b4e5df80a10da513b614f82a310f1032e27680cb03d62eaa36bcacb18311b4636b86cf067a22ac44d855f066e22bc45086d10866154436685230a4a21dc5ab8581091e11dc43d82af02161f1c55f88a7026228f43ac46d18da20a7443d46d1915e157c15182a10f8e0abc43b40f780ce03da367c6d10d9d223620b847318fe10cc444c48b0ad521d62638b20812b034404a81268d9f1b3c4488893112a11cc19e8337111a223c20b88748dab02845df46d18daa0cd419f83390dae1b4462c86d30db211cc43ac433091615545e846d5867e1b5224cc49915090d4e1cc83529097034c07d47e3816e046a3b6c07301050d4e1b98352896f08644f942d9806e0b62075c4b701d51bee14c8bac89d31164066829f04fe11dc0f584e88c5f04c43ab4619807e2d9c27bc08d096a134a0ffc17303fd089e27b83f883ff0f9c1768027079207fc09c841b044d0b3601682cc8c2f0a5408584068c270354638460b983e0b62304c889022917363178350825f025409745338a56123a07bc25b01f5027604e88f7013a03445ae808b178e0a5c30b861911e603dc46d853311d610cc17083250a4a1604247849108ee116446482af117514ce0688b5d020a14cc04c8bca81ef0ce419a88e511d60c0c21985d30646116429288bb0b020abc24784771191027608e809d0c3603dc3098c1708d6173204ecbc7020a046404e8105068e323413582c48c0703445ae81d5178d03de0688b5d01162f1c14b81050c0a18544a9860317b618242c280b70a0203dc08b823f18b5182622c8bdb0afa16045ab85250df6183c2e984330c160c9419c82e10c111bee19983350c160d4430445cd81820b6c07b8b9105ae1732317c5290a422f922e7c9330b9e1bea296c39906e614b22e7c5cf03c6212a2e7c6fb0c5e23fc08587e30eda28f44968167067e2f2419e85cf122a0b6443a8429123e22e40a782c9083a051c56347e38c5e23fc37d890d17821f8a486c131121918c61588b748c5f22e43178b6d0ed918be49a839f0c5e18c404e87e302021bec19e8337123e249c1cd830317fa24b4602cc1708d60b6a5fec4750686131c5fa409d820a03445ae8097013a2f2e5cc811496db243412f81310fc61bec08281191693078414a4af7819e03ea554cacb180a307a553cc63063129d60c883fe8e6731f45a48443072914ce0698bca8a5f14bc3eb82830f9914be13f828d0fdd0d2626b813a83e70d240f943218a5214cc2908501064213d609182bc854b0a9427a451b87360dcc164834f0a5e2e5408d851b0ae209f462e473181aa08ec07d80f70e5f01145b84729860e2e62391c10109e91c7608086f9889a13d22e7c0bf0229158e17685628b9b17342e786f88e2b04142ed85d916b112a6069854082cb059407884a8829b01cc0a643cb861e158a0a6c1b707960532383c3a718cd1be606988328dcf030408d421982ea05bc549421594ea086410a46c3842e2a9a100c20103ed1ad635a81fd04222aa235acab1040a2bda34dc18916d915a607985688af7070451a4569805e063c0528068891714845d18569064f0d84245423781aa08da11ac2350e29015e0f58057176908d63988733046a0a0c64b86b50536097c38e845f02621a6c397825917022e3c3738c4d01760ba4361824b057a13e427d888b0ada1ca44f883330e450ba606a825517fa016c0f983b30692110c1b88395064e0ba211ac7310e66325c35a82a3046a1be4649882c846b1c1c64b86b5046a2fc406a857a846b1c1c156845f192e1ad439982a30d8604c434d80d504b22e3c5c086e7047602fc125816300da272411a4c97992e1c1c64c82af0df132663988c99051a1b9a64cc73305421cc45ed85850a0232443734c978e620acc38ec6f905321ccc5ed85810a4a15f42b684f3050611d439789f10e460ce4199871d0e5210cc170831f070609940f586e6992b0d6c5ed44f588ea07ac14384f49927161428086e7051a324612082bc991f03745a64c7b81a6017407d4b8d971a2ed22bdc1310d35130e2a2857a8307011417e806f16e203dc06a8182889f0d3422782cc8297130c0a54a2f802200240364a2981e6046a511ca29145e06e40d78a2298bf01dc5bf808f096a13725f6c16902952c5615586cc91172e8c29084331116048c63d4b0796ae2afa1eec0f717da03f216dcc1714720f7406082db01f91a9634581310d4902ce0f78b7d016603d2580c433111501e607d80f7008200bc03c4155827a317c0aa4abf97860d4255bc101019a0a940924aaf80761416011805283ff0f1409c82cb0a0a13320fbc1f7155e2c1c1048b0083ef07dc55f81f9162907de0fb81ff156d31d607e80fb017e0da40698c74991b04145fb4bf188be095c1aa488b8a422e8c445412b820a04aa542c4a917e1222e192832306c2222a1dbc3b703e5066603b819894eb29fc542821714e9322e1cc8c89889a2e4e296835d1725321e06a895388be096409f490392060aa414d897a920724f4151895288a32514219894085ab114416a47db92061f6a1a8c37306a1160e1cb8582904f) (ReplayFast.packedGroup 6 0x16e444e88ad114622a420b839b07ea0b8418183730592024a2dcc337067a060c2d486cf0da2091e1508bdb0b0a14042c0855b0a4e091c15e828d10d216de1fa8439087610cc20b889684ef105c54c89f0830716a436885b7017e1b3c175849101aa117c12c8b8108de017c642827703060f3202fc45f04b22e0462680d50b7a321c05d87af10520cdc02f8295034202041568389093208ea2dbc3570b6b1b445c786cf10f2173c43986cb067a0cdc43784bf10e116a612d85a917ba03e42ca85970b5703f403088328b531b4417481e30b4f1b6406085a1846a178c36442e98d9e1b441748491816e21e423980c110e6124443142e984b6035422f815f0c2608e40588b8108be096c62682e88b3f229444f8433115114661b3846e87bf0f7c23744e983c6149a264c38d0231039e01e80e6897b00fc0ac40e782d6009410780e709922fb2257c4950109023e54f84d3096a023a253c375070912461b9828d18c908561a2839484170dcc4174201842a12441058a7704222a3a0fbc2010d6a07da100c2010979124610a820b0412083453d413b8806107c5b9813a829b00a40a64489848213a21e6c34b091106fe0df8b4a8387070c21442cd879a0b32185c33700a9062e018818a80ff01fc185448986d2302a242c397110911c61cc8bf4889f0a8c60843b987360c3447a8417067e0cdc46e88ed06060b84602826f91e20dcc1648885012602dc1fa8bdf108902d613780b516d50ed61e6844e82a305440a783a90012068a162c08d095e129a0f8c347058901562d4805503e2175c2d385db0bce17bc21985e108e217ac1da833d1792177c2e5848b0ad6104a1dac1f10b52164a0f8c1f10cc20ed40f885a70cba19642d283b909120cfc19e86250c962c5432743b9886611cc16083b90caa01c4223833d1792181c327855f091615ac61a43b98b720cfc19e864b0a32193a1dac63b03e30ed40f8848907710ed61da81f1091204c42df43b583e212241da85a700aa07c424482a3086611cc24785810ab60fac09885b7179216d20f8c0550b4e003c00f801b002e07c43108c2f0c6e0a8c219863308e6123c2be856d0b3e2f2419e85f50826189a0f8c0550b4e07c4324829f0b420cfc321833d0c7a1b3431f4435886612420f8c1f10d0a169c2f08471173e1a042c084330ab616ac5e4833d0da2308433643b5826217020f8c29f03e20ed41dcc1310b910ed62f08471058228e433f861d073211341468241176212120f8c29f077a007c33781f1058228e4570857d0ada0ed42cd85e304690ed61dc83b5086a0eb41de82c11472114c2f084730b4e2f2419e862d0bf217cc2198601082619aa2f9c3ad001e055c5a18b0d168e2b341358205166e0a3c2f9466f95c216042ad85a7026216fc5e484330cdd178e1cc828d0cf116a633a85e3113601542d385a10b3e16ac2d785a915c216042ad843317920fac2cb46758b4a178e5e085e28c77015431d46738aaa0faa337c3eb0b69198e15088248ca70fd44fc418d831a3122320c475073a0c0c43a462d87720eb419e84228c1b0d6460180708b7707ac57f4145828a288a25ec1f7069a1b0c35a434d83ee083435a4055869a015412f85e30bb501561a685a700aa12f225fc4330a7d01561818101073a19742d280550a46196419f864b0aa2198202ac39b08ea0b042b680550caa01c43038447175d12f61a6864f067a1692249c4bf0b0a12f429284330552124c192434d8cc616ec2e0834d0b761224319434d8b76194c1a681010536198c2d3821f0b821834181839d058228e433e86750d0a312c320460d8cda0cf42d545bb8cc6169c306862d0b760cf42c7462d85060e6c2df888d0b9118362d3860d050612241608a390c5a173c31b8399111a167c19e86268c1b194c1a685a70cf6040414d82c11472183411a86730b35183619e866f0eb2183226bc4d7181d19ee23a8101073a0c0c1cd867b0686015429d857d0ad62b844f886828cf70a0c1608a39073619fc446867a8cf311345ce466b8b520cf4335467588ee11d434245e3868e041416245b3848e0af21a6c6630b66007c0078017003612242e8829904be306c14188a10bc6005c00d800f003e306c1cc85e70ba2169c16083b9068e0ed42f78435056a0b142198b9d167a2ca41a68113152119ce1cc86f88ccb0a7430846638b4e198c14186530cca04c42c985e7067a177c338c39b1119199609885ee8ca70ef412f83b90ca5198e12f83b9077a04c42f5865388fa3232320cbb50b9e184623b8433091d17ee0f5829915f1169e2d386788bc3042c5fb45a78b4e19d22dec45f1849169e2d385bd0ca617843298611051e0a0c2fd8bc90c8118463088671073231fc3398415082e198a315c375051a3152308c4730ca60b0403884470c220a34315848506f60e6c20a8663942e1992315c5a70b7a194c2f0c56b17462b84315845f112a04c42f045a78cf2194c45385e105460b041dc83ad091218ac51c86710b4e0cfc19e86630cca19cc1b982c90cea108c41684170afa2cec2c188ab82160ad2453c0d1184a229c22f862a914f034461282c1114e19c42318070914f19e432982a101a219d461284550ace15f42b688a7089a1842453c3990cf2194c5d2861091430b0451c489b88be225606e8c24912702dc5c7489182be079a447ca27146e06ac525487b8536))) (q (q (ReplayFast.packedGroup 6 0x1ad42c28501053a1a1235acbb505661dba342c2bd05661a0e3b782410ec91a063a2869f067e0cf43c8879b066e175c3d0467f82621ada29acb070a6919f615487008cf711cc64446798ada11c233ac2350dda1c3423a83748cdf0acc37e466d80ca15b4209466b87360192334c1310d7112be4ee84af13f5199e35c81310d3d06ae52e8a7302d606ac53181c714cd195632a81ab0352296232ccaf5147e06dc5524655959a06c4518422d845608b20b2c04502c9194e32989de8b73048c2dc465393fa06a44f5464f820a22aa2a0c01117f5141e55c8aef03522932025c36f00951416021854089ab00f428242cf8a0e0b3a25bc9fd141e06c44ef4227844e135210cc219096e2b4a10cc64f02d60864558464f93d605a4501464b97b218fe15a81dc830718fc0c1464994e228740db8a5a8c8706dc526463f8c7e05b40b989ea8c7f2aec506816b15b50f0e03983c28c7b2d8c5ae42cd8a0e0b32044c0d90471021e0438003011118ee08380c48c6f01b4254806e87970f941f48ada829f06940a740a78082029a1e4c3c9079508b611683708c67069401c462d834a28d2313c0350235029e053806c8ac728a403743c387860c3c2b144bd834a10a2110c22109791896634811a8c4306940f3461d9026207416488088c33040432046138546304a306c39b18fd17262e486928c031fd420b87fc8bf718042fd887b130917de2fb897305362532300c7fb10420a743f645fb85460aa44a045f985520a8c4a145f785460aa449d45f5862e01c223ec3ab17051046208847c8b7330543fa453786661c4a193c30308660c9a23bc477047615f42cb45238b7208e2193c39f0a6e148c2be8327063d17ce5218ab103522b922f7c5eb04690f661ec84068bd711cc1ba4561825e15822f3c5e70f5210743cc45e78832106c3cd45e1957a07e458245df8bbe106420d89708bbf260c20e896e8bb7106c2d045d78aa220ac2cb45cd9296251c58a895084ef124413b846e8b97113410545c98d82013c387445188a224f22d5c37708b210cc17085aa8b8322c415388be876b234c226897c805b00b41da405788ee015a2dfc0f3189914e622f8538869b08fc1a64149804a0522165c30f0595124e23b849280af0a9c02b45bd80ee18621bac37518a916e619c8333093116de09888228b6700e4306439d8b660e722dac303110d16ce1af848c82c3037c0b0823889d7057c0ca4307860e067a24dc7e504821f5a212c45d0af211e443f412d853a04b43084409868a0f642044407880e1092210c4330b990e761ce8be687bf0e2418c43c184820d6a11bc45f046d0166069805901f50e3e0e2831906722dba1bfcb8d0b650a1e21083c0821f111c088409f821e027c0104279871e0e4413c41f3853209fc0f582bd03e60992097c3d507bd03de225849a81330aa40808477050d01964b6899f1342019448e8ae10b0a1404150809906fe1e5a04cc12f101a267c06884eb013216cc07b885c850f0a1c02b412f825e25b229cc0d504b23072097c9a10546019448e8235133e13ac57085850a0216cc0f1885c80cb14e43cb8235025e2034032833f133a0cdc42e898913320fd4219888b176514e60988235025e20321bfc99d046a0cdc4cc843306fe04c4406437f8cd2199c1bf88310f2d0dfe19b8999067e262417085390b021494239837706fd14e62398ae1091e247414b8c8e86ff0c7c192837f011614e45ae80dd12390266334866710622f641a0840f0132027c05d80bf148113ae14688e0846308c42758abb037228b2275c1b5036e2942118ca57159206cc598422f845e08c424c448184561262114c47308b203341558b9f0afa15fc2b684eb0902121c64082288b572f341bf85388b5310cc239839b082e0c0c24585150ad62fa22cbc2a90c21154e1bb804f0ca501fe03f8394895f06c4503446188c20934120874a88c3211c122874c84070a841208a811566080c57c4397895e2bb444781a91569082e1cb820a84770e7462840b181aa154c0af8461047602c42ac424786da165a0fdc1fb048e29f20fdc1f903f629e22d3c031029d168618184848b2f02645a943bf875e0efc2294595961e2ae42ca8211041e2cac26f8a868b2b2c3c55c81f91605149e0828bba89db09042fd44cb899613b455081b1145513b60db81ab1475132e52a8ac303522bca257c88f036206dc54e440d86ce10342bc449180e215741ab43d3882e0dea165c3c900560b2a1e8c4af094105261e3817902910ee60b98023099508061008c4303ed060e0c189f285d309145cb427787a60f440384247841e2aaa005c00b00d9060e0c18ada843b0dd410e41f389e213e20c1c179152503e61a581f280bf0ba402f80f90d9e0cf43688337180a060c0f1824683071b4424885b480bf03e436782eb00be03e413b887d17821f24368833d113a30fc0c1844710f213b41dc886d09d3090461542e981f21b3c175805f80be2e3a13bc183088e1b4414180f906160ba408885770a0215cc2ad86cf067a09dc14e82bd01f21b3c19e86d1066e078c29385b7049621a213bc89d115a09dc1fa84e885d31b3c175833d0da20e641cd85f7113211ac36b40f98da21684293825b0b2a165c17486cb0b4e03e42d542e9843e0ba45c745a182ce079a0c1c6d10306305c2d485a10db116a660b85a90a4e1b3c368833d066e) (ReplayFast.packedGroup 6 0x1674343862b046a16cc1f886b30ce210cc35883eb067215542ab86790d5d0fc619983350d621abc30685730ab610ec1f883f50d46095c27546798a4215b4170843198d610c22cec4190262167434c86738866222c339459d85460ccc19a86970d2a10ac30685b30ae615dc2ad850108760af41f883f5047e13ac3444583882e1832123c10f052604b413e8247064a160c36683230a6714cc19a83330d520a8c33c453388e61b2c37b86a9046a10cc15185331905160e13e812d08e30c8c1b0c68f02621aa2192c3230b9d091e087810b025a09f4123833506661b2436682f58dc21b6c371823506e62b8416485830af9091e37486c90d9a0d82087c29505ea180c0f0812d05ea19fc13e810f064a0acc123442b88e608d431583990cf6113434a858d0d2d091e199810503e209f4238824715c2032c2be842b0d2d091e14e8335020a11cc13e859d0dea19e44f8856b022a2e8c061848f085a02845ae82470c7911c6377870315c2105c36b857c864b0acc192442b8ada27c21e0c7050ce21c0a192c10503e210ac14e832507822b82192c32508c31bdc33886f4864b0a7408284730672045405b8685064910e60ef8460864b0a7411a86f70b3a1bcc06184330cca0b842be858109e6149418f832507060c0404582670c7a065c5aa442b8dde0c8e57082a10781043e08783330dba0c8c15986da86472b842be856d16421b8a087c1050dba10ac36d845f01ba049c04586e5053a10cc3328bd30b0213e42aa856b0a4a0af421c8323047e0fc41bc810f08dd10ae2398ae10afa15b459086e50dc60ce434685ab0dc10bd633f812d052a09f417a8b810d9a02cc3ed82b508560cf419f83370dd61c2c23880990df911c623889f10ce21c962ba89251226172e29885ca88e3246c03286650a5611c2385c70b0bc6253c33880648e1723ec33888fc8dd71f6c375845715c20dfc2be856d1642079441e4457916a19c445b442b85ea04b45c087db0d9a19fc13e842b085e115a37ec37f0bc613b412d87b688af08d42f186a8885f09f422b8335066610bc04c8679846a1bcc37a83990cf611342c6c4170b1302dc28d4457885e026437b86650afa19e411a442f846a178c377442b86c20ccc1f9c6dd0db61b8c570852b13e10d8635386e50ce20d8419c86e286c31b8436d823505c20d0c1b98bee85eb19fc14a86fd03c20bd21aec7410ce21cfa17ac1a5025a09f4392831b066a0ccc385829d03da1ac44f885770a021a1c12682bc83db0a742398131020216242c686950d2e27c42b58575097213c45d1851304ca099c2b3848f03da0d8c1ae836108ae10bc0928b7f18be136c01d842b07e60bd2392c27d0e160a740888687049a1acc1ad866482230a74239813102021a6433884330cca222c34b857d0b0213e42b5833909e6149434a826505c20c7c1bc81110e3f07f415e470b8d2204c435546fd8cfe04b413e86c9067a0cdc37c81310ec219c43af46f98fa619c43e846eb918a19c446146d78ada1832364c6a702621a3233fc12d0cfe2e042e786cd0c0608ee570857d08e61b243ea88c70dd223bc080833d066e238c11d88e88d93178c36446cd982e03045f946c992aa026440d467f852a078433f46c38ec604c43ea467f825a126c3748709053a09f433f82bd0482175a342c3990cf519fe27c8ba315c2175a331c69d0bb7032c2ebc2b30b9d126e24d867f0e85126e098869c825b04b4301812d170209f4178849b104623dc49b829f0482175c08582bd09f61ce419e833f147a269c4cb8b07136d175e47b8b81126e208c14f82b50166257427681eb04b611b458488610e720fd419f899689372e0413e85d702160a4c3688435047e03f405b80c109361af419e833f066e176c12086848bb724bc49089170bb624a221ac6c3086a0af419e833f066e28f433146c385420a8c3f2466389f6198c219899b131a2c1c4d444358d720a8c15e84f909f62e8c37e8459086a1cac19983350e4a1c7c51e8b070469175e5c087db056a02cc29a85d707411af637e82410dd5175e19e833f066e175c2e684890d0b23ac4728b1511b5175e48089291242175c48b45358fde1f5c3f2837f09da096c3dd43a18e161bac24486fc85e3207c4dc85cf0742033422c88f3091225640858735067a0cfc51e83371346264c4d989ad05c20d0c1b98534825b1a1409682f10aa20abc2db827d17821ad2331c4f909fe14845d1855b1842266c4c5892105c2198a35ac2af0e721bf415082bd177e13e404580a116021caa2dbc24d049222ea2a8cbc10e690bc6096868505e209f435e833f066e1ad42a889970b6e0af412688f68b6f26c427e8bb70aa6078c43045518d7a0cfc19b833d0d6a09f42a884f9057a093412482b3117515465d1855112a22ed42db46bd8e7219be385866f0b0a140435e824d0dd519be5da866e8d7b0a7462d46b5852e1af22a8c521174619944a38551129516de159892885e304b408286850e6a0cf408a82b30d7a173c12481e103c607240e186d118d209741cb412d8d0a1ad409685b705261b4409886b9067e0cf419b88071022205c20d82f0825b1a142db86850d6a19a419f833d066e04c43f78807102204b440b46b58262207a342c7ad0d020a4c3d486d10d0a1e6c2f3869f067e0cdc3c887a105e315441788bd08d0b0cf434f46818f5a1ea43bc827d0d02)) (q (ReplayFast.packedGroup 6 0x45405b82b316fa03dc093867481ef170c2e387710f261e8c3bd824105c211d40f5829903e60af41be8383020613e427d84e709e21484270856d044a098418f821b090e0fa45518401089203da093c3390666093437f872d0e421c3423a81eb024e01c4234846b15f62bf41768a00824f0694163829903d60ddc170824d03e60af41c1810309f213f427384f10a422edc1128261063e154c09d82f2813f04341498093021e0254096827d013e19d43ce87a70ef6105c1598771089a0a64274409f821a0a4c049812d020a043c04a827d0812027c19a82b3024e111c23581350ee21e743bd8241082e0a646154135849a1c9c20b83d3140e15c407184e30dfe0ba4386412780e20b1c393839b082e1cb4386830316422ee4188409f820a04b420481f104fa0d0408a80b7018602f409a84910aba111c234846b08c6027c393841707a615c427181270f2625241748918824f1bfc120851d1639027e06e813f013e049a09ac105075e311410a8309065618f2086c093025a043c04a81350672043411a844d0db2315c15c857518c21e4a15cc44d020a315c2ba853117860d4a086c093025a025408781350666015414a827d021a1b6420c82af0dfe090461582970b5a036a105c5c501b504361a2810505aa101c2d9833300aa0a54157844700e20d5c1898733042a09cc135810d0db2106451284cb040a036c0e88a97044618d209ac27d026a1c9c10582eb0d9e0a7e11a8c830aea14c456786a0841708d4226820b0a1e0f4a105c44d159e082c3c94135852a09f415c82eb066a0154393813507a615dc280829e826b1b3c20c805504fa111c224844b00e20b1c059855703ce0fac21d82b102ce0f941fc80db0a9a04d433b858707490ae613e872705720f4c2bb85010b5e0a7e2d6829e85731c9c20b844700e2124416082c7075e02cc27d829f8d42093415e829701b502ce28b856d18b9024e0878095025a09f415c8b810d9a10c419f833d066e0a7c14980b30fb60ad416e8813103a2064404861d082e0dcc04942dd85ba0d0c1cc844d08ae0f4c2ba85310416263c30c894888af248c391894c85bb255c0328931135604041cd81eb138a190214fc33d053e1f24409881d101214f4641429f867a2e0416e805f089a320c2b585750a4214c414f82411246082c48c429f883230ac14f8123124624642da892a85bb01944c8893105ba105c12082bd09fe156c21d83f503c6217a218c2b9025a1b345c0810f012a09f422b833908620a4c05987db056a13d43f887e7103a13b40f5844d08d62c2a27ac2350732144a218c4310f9220744048419190611342ba85730a62156c1a9843b016e0fd407e825b0f7910c65c08235089a13d436c84190861144e22686ff0e461c3222bc6bb170209f4393845709eb090437f4457882e08d4226843198560a7c37f42b988620cfc04a833d066e115c3a38b49021e0254149875b025a10a4085879d0f460c0c20b839b0f2609f408a80b7090a1e9c1a285b300fe13d411f824104960ae43b887510996117c117827708d2065227ac303072e11ac03882c70622145428f85210a0213d42da407f84e601fa22bc12d066e0cf419f810f012a09f42ce829508ae04c43f8880910322c842ba85130aa607943de459d849a04b419b833d067e042c149842902621f24404881908320ddc19e881306060cfc4048115016e121440e8093058e01c4234846b0a3b2c7c1768a0681270c0c170839b01260fd40f187bc88af04c44094431812a0d76350832182621aea087c095025a043c36689b50642180c41043218642269419e8736864311345c085cf048209f439b833f066e26544d782e104160c0c190410f86ba025408781e111590d760d28295021e2f0404a87ab048f04c4410410f8e6e0256096827d021e0a4c123833d066e02541ae851d086202745c086f908ae2b842be86730ada160c46f451d90ce19c4432443197821be409886730ec10d7619e847310d2238c209856b17462b842e782af17021b0a04ac12d021e0a4c123833d066e0cfc085827d06ba2e04366843100be11cc19180950a3a19c439284128a7b172c2ba451d8fbe19cc48d443188e6173c57085e30afa19b4452435d848e043c149835d0a3a2f04096833d066e09f429e812d066e0cf413e843106461cec339876a8a3b0d74096827d06490d76096810f0526091c19e833704fa0abc28e835d0a7b14f409887550ce21d4a1aec2af067e11cc13e841908620d7433987950f1a104c2b9855b08760fd40f1874e8863106419f847304fa04c421886710826200c2b9855b08760fd40f187b4886311cc405880108660b841f585550862155a29ec7bf0ce21f0228ec247021e0abc0968293067a10a419b833f08e60e7c13e859d0a3a1d0c2f3879f0f321e3c151860d07360c0c2b58575055a14844ea85b5023e14f228ec12d021e0a4c123833d0b3a10a419b84730c5609340988815101e206c1cd841318120c0c2d985750a3a0c4416381e300e211ac3dc84691879167631787c4848f043c149812d04fa091c157859d013a0d6e36d868d15c20a84124835a8b3b18c41f8c2af08e60fc42ce868b0d961b3c2d586d28b3b0abc23983230daa1bdc230843306720fac37985550cf2155a218c5210ada10c21f8c2af0649091e0878293025a11cc13e824717021b2424d86a50832) (ReplayFast.packedGroup 6 0x25944b78337073625dc1818b4902160a4c08a855f0852234c05b85df090a1834114897d0ad6173c2d98521055a221c091813a8113024438b80258112031401280a916ba2f6406e81e304b90316044802508da11ac2338105012209f408a81b705260abc2af81c304ba06140be8bbf16a2072c0ec836d07de031408680b2818b2efc05080550562035c08281cf018a036c32f84330ca1031602a80b7018a003401b83e308f209ec0f48127130e235c3c489810732113410e41cf8caa1962093c433024d070e0448631036f00940448603052a0acc0ef825c835723544c382250f0d04fe2a481a306320ea45f14135930e235c4c0897312d2113428d41218d5a025e38d87190de208d44168399012d0226012846d012209f404482930242096412b8b8503c21ab438d87190e0202cc34986c1026a1c4c19983350e221c3c2e4841707ea285209ac5a90b2e1c442bf8339176e154c38741218122022414981e101d503de07b8bb5105a173207bc909120e23e423b890a81d71ab405ac71b0e321c0437880990dbd0226012846d08d6119c048827d052a022412c8257016a10a4086833d016502d6085811518d2157c09980b703ce0ab419f8337067a02a409d80b5068a124403f83a708f612040ee40b582161f1c05a87ff0f12260442d897312d2048402780ea816b0ab413e80f7026a0da4115807f03ba10b421b8555027e02d439e413f8246222c4f28781009e258207bc7b310b219cc42940898122157c099802508d60224214810d067a08d4356871b0e321bc407b86de811302442af8133004a022412e81e30d5a1c6c38c86f10dbe08a41cd87110ce614da059c71b04361c62044c0910abe04cc012846d052a042c08a80b708ce1b3412d80bf01de31a405981e701520cfc19b833d0c1604d409d81cf03ae1444044898112f625cc2d08968811310cc467896b0fee242404489788277132c4eb807e826b04d44f285b9142504d609a817902e6270c24c8a96826b2d142dc81aa8267177c20c833d0e3104361ab85f50226102205ac7fd0f9e17ac3fc40b38f6621644238855107203dc42d4089873608a2012c089004a02445cd829317aa0acc0f0871b0d261c0437880cb0dbd0226044809105260094135810b04fa02d405940c9822a15841cb40b3852609a408582ad0166045205acbf70852084c19e83150e361c642d18c75043502ce2af83970b6631a40f1871b021a1c62044c091011225143ff81010122261c13e871b066e0cf44bd8973082e0e6c32081c3139502260488295016a024401282b5016607c46298b8501220a5422f8b8104fa02240f0813b0e2216a420b8713140e0cd40ef85c88113045414b833906660cf4387871302761ab438085a30d260b842198597068a030c08080c90afa1604117813509e61494045826504ce0c7c0f481970602020404440b381220a5405980b583c21c62059c091004a0ad46298b8501220a54084811308be2e0413e80b303c20e3413e813b0d260d5c4f480b5082e148c38840b383c204ec2d285a30d2603644f482d7082e1c4204bc52b18fd00960488025020a2d34095836906de02cc149812d012e02a438d409782562d340828bc5027e1974149855f012e072c099413f88e60a4c2af81b70b6604fa0dbc27d178204ea099c105022a0e5c09e803516c502ce0128105178a024413e81f10266197c06d80b2826704140f88c8f178a047413e82950206281452281a50266008c2608495010601d40de8ae6820706dc2e08225020607cc124863901b50926065862301b508964a180cb121d07ce49f80cb121506de3b982a70ed1049e3c08975119e17ac4bc409f813e2ab4488410f824e1c6a012c091004a042c149855f021e16cc109822503e62acc58c81b71489089614985b3068a042c19e833700fe0e5a0f9c10b0526084c2d980910abe07cc20c871883e7157c356812314d604fe0e58396821f024401282930abe043c09f833d038607ca087c02501220a4c2af810b044a043c38d422581220cfc054833d0f8e070c2ef8b1d0b7229aa087c2930122043c38c827d043711cc09d410f8abe2e04086810e825b21dc4418406821f1ff4155890e821b106411a86df0d5a1bc407bc399045100960488025052a078438d40b3821e235a012c09101660a545c281a5038206f407b8a0516322acc5228ae7004a01d426b808281ef0434093833d066e04b2059c091016603dc19e81c31632177c63740f784fa1c6436f87010d5a03dc04c8b810de102ce13e809f170202cc5bc4213868a0f620f9c5df163104fe4e4855f0dbe08d438c844d08322c6c58c8617110104ee36f823506ea1a4a09ac10109260492096c12d0fea16a43fb412d8bee16a448141278cfa1ab2087c9871302040c3c440f78e321a4c0818234816702cc07b8103021b17e43fe410398a60dd207bc7f9055224fa04fc44f013d02ce3b982a90e79027e10987dc812b03742e74093853a11cc5d0861105661bda048c09f067e024c04a812d04fa0c2c47a861b11ba0cf419b88e711da0e6c20b830305c203dc3b381310fb204145b08115016e12144788527185202445d3829701ba22f41248c2b057a111c27d8071058e02ca07bc6cd04dd027e04980950dd9024e04f8b4901262f0404fc0930c06024c0968105021e025413e810d034a0a4c04f83330672)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c01040a3808a0f34254407b805e028c05381db00f6066c1e680d1872a110c62140cf8672009408a838d07222e140ef8319006618dc23383dc80731f6c1d085348013024c0858a3d019e0a4c19c8055004a09f402f80c701ae03f4079800904d209ac01c81e70326075c0ea805b01a2073c219810318ee2e62081c60f064618a2068c47d062a0f5c28c8394807300bc09e85a70072016c394400981260154067829300be009419c80c704fa02c40858a3d01a203f4079800903ce28d40c9817f00b6040c265814103422e62081c70708fa0c541eb846f06ce0e5423d827303b903f6085811481af0c9437440098672031c02f84730216015402080a3001200640d0807b145e20cc12d80c10e6609ec1c580d10072132c20a812d08aa12342be856d18fe0e6411a4039807230dc18c40d185460a843e585330b9d033e149810b01260ce4058802504fa1b4406280c788be03545c78259005e3212062c2f10d7a10d2058c60301250256068834b01760dc42338b90812709f405880930936199c04a82950d920694343869102220c6c199833503d9025605880930cce126c012827d02621aac36485ef01960d142a2836108be150c067806a812702c4012827d01360ce419a82f905ee031404980950d2e19c434c409585ee0be419c87770ec61e6414e839b018e1e94038844708c62e7404a8b5e818f04145e186848127031c1e080930afa15b42c186e30bde032c1a2807108c2118c5de40c78e12198c37440c5816219bc34040b1852602c435280c7018a02c4085802504fa035c24d86c9026211c422f867300861a6419a860881af031c06280b10216009413e849b0d9211c422f80430c12033e19c83350d6219c435940c781620a4c35280c5016209f406382a309361b2409886730d320ccc19a842a818f0314058827d0d9217bc34340c58cce02c6149827d01620abc1f8835a81630abc13e85510d6a16dc34140438086011c5af409b820a026c00b8608813704143048541000e0054020863c812311cc2098224811302c43984081820211da012c08901220204012823f04fa26144c188d301361b343c2824f03c6215a04dc8d312fa035c2f587fb17aa1e12040c089067e009411f809104fa06a419b8081018e033c06288d5049e21640f2855f0bbe026a062c1a901120cfc0488337004a08fc040827d018e033c07e841703c2026e1a2855f052a10a406285b3021601fc04d40fd8352022419f8091066e009411f808104fa031c0678973119a08ac4b5824f08be214413b844701fa10640f2855e81fb10cc5e7837a819f033c46a897f0172043a067c0cf0206105c07e80b7017204d446588cf024e14fa081c98108e6040a07ec0f7119617ac4b440cf92e623342f5806481030cdc19f827d170231b45ea80fd010202dc149810f0abe177c067839b021a03dc06d87f2821b26040e188d081ef0e6c1a88485172a0e042b8848681b7232c0f98968819f25cc10988cc818f1e243c3877f0f0216a406d4081866e0c2c19f827d170231b407e80fb013e02dc08980bf021e314c08180810fea1fdc3f986010b410206629810307320d0c063821b090e15ac25c84f117460434080853b024a099c07b83010116065c32f8081019d06a619e8088821f261c4bf896712f210844b8410d928a24ec228848b1279040e4c08065021e25d206dc7890f0e1dfc3be8783097e1e0204dc0e913fe06a44f74089804a08fc04d8bd5012202243c288d3048a175a044c09101b6026c012821d056609f411f8bd50526022408281f103560434081822b0b0615ac5d18bdb036e22c2115c8cd048a241a112cc7f07320192044c7730f121e1c3bf8b210ad62e8c1598088843b009411f809b17aa024434986df048a1bc41578294818b157c2ef84290189026e04d8293004a024436f80eb17021a4c12781df0d81015e08080568437105c4b9893b119a04ce04c89068137024438b80db004a08fc0488133066a026c14a810b0d261b7c12286f10277079c44882ad17e208cc1b4826d04e20e54194832b03b9026e2af85df04fa31b407e80fb17d60a5405b8113017e034c09d821b0426197c330809a8437034c05f865d0cb6026a109c47303860e6429687f303e708a448241c380ca242c1cd82290ff104ee06980bf0c0a181c04dc0cf189e026c63c413384fa1c6438d87130ce21c42087c4331112160a06dc0250122036c38b829306660ce411f827d021e2f5415981ab021a314c09981c3027606de127843882070a5c081413b919616ac45841338ee61df43ae87810ed20b84219845900ae0e0c5e6410f852609f436f87190d5a1c0438d870f021e1c4c62981010b2e0b84219857d0b0213cc2b6852504ca0c7c0fe83791715036e04887170122009414a823f01b62f5415786df0d260914378410d836e1e2206dc091004a0a54085855f066608fc13e810d027602cc36f81330e361c4c1a285b30426091412784330de21b0406d847b07f613aa0e1c8cf048a24220dbc8d7048a244209dc7890f0e1cf43398780821b31b45f58133024103762f585a90469036e0748a18818b03a44f040898ee62ed43b44025804a03145e08088804b031404880251282261430187850bb6234a06bc8d312fa0ed41cc85eb17161e142b58b81174620b42e740c5812200944c287fb130609f4044833f067a) (ReplayFast.packedGroup 6 0x119c1b840b1838a051402f406582522aa202fc55f016202cc05a833d0d9e0cdc02f81310eae1d540328752816b02d402f868a816b04c4059c0b100be027436787c50d4a0cf419b87bf00ca1f02058c0b100be1d6a058c00902622ea43e440af82020a92053c28d1929028e55982171635019636885a9086614fc03240a180121b9a032c2350abe1b4404e87c30d9e22a41518473067a0cdc032889f0b3e12745f2409f90522e0204ec0091751026e024822c8133026450d81b914bd02660da81b3143d025e02d8b98812b2e3c5c085bf0231024e3f183508123113405c84a680b7016c425408985a21ac203dcb7d09ca07ba005c013001501ae011876c80c7002408d4061853a0dfa02ec009071d015e13f86fa80ab0dcc15484730732033422c8343073e2d3c066834302020dcc1708365070e12ec18e8ab6809b159403840478bc6173a022c39b05920dcc2268bff069d00963ed809e801300940558008805b1fd43ff87f30fee1fe425f87fc801301140168c05005a0114004802504fa011c02683410142024404f806b00c2015403f8c5300ae019c20b8583021a036c07b856b016e2e8c28d882d089a22c202bc7cf0fe61fe43fd844d0b1a14b202ac94311aa243c02b87fc809b011c0168009004a018c02e833505fa0bdc02a804d052a028c075406b930e260446b89110ffe251403f871c80cf250446980990b9d01864b88973119a1fd4099893a809b01545ec80950b462f82023c02d008a002413e82930abe177c02383350c621ab438c804d046a1c3c090889301ed013603f897312be01944668473045214b44498906808f0a4c022802d004a0d0403381e6808b0cf4022802d018228f408580cf05290116022811d001200940168047052a013408980bb016a0ccc19c807a809b011c14a80cf0059011e13e8009008a00b419c8333008e0a4c2af8061009a1c62030c339018e0092026c419012d011e4c1898512ca234c4be897708e60dcc296834305c202dc5f78b8f0b9d00b601680090d2501160168009004a01140238345182e151451e846309521c52023c025001200b4022833904fa011c14a804d0ffa1fcc3e787f918a614b405b80ce809b0ce420780bb004a00bc05b8bd9013a0ccc004827d009a314c11a852d0e1d013602a865b17c1011e0048025005a011431886ac808b011c39e402d805a0224022804d01c2002401280610a8a024c38886df0e360e6c20b82290b521bc403587128127002438b4089808a01340708009004a09f438b87110dbe1ab404d83350e26037438d406b88be010c19a806a80ff0e64335404581c200940238061068a151416a833900d62dec00a8017008a010c2bc846308be116c1828357022608542068425082218fa030c0e1001209f4059404d805a002438c40478672026a004c02d00fe024c030804d008e002413e80890d761c3430987270e72040423a89f10ad615dc278850104ca0af40f481eb04961bfc363845f04a9028e06a8c87171e09645ac810e81130134030804706660222050cbd901420d02030c603008d01360238009004a09f4149807f009a1cdc39c86d90e4e10640f3825b00ce0b6c3908235089a162407b404d80fe0a4c0858047001200940268333067228f402a87370e7216b436c872d0e4208d420c8c83089a0dcc2ba84830a620fd41a986c7016e018402d883280ff0024376404780120d740238009004a09f404d833905f201fc04980a30ef61d9c3ce89f1056615dc3b8850105323242051c339020a19d4376870d0e4e10241ac80710566093420b8b7d08d616ec37f409380121cda03fc02501360cd402a82eb008e002414986cf0e6e01fc3b3829f0562082a03fc009008e009404d833905d60a4c367873708520be419a81050dda093414f834500e201fc23584630191011e00487388073106420e880e80130024016c0ab00490026016829503be00b401c811303e2009404980b100120cd40488b7d0666030416c80ed01e600bc14a82b50fb62dc439780a7002a011c5c2857b037a192c05184a91376271c4e489d7138226f40fc814c8147119423183e3081900e604980b1001200b4012857b170a09f419a80910666130c05780a3056a045408381ef0fb600e41f981fb085e080c17d84170fbd02be05782f08147009404980b100120cd40168091056a0a5408a838d01e2119c12d816506e20cbc19681bd03b9024622f80d5190e2e3c12c80a3189e044c5b8819b01f20342016c09300120cd419980b104fa042c1498a3d005a017c06280d7083202442b58ba315c214cc17a402d804a024c004829301fa03cc085813a801302c4049802504fa0154004834100ba0be417e82f71472040c01680b701e603b40898295021e1f6c15a8b7d007202bc1f986850e1610bc27687e0821f117c643846f06e22e6426f8389079a08dc0ed819e805b040c049802500120d0417c8a3905ee0bf402e806305d601540588b8f0fb60ad4016855908de0efc419402d81e2119c235837113b203e44df89d3138e10f4103802c8207024c01280090682019c14981e6801302c40498009011102be11d85ce81130ce40128295019e00bc08980c1017601ec15a808901e62e140de81df16e21cbc0ee8103015e0f7c254410386ce117423d40898672077c053407b81da03cc017805508be321c044807b0146)) (q (ReplayFast.packedGroup 6 0x11b427d86a7164a15b431583f50b0608d404486ae8243095c587824d0d4d0406045809d06c204c435d80cb0d4d0366098808b8d421a4c022c69f0012028c022808b0d1e0acc34382a30d1a0a3406c81010d22042c15689cf164e0ccc34c8433165211ec09080148203011419980450d3e028c34680d906721a54146869908661994170857d0b0215b42928c6b18fd0366045868f0d3e028c159868705461a34146804508e6106419986990866123c2be85810b0a13cc2b685250a020ce434a82e1063e0e0c1bc8ba5002a1a4438f826481171a34045869109120274343408b8d3e2b842c0855b008a028c199869908660fac00a40458d1a1a7c0518697082e002414685830ce215ac34c8ba3066a2b8434a868f008a0acc11a86870546022c08582ad08122c9a045c69f01461a5c2c1856b174611cc570868f05661a1c151848f085a159c1af836308be19c434c83350d2a15dc28085730ab613c425c841707361a4408082650a7604940f4830101160cc41b6843b057a0fd411f819b0d11015e31980d88037006c0d68056829b054455081b30299054628381ad029b141c51d81a71455006e00d8a42828b2b0c52a81b3164d04ee58981b11485034631380d08223102c088410d962605c456e40fb82360464017809280af2a7451b81b315c9006e51b81a7144d003e02b8009001a027408c811b0212003c00d833d01e71b2436f401b80ae06241fe800d00120464084811b001e02dc04e846908ca06040c9801b01e609dc5fc855716ae078c37086e30d920d44468405780ae02ac310405781f6051431081c7067a12f402b87491072027409d4057828a00245ad810d00ae086207dc00d01f6051e0698016828b00240a28117097a02c208bc009022d051619e862081330264324414381f2046a0a0c28f05022322033c0df00cd04760498118821f043c08e413f82da27d209dc1310f6104d6004834c82670d2404140c784b611ba04fc0bf013e12a4063412d8882310a095c1cb039204aa094caeb163e06c452440c381860b5a093c1a5080904860d28706823b069409f4117834a189208ac1a508f9017e0d285b280bb017402f40c98192017a089c1a50b4d04460d283ce821f069461c410d834a0542082c1a518d1040e0d2869a81ff06942a540fd834a300207cc1a5188d03de0d287e881e7069443540f1834a3032076c1a5180503ae0d28b6881bb06942a440db834a055a06cc1c100bd035e0dd805e81a306940a940cf834a068a057c19d00bd028e00480a3008e0cf419b80af130a25bc4c18977013a0e6c23980b916b603fc4a085fb019d02be05180d10f561ea405782a30f520cf43cc839b08e60cdc3cf800901722d6c07f8777019f033c2b58c3101ab078402f40d181a2027412340d1814604c4057809d103d02be1cf8337067a0024239809d01722d6c40a880f01fe1fb4181828303c202ba067cba3073902be1cd805f0852302420989d1098d028e05180470d39028e38b8131013a1ada033c2ad1875011e00d800d008e002405080a3130a260c4be844d012a173c03382ab17b6042c2be811716ae02dc1a98965067e1c5a04ac00908be0252051c0a1001202bc2e78b81171e02dc05180cf0e6a08d439b8399089a0a8c2398b92819f0024051828d0e6902be05789b9091202cc4ac40af8012033c4da844d073202bc5ad895a819f12242f18b5b12a9011e30187fb008e027441040478c06006c050881b0012011c5ad85fa808f033c023881e819f2e3c40f80b708e60a3464540cd95ae28245918b2503fe2c9a04bc16f083d003e00780968193003c14340c7801e2bda03cc00f00f1031600782d28183003c61440bb801e0362053c00f104d028e0078828813f003c5cc4093801e2d62010c00f004101965ab809280af015c0da8065140e05a44fb406582ea05ac56a4057813e01940b78057156901960328a96813f27bc032c1b913b628840b78a2680af06d40dc8a268073028c10682091589006601c8018803b0bb41dc4019903e106c40840159792017a006c00d0c0a02cc31c85a300120eec09e83af067a07840f1864d00be109c32b85f1050a051c20d8abc801b019402b809d003a003400c80150176027c06085b1190e17a405385d0818317a42f2824d051a0af427d856d0b06177419e8590813f04c405d806500ae0274004813d0286027c64380c10166187c32280a78482029a060c25f04fe0ad45818ab90b2a08142358b2a813f00241dd8141027a0ebc04f858a817700241dd8141027a0ebc2cc809f867a108c0584057813e027431a865f0c3600240a180b30c8e0ad402b40b380122d6a04fc09d0bda197c0988c870b890196004814102860a5c13a80650c36197c3238057053618d464785ec80cb05040a18009052e09d40328639054e0aa431182b30bb101960a0814300120a5c13a82a305420a742ea82b30c3d006e00d809d0fa9006e00788f50012185400d87630dd20cfc032833711b223bc47988e906e60d0c1708bef0b9e027c5c7401f81a6118c23584a901f5006e09888d2802f003c00480b9023602fc5ac400f8616005c007858e802f002400b810516b607c200bc5a50262164a007c3ad077a0b0451c8453001e007c00d80170012046c5ad80b30b3608040ab81df02a902e60048118816b2c0c59581fd161d02ce1a382c301de) (ReplayFast.packedGroup 6 0x6c31080d715e20104018806d05f22cbc17e8b3105d60434551818b0ad2136c59c82cd1519001600280090251002e0e88adc800b00245388abd14a602c40028a0f001200ec03981c9038e2c9c01a8adc800b002400280b1157a006c17e8193038e01bc005806b15ba038407b803f07d202bc0e48539164e07d4582822302ba1344277801f162617840b48252803f00240c9801b0ac5001600480b1157a2cc401c8009005a2cbc5988a530162001450782ed155e127c2678a9f003d001600480b1038e00240168b2f057e2af459883c714a600a403980b1026e006c56e803f153e052c26684c5000a15bc0568059162617fc10785e1151a2dac01781a1004100b60048b31003600cc0168a0f05f2063c2b1402d80122af400d8179005a127c25084cf098a2a7c0a48add02fa1882016c009157a05e4529803b0052014c175801b00e6011c56e8a9f005a133418d8495170e0d02023c009008d00ce0048abd16620f1c529802901622c4c0bb8033141e007c0048abd162605dc1e3802901ce052c1dc8a8d0bfe0bac131403380122c4c55e801b00660be46168add0296083c2ff82631519006e00480ab0036283a02ac03b024613dc09c4047838e02c201cc16d003f071c56e401b8012006c538801f0162071c56e803f03922c9c0e68b37157a294c039803582d6011c20f402d807e023a00fc009003e2a3401a80d503c6053a00fc0090fc5006e0e5800914a6029450780b101aa078c0e880eb15ba2cbc00e806116610066004801b014602cc19f809d067a046408d8079066e02ac05481e3038e072403e81050242033c04c802502460ea41d882330032157453a846b00e208c401682b7141e060c5298add00aa2cba00dc05d039200240908621001e095c5ad809d0049003e032805d007200340048115023604645ad809d003604245b2801f0c42117c0b080fb018213ac1eb8135001d019602e803900bf0024058405d80be00240038627023618ec08c403980ba071c310800d00121324032803903ee01e608c8b5b02122e240674039825600e4004805d038e188403c800f032901e607b854716b6009201cc12b0012001c264805d0392071c310800d00ca00e40794065801211a423181950a0a03ea01cc03915722cac1088b0e80bb07240e681cb0c42002431981bf0c5a189c06d80fd075604bc17f805d06d601941988aa7068101ae1d583b307fd019e06c88bf05122352032c27901b901861ea80d080bb2d9408c405b895601aa02ac3c500a901660c786208027064431040118022004c1db80ce80430034010843f08be019a02ac2ed0201012605d823c808f134c25a8ae2803f193c012814d0a0d001e004800d0142007c12d825908da119c235807f0c06001c059807b004a0ad408c811b18c6005c1c683930212041c05f80ef088a011c1b883ed16ee0b9c0328049021e032418c83e10d8a04fc0924049801a1884064805c800f00245ad800d028e007c12c8603056a0094003804d008f096c004833d01aa03d425e8120800f007c12c80070c9e02e2003c0b9003e0034233807f08d611b412c825b008e042c0128017020e0424085838d001a0284004800701a60dc416f82e500922ddc02a828d1656293456b89cd164a282422683b907ea0bbc424885f17de1eda02ac0b700aa1f643d887cd0f9614bc030405580aa04fc1fa8ac1164a2d04284847f167d01564228835108220dc02a883e803f0034023800916b6046404e811b002e0e3408480d300b631ec02c801f013e01e422f8465025a193c0128091017a013404a80b507ea1afa05ec025017a232c3f98939180e241205ec0b5016f20ec46088dd11660a0c03040b5851a02d2048c091122e251c46d84ed12cd02460128091012a0fd443088430f762134244884e812b002459282bb162d024646a88590ffa243c1fa824314d101fe0048a2880cb004c1728b770681013638d8009013a1ab402687110122025438b86f10e3208d403f8459055611cc41683430afa019438783350e260c9c08f85d2812302dc11a82b3012102de15986ad009a0252048c719012202cc38040918d5a1c5c38d804d0e22024404083350e25024638787170e22105c38d8473012a08d405b8b8f0116024436f40b786e61c6c23980b7070a113436f40958e3600242d180a10dbe022c04a86f101962d6c380409581be029a026c3390e1e1c5c38d80090b460ccc38c871308e60b84445850d012a08d406180a100c6022c05e811d06ee16ac2a980110de21b0405d845f02c6095c1aa823916d6013204ac3330e261c6c38c83390e1e0b8438b888b0a520d0c1b98bef0de20254611808a81bf117c06f82e318822d7a089c7210d8e013c04540f5820a044c07a41458516036209fc13f15be05ac508413f82f204fa092c125158104a60e580b0824b2a540b989ec8243051409081b9036a28aa090c6431571006e00d85f280af0e5c094812100ae12bc2bd8125146e06bc5214125836206e457240578242015c092815103622b440e883c314c9054651b81af027700245214125824207fc02bc397024a06c40dc8ae900ae2b92092c397148e28dc02b81af027504865768a4b035a0024589410187ce0fe4176854f0946135206cc29118e50226045809d0cd20404045809d001211d414180d90d760a7405181210d46094458782bd08d6))) (q (q (ReplayFast.packedGroup 5 0x2cc35582b50111000e026809d009e0034003808b00da1b241908131051a09342f582350086003c351800308d611b403883e10106026c0344003800e003422f800300de01d40628044801f003410f816704ae057c0078003002e01a401e815901be13341868495010e04ea021c00d08be010c034404f809e0206003808a809f1c64098809d0d71011600a81130b92013c0224015802a020400387930262027440440158166026404e809f012a005404b86ae802b020419b8014812b001c04080a30eea1e2c1418671012a0cdc34a409f800e0cf4199808b0102005609880148133001c04087910262027440340978262020604e87f3012e257c04c809512d2259c4b285a912c60204059893881330cdc3874097867a1c3a00ac6af012a0cf44048801100a19c4141828f002a1faa04ac095013a200a04ac961000e04c43c64091861e0bb4030408f808e0c3c0104009801212da041c009030501fe004812080f7002432940798012050a03bc009019901d60048c2680df0024072406d80121322035c009154d01a600480a680cb002451940618012294202ec00915b5016e0048a4e80b30024536405380122c8a023c009141501060048b2c8073002456c403580122cca019c009151100c60048a08805f0024506402d80122cd2014c0091621008600489de803f0024545401b8012298200bc00915a5004e00489f28017002453740058012278a001c00914050006004801b00022c9c001804c8003002400081d7166d000e0048001166e07640e981cd14e22b745788123007e01dc001808d096612c424b84d90a0606641d1829902b9000e0048001166e006c0ec8a71039a2bc403b81d315ba00fc31081670b7a02341f384b31662125c00982211625000600480050036000406b8003141e061c31040038012001400081c715ba00f406b800b003618840c2818916262cc407481cb0392025c5388b2709a60154251800300a100060048af10012000400b8a0f0806006c3108a53004601d409940018012001400b8a0f0016006c0c2818902f62c4c1e58add01d200f40ad84d30946022c028800118da009c1758b6f165d005e0048005030e294c00d8621006204f400f8a710082005c034401f801201d4010800480170024002801b02ce002c538801f0c42294c06b807315e200865bf84dd095a020c043802b061a2a6c597401f8012001400f802101ae2bc2010c009001629c400f8a0f00b6294a00fc16700361882005c009000a007c507800b07aa074456e816f16260634031400b8012007c5078b3102e6002a00fc00914a600240b380050036188406b8af100ea0744004800502ce) (ReplayFast.packedGroup 4 0x8c00083db0012004c00a800f002e004401480e902de014424f84cf153e049c01a401780760bb40b983f709a6128c02880e301f200ca009c00300020cec25e4011830a03c2000c009000a003400080110206005c007803d00260bb4048800300c202a400580730042072403b8123011a041407f84b3003e0b3c01640218206003400280090002005c00982ed00c2000c054800b00e60244013800f007a059c0c2802901d20f440284013800a002400681030002004400b800f00b601040098002802f005c02d80390772010200bc0030152005c165850b094a0084005801b02e61352010c0730791005e03081ff00c9004e054805900e601540e480528023040c0008005001a004411f806300d603a407685e717ae031c0824011802e045a004c17b022d0016002807b00f20022002c0250222008401281cb000a01cc017802b038e07240098031007e048c04684b3092e004407880828057078c0014025801a0084000808f038e004c0068047005607240e58031000a00fc0398123058a0212008c1cb07ee0012006c003001a00dc031400d808602a404e8063016602e400686330bfa01f404981c700220724025807f00920092021c3170979005e02f818500ad003e009803905da0172003c067028a0502001c09d009a000c04080e10262)) (q (ReplayFast.packedGroup 2 0x35400140058156000a000c00100060cf425e40018002006402f40018002002c002800900ca003402d862102ce0624030813905da0f9c1e28226800300040058005001a016c008806105da0cfc00a400b80020014004800f001600460c480f08017003400180a900b2002c00e801a801f001400681030076) (ReplayFast.packedGroup 0 0x30166001400380008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16956 : (runProg 6 (evenMask 217) (s16956,get4 s16956 0) p16956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h87 h88 h90 h96 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u128 (R u104 (R u88 Z2886 88) 104) 128)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s16956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5277,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1314,Z6829,Z1314,Z1314⟩,(R u49 Z2688 49),(R Z4368 u127 127)⟩,⟨⟨(R Z244 u70 70),(R Z5465 u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1521,Z7249,Z1521,Z1521⟩,(R Z3179 u64 64),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R u45 Z634 45),(R Z5661 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1890,Z7695,Z1890,Z1890⟩,Z3619,(R (R Z4849 u8 8) u96 96)⟩,⟨⟨(R u88 Z1022 88),(R (R Z5778 u96 96) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u45 Z2309 45),Z3884,(R Z5014 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5309 u120 120) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1365,(R Z6932 u70 70),Z1365,Z1365⟩,Z2779,Z4472⟩,⟨⟨(R u87 Z346 87),(R Z5492 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1579,Z7415,Z1579,Z1579⟩,Z3352,(R (R Z4750 u8 8) u127 127)⟩,⟨⟨(R u16 Z730 16),(R Z5685 u126 126),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R Z2018 u40 40),Z7764,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3680,(R (R Z4875 u8 8) u127 127)⟩,⟨⟨(R u87 Z1082 87),(R Z5827 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u45 (R u43 Z2395 43) 45),(R Z4008 u8 8),(R Z5040 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5346 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1414,(R Z6988 u70 70),Z1414,Z1414⟩,(R u113 Z2934 113),Z4528⟩,⟨⟨(R u78 Z498 78),(R Z5599 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7463,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z3470,(R (R Z4789 u8 8) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5713 u96 96) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u104 Z2098 104) u120 120),Z7810,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,Z3739,Z4930⟩,⟨⟨(R u88 Z1132 88),Z6318,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u113 Z2521 113),(R Z4116 u126 126),Z5215⟩⟩,⟨⟨⟨Z181,(R (R Z5417 u126 126) u127 127),Z181,Z181⟩,⟨Z1487,Z7086,Z1487,Z1487⟩,(R u107 Z3041 107),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z565,(R Z5626 u90 90),Z565,Z565⟩,⟨(R u43 Z1789 43),Z7558,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3564,(R (R Z4829 u8 8) u90 90)⟩,⟨⟨Z970,(R Z5754 u96 96),Z970,Z970⟩,(R u43 Z2222 43),Z3847,(R Z4984 u90 90)⟩,⟨⟨(R u88 (R u87 Z1230 87) 88),(R Z6727 u70 70),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u113 Z2558 113),Z4228,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5284 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1318,Z6848,Z1318,Z1318⟩,(R u113 Z2713 113),(R Z4434 u90 90)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5471 u96 96) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1528,Z7258,Z1528,Z1528⟩,(R Z3184 u64 64),(R Z4735 u8 8)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5665 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u109 Z1931 109),Z7707,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3637,(R (R Z4855 u8 8) u120 120)⟩,⟨⟨(R u88 Z1028 88),Z5790,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u109 Z2322 109),(R Z3973 u8 8),(R (R Z5020 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,(R Z6937 u70 70),Z1383,Z1383⟩,(R (R Z2784 u120 120) u126 126),Z4486⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5498 u127 127),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1588,Z7435,Z1588,Z1588⟩,Z3373,(R Z4772 u8 8)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5691 u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u104 Z2025 104),Z7773,(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z3707,(R Z4883 u8 8)⟩,⟨⟨Z1101,(R Z5841 u126 126),Z1101,Z1101⟩,(R u113 Z2507 113),(R (R Z4036 u8 8) u120 120),(R (R Z5052 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5357,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1419,(R Z6996 u70 70),Z1419,Z1419⟩,Z2953,(R Z4552 u127 127)⟩,⟨⟨(R u43 Z519 43),(R (R Z5606 u90 90) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1742,Z7479,Z1742,Z1742⟩,Z3495,(R (R Z4800 u8 8) u90 90)⟩,⟨⟨Z906,(R Z5724 u127 127),Z906,Z906⟩,(R u109 (R u107 Z2140 107) 109),Z3769,(R Z4939 u90 90)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z6538,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u49 Z2528 49),(R Z4120 u127 127),(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z188,(R (R Z5439 u90 90) u120 120),Z188,Z188⟩,⟨Z1494,Z7132,Z1494,Z1494⟩,(R u128 (R u124 Z3089 124) 128),Z4628⟩,⟨⟨(R u16 Z582 16),(R (R Z5634 u90 90) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1833,Z7590,Z1833,Z1833⟩,Z3574,(R (R (R Z4834 u8 8) u90 90) u120 120)⟩,⟨⟨Z991,(R (R Z5760 u96 96) u127 127),Z991,Z991⟩,(R u107 Z2234 107),Z3868,(R Z4992 u96 96)⟩,⟨⟨Z1254,Z6760,Z1254,Z1254⟩,(R u49 Z2588 49),(R Z4246 u126 126),(R Z5258 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5290 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1322,Z6858,Z1322,Z1322⟩,(R u113 Z2725 113),(R Z4444 u90 90)⟩,⟨⟨Z328,(R Z5477 u120 120),Z328,Z328⟩,⟨Z1537,Z7269,Z1537,Z1537⟩,(R Z3236 u64 64),(R Z4740 u8 8)⟩,⟨⟨(R u109 Z660 109),(R (R Z5671 u96 96) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1964 u40 40),Z7736,(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z3654,(R (R Z4860 u8 8) u96 96)⟩,⟨⟨(R u88 Z1033 88),(R Z5806 u127 127),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u109 Z2326 109),(R Z3982 u8 8),(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5325 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1404,(R Z6943 u70 70),Z1404,Z1404⟩,Z2790,(R Z4500 u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z5588 u90 90) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1612 87),Z7444,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z3384,(R Z4776 u8 8)⟩,⟨⟨(R u16 Z783 16),(R Z5697 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z2048 u111 111),Z7787,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3713,(R (R Z4892 u8 8) u126 126)⟩,⟨⟨Z1105,(R (R Z5852 u126 126) u127 127),Z1105,Z1105⟩,(R u113 Z2511 113),Z4054,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5374 u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1430,(R Z7004 u70 70),Z1430,Z1430⟩,(R u124 Z2986 124),(R Z4562 u96 96)⟩,⟨⟨(R u107 Z545 107),(R (R Z5611 u90 90) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1768,Z7491,Z1768,Z1768⟩,Z3503,(R Z4805 u8 8)⟩,⟨⟨(R Z931 u90 90),(R Z5736 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,Z2177,Z3800,(R Z4951 u127 127)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z6585,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u113 Z2550 113),Z4206,(R Z5239 u90 90)⟩⟩,⟨⟨⟨Z193,Z5447,Z193,Z193⟩,⟨Z1499,Z7141,Z1499,Z1499⟩,Z3105,Z4652⟩,⟨⟨Z599,(R (R Z5642 u90 90) u127 127),Z599,Z599⟩,⟨(R Z1858 u40 40),Z7601,(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z3589,(R (R Z4839 u8 8) u96 96)⟩,⟨⟨Z998,(R (R Z5766 u96 96) u126 126),Z998,Z998⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3876,(R Z5001 u127 127)⟩,⟨⟨(R Z1304 u90 90),Z6790,(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2628,(R Z4274 u96 96),(R Z5267 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5297 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1326,Z6878,Z1326,Z1326⟩,Z2749,(R (R Z4464 u90 90) u126 126)⟩,⟨⟨Z341,Z5482,Z341,Z341⟩,⟨Z1573,Z7408,Z1573,Z1573⟩,Z3324,(R Z4744 u8 8)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z5679 u127 127),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1994 u70 70) u110 110),Z7744,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z3674,(R (R (R Z4866 u8 8) u96 96) u126 126)⟩,⟨⟨(R Z1063 u23 23),Z5817,(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u45 Z2335 45),(R (R Z3998 u8 8) u90 90),(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5342 u90 90) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1410,(R Z6962 u70 70),Z1410,Z1410⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4514 u96 96)⟩,⟨⟨Z475,(R (R Z5594 u90 90) u120 120),Z475,Z475⟩,⟨(R u16 Z1631 16),Z7453,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z3460,(R (R Z4782 u8 8) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 (R u104 Z2086 104) 112),Z7792,(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,Z3722,(R (R (R Z4903 u8 8) u126 126) u127 127)⟩,⟨⟨Z1115,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1115,Z1115⟩,(R u113 Z2516 113),(R Z4084 u96 96),(R Z5204 u120 120)⟩⟩,⟨⟨⟨Z172,(R (R Z5380 u96 96) u126 126),Z172,Z172⟩,⟨(R u124 Z1449 124),(R Z7031 u70 70),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u43 Z3018 43),(R (R Z4576 u96 96) u120 120)⟩,⟨⟨(R u107 Z554 107),(R (R Z5621 u90 90) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1779,Z7532,Z1779,Z1779⟩,Z3519,(R (R Z4812 u8 8) u127 127)⟩,⟨⟨(R Z957 u23 23),(R (R Z5748 u120 120) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,(R (R Z2203 u108 108) u110 110),Z3828,(R Z4964 u126 126)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z6622,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u113 Z2554 113),(R Z4214 u96 96),(R (R Z5246 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5453 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1515,Z7194,Z1515,Z1515⟩,(R u109 Z3150 109),(R Z4672 u127 127)⟩,⟨⟨(R Z615 u108 108),(R Z5653 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u104 Z1876 104),Z7689,(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z3614,(R Z4843 u8 8)⟩,⟨⟨Z1005,(R (R Z5772 u96 96) u126 126),Z1005,Z1005⟩,(R u45 Z2299 45),Z3880,(R Z5010 u126 126)⟩,⟨⟨Z1309,Z6803,Z1309,Z1309⟩,(R Z2652 u60 60),Z4340,(R Z5271 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5278,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1315,Z6839,Z1315,Z1315⟩,(R u49 Z2694 49),(R Z4422 u90 90)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5466 u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1523,Z7253,Z1523,Z1523⟩,(R Z3180 u64 64),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u45 Z638 45),(R Z5662 u127 127),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u45 Z1892 45),Z7697,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3620,(R Z4851 u8 8)⟩,⟨⟨Z1025,(R (R (R Z5784 u96 96) u120 120) u126 126),Z1025,Z1025⟩,(R u45 Z2310 45),Z3885,(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5312 u126 126) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1371,(R Z6933 u70 70),Z1371,Z1371⟩,(R (R Z2781 u120 120) u126 126),(R Z4474 u96 96)⟩,⟨⟨Z348,(R Z5493 u127 127),Z348,Z348⟩,⟨Z1582,Z7419,Z1582,Z1582⟩,Z3357,(R Z4768 u8 8)⟩,⟨⟨(R u16 Z732 16),(R Z5686 u127 127),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z2020 u40 40),Z7769,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z3682,(R Z4877 u8 8)⟩,⟨⟨Z1093,(R (R Z5833 u120 120) u126 126),Z1093,Z1093⟩,(R u49 Z2495 49),(R (R Z4010 u8 8) u96 96),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5350 u90 90) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1415,(R Z6992 u70 70),Z1415,Z1415⟩,(R u113 Z2937 113),(R Z4540 u120 120)⟩,⟨⟨(R u78 Z503 78),(R Z5600 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7464,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z3488,(R Z4793 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5715 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7812,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3756,(R Z4933 u120 120)⟩,⟨⟨(R u88 Z1136 88),Z6334,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u49 Z2523 49),(R Z4117 u127 127),Z5216⟩⟩,⟨⟨⟨Z182,(R Z5431 u90 90),Z182,Z182⟩,⟨Z1488,Z7090,Z1488,Z1488⟩,(R u128 (R u124 Z3079 124) 128),Z4596⟩,⟨⟨(R u16 Z576 16),(R (R Z5628 u90 90) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u107 Z1819 107),Z7584,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z3566,(R (R Z4830 u8 8) u90 90)⟩,⟨⟨(R u87 Z979 87),(R Z5755 u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,(R u43 Z2224 43),Z3854,(R (R Z4987 u90 90) u120 120)⟩,⟨⟨(R u88 (R u87 Z1233 87) 88),Z6739,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,Z2574,Z4232,(R Z5254 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1319,Z6849,Z1319,Z1319⟩,(R u113 Z2714 113),(R Z4438 u90 90)⟩,⟨⟨Z300,(R (R Z5472 u96 96) u127 127),Z300,Z300⟩,⟨Z1530,Z7260,Z1530,Z1530⟩,(R Z3232 u64 64),(R Z4736 u8 8)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5666 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1939,Z7710,Z1939,Z1939⟩,Z3641,(R (R Z4857 u8 8) u126 126)⟩,⟨⟨Z1029,(R Z5794 u126 126),Z1029,Z1029⟩,(R u109 Z2323 109),(R Z3974 u8 8),Z5021⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,(R Z6938 u70 70),Z1394,Z1394⟩,(R (R Z2786 u120 120) u126 126),Z4488⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5504 u120 120) u126 126),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1591,Z7436,Z1591,Z1591⟩,Z3375,(R Z4773 u8 8)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5692 u127 127),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u104 Z2026 104),Z7774,(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z3708,(R (R Z4887 u8 8) u126 126)⟩,⟨⟨Z1102,(R Z5842 u127 127),Z1102,Z1102⟩,(R u113 Z2508 113),(R (R Z4044 u8 8) u126 126),(R (R Z5053 u120 120) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z5359 u120 120),Z139,Z139⟩,⟨Z1424,(R Z6997 u70 70),Z1424,Z1424⟩,Z2964,(R Z4556 u96 96)⟩,⟨⟨(R u43 Z522 43),(R (R Z5608 u90 90) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1754,Z7480,Z1754,Z1754⟩,Z3498,(R Z4801 u8 8)⟩,⟨⟨Z907,(R Z5730 u126 126),Z907,Z907⟩,(R u109 (R u107 Z2141 107) 109),Z3774,Z4940⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z6553,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u49 Z2529 49),Z4196,(R Z5235 u90 90)⟩⟩,⟨⟨⟨Z189,(R (R Z5441 u90 90) u126 126),Z189,Z189⟩,⟨Z1496,Z7133,Z1496,Z1496⟩,(R u128 (R u124 Z3091 124) 128),(R Z4636 u120 120)⟩,⟨⟨Z589,(R (R Z5636 u90 90) u126 126),Z589,Z589⟩,⟨Z1837,Z7592,Z1837,Z1837⟩,Z3575,(R (R (R Z4836 u8 8) u90 90) u126 126)⟩,⟨⟨Z992,(R Z5761 u96 96),Z992,Z992⟩,(R u107 Z2238 107),Z3873,Z4995⟩,⟨⟨Z1255,Z6784,Z1255,Z1255⟩,(R u113 Z2605 113),(R Z4248 u126 126),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5291 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1323,Z6865,Z1323,Z1323⟩,(R u113 Z2726 113),(R Z4446 u90 90)⟩,⟨⟨Z331,(R Z5479 u126 126),Z331,Z331⟩,⟨(R u78 Z1553 78),Z7402,(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z3237,(R (R Z4741 u8 8) u96 96)⟩,⟨⟨(R u78 Z703 78),Z5673,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u104 Z1970 104),Z7737,(R u104 Z1970 104),(R u104 Z1970 104)⟩,Z3658,(R (R Z4861 u8 8) u96 96)⟩,⟨⟨(R u88 Z1034 88),(R (R Z5812 u120 120) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z2327 109),(R Z3984 u8 8),(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5326 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1407,(R Z6950 u70 70),Z1407,Z1407⟩,Z2795,(R Z4508 u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z5589 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1615 87),Z7445,(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z3385,(R Z4777 u8 8)⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R Z5703 u120 120) u126 126),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R u112 (R u104 Z2077 104) 112),Z7788,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,Z3715,(R (R Z4893 u8 8) u127 127)⟩,⟨⟨Z1112,(R (R Z5858 u120 120) u126 126),Z1112,Z1112⟩,(R u113 Z2512 113),Z4056,(R Z5198 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5375 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1437 u60 60),(R Z7005 u70 70),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R (R Z2997 u90 90) u126 126),(R Z4564 u96 96)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5613 u90 90) u96 96) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1772,Z7522,Z1772,Z1772⟩,Z3505,(R Z4806 u8 8)⟩,⟨⟨Z932,(R Z5737 u127 127),Z932,Z932⟩,Z2178,Z3823,Z4958⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z6602,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u113 Z2551 113),Z4208,(R Z5240 u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5448,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1501,Z7163,Z1501,Z1501⟩,(R u45 Z3108 45),(R Z4660 u120 120)⟩,⟨⟨Z605,(R (R (R Z5648 u90 90) u120 120) u126 126),Z605,Z605⟩,⟨(R Z1859 u40 40),Z7608,(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z3591,(R Z4840 u8 8)⟩,⟨⟨Z999,(R (R Z5767 u96 96) u127 127),Z999,Z999⟩,(R u43 Z2244 43),Z3877,(R Z5002 u96 96)⟩,⟨⟨(R Z1305 u90 90),Z6797,(R Z1305 u90 90),(R Z1305 u90 90)⟩,Z2640,(R Z4320 u90 90),(R Z5268 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5299 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,(R Z6886 u70 70),Z1327,Z1327⟩,Z2750,(R (R Z4466 u90 90) u127 127)⟩,⟨⟨(R u87 Z342 87),(R Z5486 u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1575,Z7412,Z1575,Z1575⟩,Z3328,(R Z4745 u8 8)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z5680,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1996,Z7746,Z1996,Z1996⟩,Z3675,(R (R (R Z4867 u8 8) u96 96) u127 127)⟩,⟨⟨(R Z1065 u23 23),(R Z5821 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u45 Z2337 45),(R (R Z4000 u8 8) u90 90),(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5343 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1411,(R Z6963 u70 70),Z1411,Z1411⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4516 u96 96)⟩,⟨⟨(R u78 Z486 78),(R (R Z5596 u90 90) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u16 Z1637 16),Z7456,(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z3463,(R (R Z4783 u8 8) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5709 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z2088 104),Z7799,(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z3733,Z4925⟩,⟨⟨(R u88 Z1122 88),(R Z6070 u70 70),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u113 Z2517 113),Z4092,(R Z5206 u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5381 u96 96) u127 127),Z175,Z175⟩,⟨(R u124 Z1459 124),Z7073,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u124 (R u107 Z3028 107) 124),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5623 u90 90) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1780,Z7534,Z1780,Z1780⟩,Z3521,(R (R Z4826 u8 8) u90 90)⟩,⟨⟨(R Z959 u23 23),(R (R Z5749 u120 120) u127 127),(R Z959 u23 23),(R Z959 u23 23)⟩,(R (R Z2204 u108 108) u110 110),Z3829,(R Z4965 u127 127)⟩,⟨⟨(R u87 Z1191 87),(R Z6716 u70 70),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u113 Z2555 113),(R Z4216 u96 96),Z5247⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5462 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1518,Z7200,Z1518,Z1518⟩,(R u109 Z3151 109),(R Z4680 u120 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5655,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1879,Z7690,Z1879,Z1879⟩,Z3615,(R (R Z4845 u8 8) u120 120)⟩,⟨⟨(R u88 Z1016 88),(R (R Z5773 u96 96) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2300 45),Z3881,(R Z5011 u127 127)⟩,⟨⟨Z1310,Z6808,Z1310,Z1310⟩,(R u124 Z2663 124),Z4344,(R (R Z5273 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5281 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,Z6840,Z1316,Z1316⟩,(R u113 Z2708 113),(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5467 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1524,Z7255,Z1524,Z1524⟩,(R Z3181 u64 64),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5663 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u109 Z1924 109),Z7701,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3633,(R Z4852 u8 8)⟩,⟨⟨(R u88 Z1026 88),(R (R (R Z5785 u96 96) u120 120) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u45 Z2311 45),Z3886,(R (R Z5017 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5315,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,(R Z6935 u70 70),Z1381,Z1381⟩,(R (R Z2782 u120 120) u126 126),(R Z4476 u96 96)⟩,⟨⟨(R u88 Z385 88),(R Z5495 u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1584,Z7420,Z1584,Z1584⟩,Z3359,(R Z4769 u8 8)⟩,⟨⟨Z750,Z5687,Z750,Z750⟩,⟨(R Z2021 u40 40),Z7771,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z3684,(R (R Z4881 u8 8) u126 126)⟩,⟨⟨Z1095,(R (R Z5834 u120 120) u127 127),Z1095,Z1095⟩,(R u49 Z2505 49),(R (R Z4012 u8 8) u96 96),(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5351 u90 90) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1416,(R Z6993 u70 70),Z1416,Z1416⟩,Z2942,(R Z4546 u126 126)⟩,⟨⟨(R Z509 u90 90),(R Z5601 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7466,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3489,(R (R Z4797 u8 8) u126 126)⟩,⟨⟨Z883,(R (R Z5716 u96 96) u127 127),Z883,Z883⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7823,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3763,(R Z4935 u126 126)⟩,⟨⟨(R Z1146 u70 70),Z6501,(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u49 Z2525 49),(R Z4118 u127 127),(R Z5218 u120 120)⟩⟩,⟨⟨⟨Z184,(R Z5435 u90 90),Z184,Z184⟩,⟨Z1489,Z7097,Z1489,Z1489⟩,(R u128 (R u124 Z3083 124) 128),Z4624⟩,⟨⟨(R u16 Z577 16),(R (R Z5630 u90 90) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u107 Z1828 107),Z7588,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z3569,(R (R Z4831 u8 8) u90 90)⟩,⟨⟨Z986,(R (R Z5757 u96 96) u120 120),Z986,Z986⟩,(R u43 Z2225 43),Z3861,(R (R Z4989 u90 90) u126 126)⟩,⟨⟨(R u88 Z1239 88),Z6744,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u49 Z2576 49),(R Z4238 u120 120),(R Z5256 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5286,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1320,Z6851,Z1320,Z1320⟩,(R u113 Z2718 113),(R Z4440 u90 90)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5473,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1532,Z7261,Z1532,Z1532⟩,(R Z3234 u64 64),(R (R Z4738 u8 8) u90 90)⟩,⟨⟨(R u109 Z657 109),(R (R Z5668 u96 96) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1943,Z7727,Z1943,Z1943⟩,Z3652,(R (R Z4858 u8 8) u127 127)⟩,⟨⟨Z1030,(R Z5800 u126 126),Z1030,Z1030⟩,(R u109 Z2324 109),(R Z3975 u8 8),Z5022⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1395,(R Z6941 u70 70),Z1395,Z1395⟩,Z2787,Z4492⟩,⟨⟨Z406,(R (R Z5505 u120 120) u127 127),Z406,Z406⟩,⟨(R u87 Z1609 87),Z7440,(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z3378,(R (R Z4774 u8 8) u96 96)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5694 u120 120),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u104 Z2028 104),Z7777,(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z3710,(R (R Z4888 u8 8) u127 127)⟩,⟨⟨Z1103,(R (R Z5848 u120 120) u126 126),Z1103,Z1103⟩,(R u113 Z2509 113),(R (R Z4046 u8 8) u127 127),(R (R Z5056 u126 126) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5361 u126 126),Z141,Z141⟩,⟨Z1425,(R Z7001 u70 70),Z1425,Z1425⟩,Z2965,(R Z4558 u96 96)⟩,⟨⟨(R u43 Z531 43),(R (R Z5609 u90 90) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1755,Z7483,Z1755,Z1755⟩,Z3500,(R (R Z4803 u8 8) u96 96)⟩,⟨⟨Z908,(R Z5731 u127 127),Z908,Z908⟩,Z2175,Z3793,(R Z4942 u96 96)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z6569,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u49 Z2530 49),(R Z4202 u90 90),(R Z5236 u90 90)⟩⟩,⟨⟨⟨Z190,(R (R Z5442 u90 90) u127 127),Z190,Z190⟩,⟨Z1497,Z7138,Z1497,Z1497⟩,(R u128 (R u124 Z3096 124) 128),(R Z4644 u126 126)⟩,⟨⟨Z593,(R (R Z5637 u90 90) u127 127),Z593,Z593⟩,⟨Z1853,Z7593,Z1853,Z1853⟩,Z3579,(R (R (R Z4837 u8 8) u90 90) u127 127)⟩,⟨⟨Z993,(R Z5762 u96 96),Z993,Z993⟩,(R u107 Z2239 107),Z3874,(R Z4998 u120 120)⟩,⟨⟨Z1261,Z6785,Z1261,Z1261⟩,(R u113 Z2617 113),(R Z4250 u127 127),(R Z5264 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5294 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1324,Z6874,Z1324,Z1324⟩,Z2734,(R (R Z4454 u90 90) u120 120)⟩,⟨⟨(R u87 Z334 87),(R Z5480 u127 127),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z7403,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,Z3319,(R Z4742 u8 8)⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z5676 u120 120),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u104 Z1972 104),Z7739,(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z3671,(R (R Z4862 u8 8) u96 96)⟩,⟨⟨Z1039,(R (R Z5813 u120 120) u127 127),Z1039,Z1039⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z3990 u8 8),Z5029⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5340 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1408,(R Z6960 u70 70),Z1408,Z1408⟩,(R (R Z2834 u120 120) u127 127),(R Z4510 u127 127)⟩,⟨⟨(R u65 Z449 65),(R Z5590 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1621 u96 96) u127 127),Z7449,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,Z3388,(R Z4778 u8 8)⟩,⟨⟨Z830,(R (R Z5704 u120 120) u127 127),Z830,Z830⟩,⟨(R u112 (R u104 Z2080 104) 112),Z7789,(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,Z3718,(R (R (R Z4899 u8 8) u120 120) u126 126)⟩,⟨⟨Z1113,(R (R Z5859 u120 120) u127 127),Z1113,Z1113⟩,(R u113 Z2513 113),Z4064,Z5201⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5376 u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1447,(R Z7012 u70 70),Z1447,Z1447⟩,Z2999,(R Z4568 u96 96)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1774,Z7527,Z1774,Z1774⟩,Z3506,(R (R Z4809 u8 8) u120 120)⟩,⟨⟨(R Z933 u90 90),(R Z5739 u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2201,Z3826,Z4959⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z6613,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u113 Z2552 113),Z4210,(R (R Z5243 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5450 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1513,Z7192,Z1513,Z1513⟩,(R u45 Z3115 45),(R Z4668 u126 126)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z5649 u90 90) u120 120) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1862 u40 40),Z7627,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z3596,(R Z4841 u8 8)⟩,⟨⟨Z1003,(R Z5768 u96 96),Z1003,Z1003⟩,(R u43 Z2246 43),Z3878,Z5003⟩,⟨⟨Z1306,Z6798,Z1306,Z1306⟩,Z2647,Z4324,(R Z5269 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5302 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,(R Z6892 u70 70),Z1330,Z1330⟩,Z2754,(R (R Z4468 u90 90) u127 127)⟩,⟨⟨(R u87 Z343 87),(R Z5487 u127 127),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1576,Z7413,Z1576,Z1576⟩,Z3337,(R (R Z4747 u8 8) u120 120)⟩,⟨⟨Z724,Z5681,Z724,Z724⟩,⟨Z2012,Z7750,Z2012,Z2012⟩,Z3677,(R Z4870 u8 8)⟩,⟨⟨(R u87 Z1070 87),(R Z5824 u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4002 u8 8),(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5344 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,(R Z6967 u70 70),Z1412,Z1412⟩,(R u49 Z2902 49),Z4520⟩,⟨⟨(R u78 Z492 78),(R (R Z5597 u90 90) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1647 u24 24) u64 64),Z7457,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,Z3464,(R Z4784 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5710 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u112 (R u104 Z2090 104) 112),Z7800,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,Z3735,(R Z4927 u96 96)⟩,⟨⟨(R u88 Z1123 88),Z6138,(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u113 Z2518 113),Z4096,(R Z5207 u127 127)⟩⟩,⟨⟨⟨Z176,Z5391,Z176,Z176⟩,⟨(R (R Z1460 u90 90) u96 96),Z7077,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,(R u124 (R u107 Z3033 107) 124),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z5624 u90 90) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1781,Z7535,Z1781,Z1781⟩,Z3524,(R (R Z4827 u8 8) u90 90)⟩,⟨⟨(R Z962 u23 23),(R (R Z5752 u126 126) u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u43 Z2213 43),Z3830,(R (R Z4981 u90 90) u96 96)⟩,⟨⟨(R u87 Z1200 87),(R Z6721 u70 70),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u113 Z2556 113),Z4222,(R Z5248 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5463 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1519,Z7240,Z1519,Z1519⟩,(R (R Z3153 u126 126) u127 127),(R Z4688 u126 126)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5656,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u104 Z1882 104),Z7692,(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z3616,(R (R Z4847 u8 8) u126 126)⟩,⟨⟨(R u88 Z1020 88),(R (R Z5775 u96 96) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u45 Z2301 45),Z3882,(R Z5012 u96 96)⟩,⟨⟨Z1311,Z6809,Z1311,Z1311⟩,(R u124 Z2674 124),(R Z4356 u120 120),(R (R Z5275 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5283 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,Z6844,Z1317,Z1317⟩,(R u113 Z2712 113),(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5469 u96 96) u120 120),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1526,Z7257,Z1526,Z1526⟩,(R Z3182 u64 64),(R Z4734 u8 8)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5664 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u109 Z1925 109),Z7703,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3635,(R Z4853 u8 8)⟩,⟨⟨(R u88 Z1027 88),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u45 Z2312 45),(R Z3971 u127 127),(R (R Z5019 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5317 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z6936 u70 70),Z1382,Z1382⟩,(R Z2783 u120 120),Z4484⟩,⟨⟨(R u104 Z386 104),(R Z5497 u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1585,Z7434,Z1585,Z1585⟩,Z3372,(R (R Z4771 u8 8) u90 90)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5689 u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u104 Z2023 104),Z7772,(R u104 Z2023 104),(R u104 Z2023 104)⟩,Z3686,(R (R Z4882 u8 8) u127 127)⟩,⟨⟨Z1100,(R (R Z5837 u126 126) u127 127),Z1100,Z1100⟩,(R u113 Z2506 113),(R Z4024 u8 8),(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5353 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1418,(R Z6994 u70 70),Z1418,Z1418⟩,Z2946,(R Z4550 u127 127)⟩,⟨⟨Z512,(R (R Z5604 u90 90) u120 120),Z512,Z512⟩,⟨Z1731,Z7470,Z1731,Z1731⟩,Z3491,(R (R Z4798 u8 8) u127 127)⟩,⟨⟨Z894,(R Z5723 u126 126),Z894,Z894⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7849,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3765,(R Z4936 u127 127)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z6502,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u49 Z2526 49),(R Z4119 u127 127),(R Z5220 u126 126)⟩⟩,⟨⟨⟨Z187,(R Z5436 u90 90),Z187,Z187⟩,⟨Z1490,Z7102,Z1490,Z1490⟩,(R u128 (R u124 Z3085 124) 128),Z4626⟩,⟨⟨Z579,(R (R Z5631 u90 90) u127 127),Z579,Z579⟩,⟨(R u107 Z1830 107),Z7589,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z3572,(R (R Z4832 u8 8) u90 90)⟩,⟨⟨Z989,(R (R Z5759 u96 96) u126 126),Z989,Z989⟩,(R u107 Z2233 107),Z3866,(R (R Z4990 u90 90) u127 127)⟩,⟨⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z6755,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,(R u49 Z2579 49),(R Z4240 u120 120),(R Z5257 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5288 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1321,Z6852,Z1321,Z1321⟩,(R u113 Z2719 113),(R Z4442 u90 90)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5474,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1534,Z7263,Z1534,Z1534⟩,(R Z3235 u64 64),(R Z4739 u8 8)⟩,⟨⟨(R u109 Z659 109),(R (R Z5670 u96 96) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1962,Z7733,Z1962,Z1962⟩,Z3653,(R (R Z4859 u8 8) u96 96)⟩,⟨⟨(R u88 Z1032 88),(R Z5801 u127 127),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u109 Z2325 109),(R Z3976 u8 8),(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5323 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1403,(R Z6942 u70 70),Z1403,Z1403⟩,Z2789,(R Z4498 u120 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z5508 u126 126) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1610,Z7442,Z1610,Z1610⟩,Z3382,(R Z4775 u8 8)⟩,⟨⟨(R Z776 u111 111),(R Z5696 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u104 Z2029 104),Z7778,(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z3712,(R (R Z4890 u8 8) u120 120)⟩,⟨⟨Z1104,(R (R Z5849 u120 120) u127 127),Z1104,Z1104⟩,(R u113 Z2510 113),(R (R Z4048 u8 8) u127 127),Z5193⟩⟩,⟨⟨⟨Z161,(R Z5371 u126 126),Z161,Z161⟩,⟨Z1427,(R Z7002 u70 70),Z1427,Z1427⟩,(R Z2970 u60 60),(R Z4560 u96 96)⟩,⟨⟨(R u107 Z542 107),(R (R Z5610 u90 90) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1756,Z7484,Z1756,Z1756⟩,Z3501,(R Z4804 u8 8)⟩,⟨⟨(R Z930 u90 90),Z5732,(R Z930 u90 90),(R Z930 u90 90)⟩,Z2176,Z3799,Z4945⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z6570,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u113 Z2549 113),(R Z4204 u90 90),(R (R Z5237 u90 90) u96 96)⟩⟩,⟨⟨⟨Z192,Z5446,Z192,Z192⟩,⟨Z1498,Z7140,Z1498,Z1498⟩,(R u124 (R Z3102 u108 108) 124),(R Z4648 u127 127)⟩,⟨⟨Z594,(R (R Z5639 u90 90) u120 120),Z594,Z594⟩,⟨Z1857,Z7597,Z1857,Z1857⟩,Z3585,(R Z4838 u8 8)⟩,⟨⟨Z997,(R (R Z5764 u96 96) u120 120),Z997,Z997⟩,(R u107 Z2240 107),Z3875,(R Z5000 u126 126)⟩,⟨⟨(R Z1301 u90 90),Z6789,(R Z1301 u90 90),(R Z1301 u90 90)⟩,Z2626,(R Z4252 u127 127),(R Z5266 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5296 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1325,Z6875,Z1325,Z1325⟩,Z2748,(R (R Z4462 u90 90) u126 126)⟩,⟨⟨(R u87 Z340 87),Z5481,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1572,Z7407,Z1572,Z1572⟩,Z3322,(R Z4743 u8 8)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z5678 u126 126),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u104 Z1981 104),Z7743,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z3672,(R (R (R Z4864 u8 8) u96 96) u120 120)⟩,⟨⟨Z1042,(R (R Z5816 u126 126) u127 127),Z1042,Z1042⟩,(R u45 Z2334 45),(R Z3992 u8 8),Z5030⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5341 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1409,(R Z6961 u70 70),Z1409,Z1409⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4512 u127 127)⟩,⟨⟨Z459,(R Z5591 u90 90),Z459,Z459⟩,⟨(R u16 Z1628 16),Z7451,(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z3433,(R (R Z4780 u8 8) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5707 u126 126) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u112 (R u104 Z2084 104) 112),Z7791,(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,Z3719,(R (R (R Z4900 u8 8) u120 120) u127 127)⟩,⟨⟨Z1114,(R (R Z5862 u126 126) u127 127),Z1114,Z1114⟩,(R u113 Z2515 113),Z4080,Z5202⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5378 u96 96) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u124 Z1448 124),(R Z7027 u70 70),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u43 Z3016 43),(R (R Z4574 u96 96) u120 120)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5616 u90 90) u96 96) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1775,Z7531,Z1775,Z1775⟩,Z3517,(R (R Z4811 u8 8) u126 126)⟩,⟨⟨(R Z934 u90 90),(R Z5742 u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,(R (R Z2202 u108 108) u110 110),Z3827,(R Z4962 u120 120)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z6614,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u113 Z2553 113),Z4212,(R (R Z5245 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5452 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1514,Z7193,Z1514,Z1514⟩,(R u45 Z3121 45),(R Z4670 u127 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5652 u90 90) u126 126) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u104 Z1870 104),Z7688,(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z3613,(R Z4842 u8 8)⟩,⟨⟨Z1004,(R (R Z5770 u96 96) u120 120),Z1004,Z1004⟩,(R u43 Z2251 43),Z3879,(R Z5008 u120 120)⟩,⟨⟨Z1308,Z6802,Z1308,Z1308⟩,Z2651,Z4338,(R Z5270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5308 u120 120) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,(R Z6897 u70 70),Z1360,Z1360⟩,Z2770,Z4470⟩,⟨⟨Z344,Z5488,Z344,Z344⟩,⟨Z1578,Z7414,Z1578,Z1578⟩,Z3351,(R (R Z4749 u8 8) u126 126)⟩,⟨⟨(R u16 Z726 16),(R Z5683 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z2017 u40 40),Z7759,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3679,(R (R Z4874 u8 8) u126 126)⟩,⟨⟨(R u87 Z1071 87),(R Z5826 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u45 (R u43 Z2394 43) 45),(R Z4004 u8 8),(R Z5038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5345 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1413,(R Z6968 u70 70),Z1413,Z1413⟩,(R u113 Z2928 113),Z4524⟩,⟨⟨(R u78 Z496 78),(R (R Z5598 u90 90) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7459,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z3467,(R (R Z4786 u8 8) u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u112 (R u104 Z2093 104) 112),Z7808,(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,Z3737,Z4929⟩,⟨⟨Z1128,Z6202,Z1128,Z1128⟩,(R u113 Z2519 113),(R Z4108 u120 120),Z5214⟩⟩,⟨⟨⟨Z178,(R Z5407 u127 127),Z178,Z178⟩,⟨Z1466,Z7078,Z1466,Z1466⟩,(R u124 (R u107 Z3035 107) 124),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u107 Z558 107),(R Z5625 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1784,Z7541,Z1784,Z1784⟩,Z3525,(R (R (R Z4828 u8 8) u90 90) u96 96)⟩,⟨⟨(R u87 Z967 87),(R Z5753 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u43 Z2217 43),Z3831,(R Z4983 u90 90)⟩,⟨⟨(R u88 (R u87 Z1228 87) 88),(R Z6722 u70 70),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u113 Z2557 113),Z4224,Z5250⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5464 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1520,Z7248,Z1520,Z1520⟩,Z3176,(R Z4692 u127 127)⟩,⟨⟨Z618,(R Z5659 u120 120),Z618,Z618⟩,⟨(R Z1887 u108 108),Z7693,(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z3617,(R (R Z4848 u8 8) u127 127)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5777 u96 96) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u45 Z2306 45),Z3883,(R Z5013 u96 96)⟩,⟨⟨Z1312,Z6814,Z1312,Z1312⟩,(R Z2677 u120 120),(R Z4364 u126 126),(R (R Z5276 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16956 ok16956)
