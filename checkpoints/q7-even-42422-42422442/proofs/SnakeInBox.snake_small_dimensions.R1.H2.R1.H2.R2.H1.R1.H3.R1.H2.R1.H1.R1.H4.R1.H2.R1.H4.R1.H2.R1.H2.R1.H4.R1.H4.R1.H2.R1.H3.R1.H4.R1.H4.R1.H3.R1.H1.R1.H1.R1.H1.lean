import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s17838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298167906335885885470) (lf 57349) (lf 57349)) (lf 1531963) (lf 7852564549) (lf 141303956119745)) (node (node (lf 10268876947) (lf 9298276037806919712880) (lf 10268876947) (lf 10268876947)) (lf 11953940565910847266820) (lf 139104396091627) (lf 3490125)) (node (node (lf 1324114368627269638) (lf 747675607495917582) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1071971074416623758) (lf 141303419347153) (lf 100065759117336)) (node (node (lf 62126769446959) (lf 7674674294856513683506) (lf 62126769446959) (lf 62126769446959)) (lf 14564368537) (lf 8389615675) (lf 138551351017536))) (node (node (node (lf 2617319431) (lf 113262583201856) (lf 2617319431) (lf 2617319431)) (lf 173731159212093) (lf 7047274535) (lf 3293461)) (node (node (lf 12282159251) (lf 950367284923760682) (lf 12282159251) (lf 12282159251)) (lf 57729796874309) (lf 16175194347) (lf 3318163)) (node (node (lf 128655344124075) (lf 792723698397610020) (lf 128655344124075) (lf 128655344124075)) (lf 132506252353737) (lf 16443662515) (lf 113260301500446)) (node (node (lf 1089973376620322962) (lf 882809985133166652) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 2056403) (lf 114852675792889672658419772) (lf 136355548954736))) (node (node (node (lf 9740205143286557491204) (lf 6863008546213539004462) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12953575583) (lf 13282196226605860028488) (lf 3162411)) (node (node (lf 972878684850651272) (lf 1071972721737187378) (lf 972878684850651272) (lf 972878684850651272)) (lf 128107668906121) (lf 62129856946225) (lf 3342701)) (node (node (lf 34637904994319) (lf 1062940778772791334) (lf 34637904994319) (lf 34637904994319)) (lf 102762974708232082422267924) (lf 16980549861) (lf 2064508)) (node (node (lf 34638441930791) (lf 1071986461069115452) (lf 34638441930791) (lf 34638441930791)) (lf 1810645) (lf 140754267586798) (lf 9298059816646293913624))) (node (node (node (lf 113811198828687) (lf 9298023806540972556346) (lf 113811198828687) (lf 113811198828687)) (lf 8657575997) (lf 7315742763) (lf 3277117)) (node (node (lf 104464276209806) (lf 1099008065611399276) (lf 104464276209806) (lf 104464276209806)) (lf 1495254456089575492) (lf 70926083956785) (lf 3424633)) (node (node (lf 131404458762415) (lf 9445669807928862441514) (lf 131404458762415) (lf 131404458762415)) (lf 2023635) (lf 113643749955258445950943320) (lf 136351656640566)) (node (lf 66524279136281) (lf 942187) (lf 17249050873) (lf 7379481342685233922078)))) (node (node (node (node (lf 155659) (lf 131953073193006) (lf 155659) (lf 155659)) (lf 34638576115755) (lf 16443580645) (lf 3252619)) (node (node (lf 1253525) (lf 950352989393338382) (lf 1253525) (lf 1253525)) (lf 125358554284229) (lf 16175177957) (lf 3293521)) (node (node (lf 100067236438150) (lf 882783596854083598) (lf 100067236438150) (lf 100067236438150)) (lf 6510223439) (lf 132506789224625) (lf 113259898847256)) (node (node (lf 1369155863667154990) (lf 8560172053591711318066) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 16711885001) (lf 16980598971) (lf 131954818023496))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 35738356244511) (lf 15638257863) (lf 3473695)) (node (node (lf 31337759301653) (lf 1071972721200316458) (lf 31337759301653) (lf 31337759301653)) (lf 99135754527527676485877828) (lf 16175194287) (lf 3473761)) (node (node (lf 1941675) (lf 936838887815741476) (lf 1941675) (lf 1941675)) (lf 131956429430990) (lf 13724936103172250681444) (lf 136350046027806)) (node (node (lf 12013838485) (lf 936856480001851452) (lf 12013838485) (lf 12013838485)) (lf 2056347) (lf 9445872513900345131228) (lf 7822131139562495524888))) (node (node (node (lf 10201669766) (lf 8855301942174068244526) (lf 10201669766) (lf 10201669766)) (lf 105015642808479) (lf 136905372803301) (lf 3309867)) (node (node (lf 1532059) (lf 1062965522885083192) (lf 1532059) (lf 1532059)) (lf 8560262142083443769480) (lf 70926084202577) (lf 3285391)) (node (node (lf 25841409253391) (lf 8707664936990316838954) (lf 25841409253391) (lf 25841409253391)) (lf 8117540287063797563540) (lf 16712130803) (lf 109962840309806)) (node (node (lf 101717107859607) (lf 1153055653616320572) (lf 101717107859607) (lf 101717107859607)) (lf 778271) (lf 137455464202430) (lf 9298239960631389061144))) (node (node (node (lf 113261375897743) (lf 9150593969139103825978) (lf 113261375897743) (lf 113261375897743)) (lf 96718788228421268288241712) (lf 16846266603) (lf 3506497)) (node (node (lf 6509813785) (lf 792708305234821128) (lf 6509813785) (lf 6509813785)) (lf 100948774286038799349235726) (lf 111225898279995991730552880) (lf 3539321)) (node (node (lf 131403384971431) (lf 9445561724836340236336) (lf 131403384971431) (lf 131403384971431)) (lf 1108004269683425430) (lf 113643749955258445145505848) (lf 113262180548666)) (node (lf 1405189058732695576) (lf 1990885) (lf 17249018097) (lf 7084369466302363254814)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 855786745484361882) (lf 15906676933) (lf 3547567)) (node (node (lf 1677910023) (lf 116009483075620) (lf 1677910023) (lf 1677910023)) (lf 13893181639) (lf 1957999) (lf 3473749)) (node (node (lf 1035927981531652230) (lf 1071934784022216718) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510223433) (lf 8892402629997261095088) (lf 136349643374616)) (node (node (lf 16174817457) (lf 1062950674377441336) (lf 16174817457) (lf 16174817457)) (lf 1007709) (lf 16846315707) (lf 131955220676686))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 34638576148527) (lf 15503777959) (lf 3227941)) (node (node (lf 3825410057) (lf 950360688256548912) (lf 3825410057) (lf 3825410057)) (lf 114912455614601) (lf 16040911055) (lf 3342691)) (node (node (lf 129754184630436) (lf 1153011673150750756) (lf 129754184630436) (lf 129754184630436)) (lf 1745107) (lf 16712114419) (lf 1523770)) (node (node (lf 16443187365) (lf 1153029265336860732) (lf 16443187365) (lf 16443187365)) (lf 8389402717) (lf 1139548161054703836) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 9298239972726016966702) (lf 2885804043) (lf 2885804043)) (lf 7084410014100092207262) (lf 9150666052579048063176) (lf 3244337)) (node (node (lf 14765211796) (lf 129756532932668) (lf 14765211796) (lf 14765211796)) (lf 614411) (lf 62129722695761) (lf 3457393)) (node (node (lf 61027123585063) (lf 855777391849996330) (lf 61027123585063) (lf 61027123585063)) (lf 974937) (lf 2023655) (lf 138550143057966)) (node (node (lf 7010591510958326464662) (lf 8707908152260916215888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709823844560) (lf 70926889590849) (lf 109961766567966))) (node (node (node (lf 10134659219) (lf 9150666030031676768320) (lf 10134659219) (lf 10134659219)) (lf 141300197695665) (lf 16040943819) (lf 3342661)) (node (node (lf 1351717) (lf 882780298319200264) (lf 1351717) (lf 1351717)) (lf 114912858300559) (lf 132507192074449) (lf 3391869)) (node (node (lf 105015105872015) (lf 1044931877553012784) (lf 105015105872015) (lf 105015105872015)) (lf 8120901717) (lf 141303956185273) (lf 136351925076026)) (node (lf 106115288719513) (lf 133056612319460) (lf 17248952513) (lf 7822257243650597011486)))) (node (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 1126002723126591642) (lf 1892455) (lf 3211535)) (node (node (lf 10671562903) (lf 950357389318963242) (lf 10671562903) (lf 10671562903)) (lf 1646665) (lf 13503521126143666995278) (lf 3490135)) (node (node (lf 1342130966160039946) (lf 855765297222090772) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 12396716473473078771784) (lf 1990771) (lf 100066161770526)) (node (node (lf 1378164162030911539) (lf 9445615772429915291704) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 1810635) (lf 70926889558077) (lf 138552693194836))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106115691405471) (lf 13282196226605860044900) (lf 3162407)) (node (node (lf 119309428007049) (lf 1098994319367241776) (lf 119309428007049) (lf 119309428007049)) (lf 128106595131529) (lf 1974385) (lf 3342697)) (node (node (lf 26941189349391) (lf 855775192826740774) (lf 26941189349391) (lf 26941189349391)) (lf 64327135043605) (lf 139104933028053) (lf 1736788)) (node (node (lf 134152768077972) (lf 1153035862406725692) (lf 134152768077972) (lf 134152768077972)) (lf 15101305045) (lf 17249001663) (lf 136349643374616))) (node (node (node (lf 9961448981879698046982) (lf 7600923351756606799930) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 70922862583857) (lf 1117024664621465800) (lf 3359031)) (node (node (lf 105014032031887) (lf 140751649374268) (lf 105014032031887) (lf 105014032031887)) (lf 7315529797) (lf 62129722499121) (lf 3309941)) (node (node (lf 105015240155303) (lf 1071950177185005610) (lf 105015240155303) (lf 105015240155303)) (lf 1777863) (lf 70926621122665) (lf 113261912113206)) (node (lf 9076653869361651826838) (lf 843877) (lf 70926621089889) (lf 136350046027806))) (node (node (node (lf 1243006692703223812) (lf 9150593980134220103758) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 140750441922736) (lf 9224444023324234301610) (lf 3375437)) (node (node (lf 160535408844804) (lf 1071931485487333384) (lf 160535408844804) (lf 160535408844804)) (lf 131405532717199) (lf 132507191877809) (lf 3383707)) (node (node (lf 8781505959783715651750) (lf 1153018270220517424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8120901657) (lf 9445854497302812229816) (lf 116561118134336)) (node (lf 16711688377) (lf 7047258181) (lf 141304224686305) (lf 9150485867354883948574))))) (node (node (node (node (node (lf 90117) (lf 9298239963929923944478) (lf 90117) (lf 90117)) (lf 34638710399027) (lf 7852564517) (lf 141303419248833)) (node (node (lf 10268876947) (lf 116009886015530) (lf 10268876947) (lf 10268876947)) (lf 125358554284229) (lf 16175177963) (lf 3359055)) (node (node (lf 1324114369164140550) (lf 765690006005432334) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1071970524325265550) (lf 141303419347121) (lf 102264782405656)) (node (node (lf 167130062790702) (lf 9445561725935851864114) (lf 167130062790702) (lf 167130062790702)) (lf 15101272265) (lf 2072827) (lf 113263120072776))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 1564735) (lf 7449927719) (lf 3375385)) (node (node (lf 10671546503) (lf 950373881993625642) (lf 10671546503) (lf 10671546503)) (lf 44535120437257) (lf 16175194343) (lf 3375457)) (node (node (lf 1450155) (lf 828752495416639524) (lf 1450155) (lf 1450155)) (lf 1080987069898670280) (lf 9224480056519836713138) (lf 116558836432926)) (node (node (lf 12416606373) (lf 1062953972912341052) (lf 12416606373) (lf 12416606373)) (lf 1728667) (lf 114852675792889672658288700) (lf 138554572243056))) (node (node (node (lf 1188989885655097350) (lf 7084369475098456277038) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 105015911309471) (lf 136905372803303) (lf 3195179)) (node (node (lf 3959676955) (lf 1098994319501459506) (lf 3959676955) (lf 3959676955)) (lf 7969930299079227113608) (lf 70926084202601) (lf 3162479)) (node (node (lf 61027123601455) (lf 1071947978161750054) (lf 61027123601455) (lf 61027123601455)) (lf 134704738771141) (lf 16980549845) (lf 100067235512366)) (node (node (lf 34638307680295) (lf 1099008059235991612) (lf 34638307680295) (lf 34638307680295)) (lf 2072797) (lf 140754267586750) (lf 8855446045267516456984))) (node (node (node (lf 95668115988614) (lf 8855337977568157040698) (lf 95668115988614) (lf 95668115988614)) (lf 4362543153) (lf 7449960491) (lf 3350935)) (node (node (lf 104464276177038) (lf 639585917903945736) (lf 104464276177038) (lf 104464276177038)) (lf 1695823) (lf 111225898279995991999184976) (lf 3449251)) (node (node (lf 131403519221903) (lf 801737494722134064) (lf 131403519221903) (lf 131403519221903)) (lf 1728663) (lf 113643749955258445950943288) (lf 138550679928886)) (node (lf 66524816023577) (lf 1594336947366314084) (lf 17249050865) (lf 7822203200455068467230)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 105015911276715) (lf 15638241477) (lf 3285391)) (node (node (lf 14295441557) (lf 1062965520066510862) (lf 14295441557) (lf 14295441557)) (lf 15302557893) (lf 16980517101) (lf 3375445)) (node (node (lf 126456052433063) (lf 936826793187835918) (lf 126456052433063) (lf 126456052433063)) (lf 7583965263) (lf 141303419117745) (lf 116558433779736)) (node (node (lf 167133284139057) (lf 9445669812326908952626) (lf 167133284139057) (lf 167133284139057)) (lf 14564270233) (lf 2056435) (lf 136352864600136))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 35738356211759) (lf 15638257831) (lf 3277089)) (node (node (lf 1677893641) (lf 1098994318964588586) (lf 1677893641) (lf 1677893641)) (lf 99135164195684672269221896) (lf 132507191861423) (lf 3490145)) (node (node (lf 1450149) (lf 1062939679261163556) (lf 1450149) (lf 1450149)) (lf 131956429430984) (lf 13724936101522781798484) (lf 138549069316126)) (node (node (lf 16443138213) (lf 1044942872669356092) (lf 16443138213) (lf 16443138213)) (lf 1126020867216195738) (lf 1153060609606975724) (lf 8264852997332330070040))) (node (node (node (lf 109961364447366) (lf 8855446057362144362542) (lf 109961364447366) (lf 109961364447366)) (lf 12819292335) (lf 132506789388489) (lf 3326251)) (node (node (lf 10671579283) (lf 1071972722139840568) (lf 10671579283) (lf 10671579283)) (lf 8560262142083443753096) (lf 70926084202545) (lf 3342703)) (node (node (lf 61026049810471) (lf 828755793951522858) (lf 61026049810471) (lf 61026049810471)) (lf 9003002018649834406036) (lf 2040055) (lf 123156980039726)) (node (node (lf 135802102669479) (lf 8560226106682844512324) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 2105473) (lf 95668115193886))) (node (node (node (lf 1204243) (lf 9150485886046581620800) (lf 1204243) (lf 1204243)) (lf 106115691389105) (lf 15906726091) (lf 3522881)) (node (node (lf 6510092319) (lf 828737102253850632) (lf 6510092319) (lf 6510092319)) (lf 100949364644900102929465358) (lf 132507192107241) (lf 3187075)) (node (node (lf 105015105904783) (lf 855780690384879664) (lf 105015105904783) (lf 105015105904783)) (lf 1777753) (lf 113643749955257345633878072) (lf 116560715481146)) (node (lf 12953526455) (lf 1925351) (lf 17249018081) (lf 8264961087021922041886)))) (node (node (node (node (lf 4630585349) (lf 113261912113206) (lf 4630585349) (lf 4630585349)) (lf 1126004372998078634) (lf 16443547845) (lf 3178761)) (node (node (lf 3691192343) (lf 950352991003951142) (lf 3691192343) (lf 3691192343)) (lf 15503794375) (lf 62129856929871) (lf 3539285)) (node (node (lf 1400875) (lf 1152999578522845198) (lf 1400875) (lf 1400875)) (lf 7583965257) (lf 9445818464107209818288) (lf 138548666662936)) (node (node (lf 131954281685166) (lf 1071957873766400056) (lf 131954281685166) (lf 131954281685166)) (lf 1007691) (lf 16846250171) (lf 136353267253326))) (node (node (node (lf 13355835527) (lf 131955623329876) (lf 13355835527) (lf 13355835527)) (lf 34638576148511) (lf 9076870068535266164902) (lf 3260709)) (node (node (lf 84628054252196339615170568) (lf 116010288382000) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 128106595147913) (lf 16040911023) (lf 3178857)) (node (node (lf 1433647) (lf 765703200144965670) (lf 1433647) (lf 1433647)) (lf 1990867) (lf 139104664576213) (lf 1572928)) (node (node (lf 16443187349) (lf 1044949469739221052) (lf 16443187349) (lf 16443187349)) (lf 761941) (lf 1153060609204256988) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 7084387493895012302902) (lf 2885902347) (lf 2885902347)) (lf 1581121) (lf 1117024664621465828) (lf 3260721)) (node (node (lf 1302559) (lf 130856044576828) (lf 1302559) (lf 1302559)) (lf 15705161931) (lf 62129722695729) (lf 3482023)) (node (node (lf 61026049777679) (lf 936842186350624810) (lf 61026049777679) (lf 61026049777679)) (lf 974919) (lf 2023607) (lf 102266795671606)) (node (node (lf 9076653869361651925158) (lf 9445777915210640457808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589652184) (lf 70926889525345) (lf 113260301500446))) (node (node (node (lf 12013723795) (lf 9298239982621621616704) (lf 12013723795) (lf 12013723795)) (lf 106115624272048) (lf 16040943787) (lf 3408201)) (node (node (lf 19596091396) (lf 936823494652952584) (lf 19596091396) (lf 19596091396)) (lf 114912858267791) (lf 132507192074417) (lf 3416479)) (node (node (lf 131404458746023) (lf 1062946276330930224) (lf 131404458746023) (lf 131404458746023)) (lf 5973385241) (lf 136904835801273) (lf 138550948364346)) (node (lf 136902151184567) (lf 1876069) (lf 17248821441) (lf 7379562407478526738462)))) (node (node (node (node (lf 1105927) (lf 109963645616186) (lf 1105927) (lf 1105927)) (lf 68723839311931) (lf 7449944167) (lf 3244303)) (node (node (lf 10268893319) (lf 950360687853895722) (lf 10268893319) (lf 10268893319)) (lf 57729259987013) (lf 13503521126143666995246) (lf 3359067)) (node (node (lf 1342130966965346314) (lf 882786895388966932) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 123709085573321) (lf 7852679219) (lf 102265185058846)) (node (node (lf 12550856883) (lf 9445777902016500924472) (lf 12550856883) (lf 12550856883)) (lf 2056413) (lf 70926889492541) (lf 131956428636256))) (node (node (node (lf 1122313) (lf 136355548954736) (lf 1122313) (lf 1122313)) (lf 12953575611) (lf 13282160193960349040712) (lf 3211559)) (node (node (lf 828746454143238280) (lf 950360688390766642) (lf 828746454143238280) (lf 828746454143238280)) (lf 128107668971721) (lf 62129856946281) (lf 3178861)) (node (node (lf 61026184060971) (lf 882796790993616934) (lf 61026184060971) (lf 61026184060971)) (lf 102762974726248130400632900) (lf 16980582645) (lf 1835104)) (node (node (lf 134152767963284) (lf 1062977062656868412) (lf 134152767963284) (lf 134152767963284)) (lf 16980386013) (lf 17248936127) (lf 8265006119719660945432))) (node (node (node (lf 9961593105863866925062) (lf 7822284280641524072506) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 35738222010417) (lf 1117024664621449416) (lf 3277113)) (node (node (lf 105014031999119) (lf 140746079068220) (lf 105014031999119) (lf 105014031999119)) (lf 12249124504285802479684) (lf 70926084153425) (lf 3252619)) (node (node (lf 97318524477583) (lf 1153014971685634090) (lf 97318524477583) (lf 97318524477583)) (lf 2023641) (lf 70926621122617) (lf 116560447045686)) (node (lf 1515577) (lf 876645) (lf 70926621089857) (lf 6715398556030482104350))) (node (node (node (lf 10182981044251920580612) (lf 9298276022413756923988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 140750441873584) (lf 1941613) (lf 3391821)) (node (node (lf 1876133) (lf 1152996279987961864) (lf 1876133) (lf 1876133)) (lf 1071971074416656582) (lf 141303419347177) (lf 86871619387416)) (node (node (lf 8781442908838841073806) (lf 8707908134668730171440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15101272277) (lf 9187586568371679461560) (lf 123158187999296)) (node (lf 16711622809) (lf 7047258149) (lf 141304224686273) (lf 9298059819944828796958))))) (node (node (node (node (node (lf 90119) (lf 105564793733166) (lf 90119) (lf 90119)) (lf 34638710399019) (lf 6778560549) (lf 9482761497348356702400)) (node (node (lf 1220755) (lf 950352988990685192) (lf 1220755) (lf 1220755)) (lf 14228717765) (lf 16980484331) (lf 3440975)) (node (node (lf 10847144912193109417990) (lf 792711603769704462) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1712209) (lf 132507057660081) (lf 105563317338136)) (node (node (lf 1369155863667154990) (lf 1062947375842558002) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 16711950553) (lf 16980599027) (lf 116561655005256))) (node (node (node (lf 2617368583) (lf 123158187999296) (lf 2617368583) (lf 2617368583)) (lf 35738356244535) (lf 16040927463) (lf 3522841)) (node (node (lf 12282224791) (lf 1044951123436044330) (lf 12282224791) (lf 12282224791)) (lf 57729259970569) (lf 132507192058063) (lf 3408225)) (node (node (lf 1400997) (lf 855774093315112996) (lf 1400997) (lf 1400997)) (lf 123159329751240) (lf 2007157) (lf 123155906297886)) (node (node (lf 12416606357) (lf 1071961172301299772) (lf 12416606357) (lf 12416606357)) (lf 2056395) (lf 114852675792889672121417788) (lf 138555109113976))) (node (node (node (lf 1188989885655097348) (lf 7084387489496965791790) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 12819325111) (lf 132506789404873) (lf 3244331)) (node (node (lf 1302683) (lf 116010825252920) (lf 1302683) (lf 1302683)) (lf 8560226109437932765320) (lf 62129856913489) (lf 3211631)) (node (node (lf 61026184060943) (lf 1153012772662378534) (lf 61026184060943) (lf 61026184060943)) (lf 134704470204565) (lf 9298276040563618513108) (lf 102266258800686)) (node (node (lf 93696104730989123407757334) (lf 1153051255569743932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 794719) (lf 140754267521214) (lf 9150593950447406153752))) (node (node (node (lf 113260302033030) (lf 9150485882748046737466) (lf 113260302033030) (lf 113260302033030)) (lf 70922862534705) (lf 7181262891) (lf 3408193)) (node (node (lf 855771350710796430) (lf 738665109706276872) (lf 855771350710796430) (lf 855771350710796430)) (lf 61028331806735) (lf 111225344864161882050265136) (lf 3473785)) (node (node (lf 105015105904807) (lf 828759092486406192) (lf 105015105904807) (lf 105015105904807)) (lf 1630359) (lf 113643749955258445950812216) (lf 105565599039546)) (node (lf 1405158271937331224) (lf 1892581) (lf 17249050849) (lf 8264925058224903012382)))) (node (node (node (node (lf 1196166) (lf 138550143057966) (lf 1196166) (lf 1196166)) (lf 105015911211163) (lf 15638241445) (lf 3318163)) (node (node (lf 1745045) (lf 950352989795991572) (lf 1745045) (lf 1745045)) (lf 1630279) (lf 16980484325) (lf 3391829)) (node (node (lf 126455515504774) (lf 1044913185855340558) (lf 126455515504774) (lf 126455515504774)) (lf 53331750412361) (lf 9445818464107210014928) (lf 123155503644696)) (node (node (lf 12953460911) (lf 882806686598266936) (lf 12953460911) (lf 12953460911)) (lf 16711884953) (lf 2056427) (lf 138551887888456))) (node (node (node (lf 13355786375) (lf 123158724870216) (lf 13355786375) (lf 13355786375)) (lf 35738356211743) (lf 16040911015) (lf 3178789)) (node (node (lf 3825410069) (lf 1153037514493132842) (lf 3825410069) (lf 3825410069)) (lf 99135754527527676485861384) (lf 16040943823) (lf 3514795)) (node (node (lf 1941681) (lf 1071946878650122276) (lf 1941681) (lf 1941681)) (lf 1728595) (lf 13724936103172250566740) (lf 1425454)) (node (node (lf 16443138197) (lf 1062957271447273532) (lf 16443138197) (lf 16443138197)) (lf 6510321749) (lf 1153060609606975708) (lf 8855148807692109463576))) (node (node (node (lf 13422895238) (lf 9150593962542034059310) (lf 13422895238) (lf 13422895238)) (lf 12819292319) (lf 136904835899593) (lf 3178801)) (node (node (lf 12550660251) (lf 1098994319904112696) (lf 12550660251) (lf 12550660251)) (lf 1663051) (lf 62129856716849) (lf 3408241)) (node (node (lf 61027123585067) (lf 7674674290458467172394) (lf 61027123585067) (lf 61027123585067)) (lf 9003002017000365523092) (lf 16712130743) (lf 131953073193006)) (node (node (lf 105015642841255) (lf 9445669822222513602628) (lf 105015642841255) (lf 105015642841255)) (lf 106390194929471084095537232) (lf 70926889590897) (lf 100066161770526))) (node (node (node (lf 1543675923) (lf 9150539929242110165056) (lf 1543675923) (lf 1543675923)) (lf 141300197744825) (lf 15906726059) (lf 3547567)) (node (node (lf 6510092313) (lf 9445561702846107680776) (lf 6510092313) (lf 6510092313)) (lf 100949364644899552838074382) (lf 132507192107217) (lf 3219847)) (node (node (lf 131404458746027) (lf 882802288551755824) (lf 131404458746027) (lf 131404458746027)) (lf 6510288981) (lf 136905775456441) (lf 123157785346106)) (node (lf 12416639129) (lf 1990887) (lf 17249018049) (lf 7084387480700872769566)))) (node (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (lf 1126004372998078618) (lf 16443547813) (lf 3227913)) (node (node (lf 3691241495) (lf 1062965521677123622) (lf 3691241495) (lf 3691241495)) (lf 13490512007) (lf 62129856929839) (lf 3359063)) (node (node (lf 1342104577880973322) (lf 738671706776043540) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 7584096337) (lf 9445818464106941382832) (lf 1294366)) (node (node (lf 63225878470707) (lf 1153022668267028536) (lf 63225878470707) (lf 63225878470707)) (lf 104576584825608356753915930) (lf 2072701) (lf 138552290541646))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 34638576082975) (lf 1908841) (lf 3309861)) (node (node (lf 101715094462601) (lf 1062965522348212272) (lf 101715094462601) (lf 101715094462601)) (lf 128107132035269) (lf 16040714415) (lf 3211625)) (node (node (lf 26941189349415) (lf 792724797909237798) (lf 26941189349415) (lf 26941189349415)) (lf 1728659) (lf 16980549875) (lf 1638472)) (node (node (lf 16443023509) (lf 1062963868517138492) (lf 16443023509) (lf 16443023509)) (lf 8389369941) (lf 17249034431) (lf 109961363914776))) (node (node (node (lf 1171471) (lf 7600923349557583544374) (lf 1171471) (lf 1171471)) (lf 35738356228145) (lf 1080992019110461640) (lf 3162419)) (node (node (lf 4228112399) (lf 134154579509308) (lf 4228112399) (lf 4228112399)) (lf 5436432453) (lf 70926084186193) (lf 3506545)) (node (node (lf 97318524510351) (lf 1044928579018129450) (lf 97318524510351) (lf 97318524510351)) (lf 103367511432038938879508502) (lf 2039929) (lf 105565330604086)) (node (node (lf 9076653869361651925142) (lf 9445795942803289505896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140752589652176) (lf 70926889525313) (lf 123155906297886))) (node (node (node (lf 7748434236364146507923) (lf 9298276011418640646208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1153027620231119024) (lf 16846250155) (lf 3424585)) (node (node (lf 19596607525) (lf 1044909887320457224) (lf 19596607525) (lf 19596607525)) (lf 131405666967695) (lf 141303419363537) (lf 3441021)) (node (node (lf 131403384938639) (lf 1071953475719888944) (lf 131403384938639) (lf 131403384938639)) (lf 8120967257) (lf 9445854497302812360920) (lf 109964048269376)) (node (lf 136901614297241) (lf 7315726437) (lf 141304224751841) (lf 7600923336363444011038)))) (node (node (node (node (lf 1006706695) (lf 138550948364346) (lf 1006706695) (lf 1006706695)) (lf 173727132655674) (lf 7986815079) (lf 3293455)) (node (node (lf 12282175639) (lf 116009885728810) (lf 12282175639) (lf 12282175639)) (lf 40136939708425) (lf 110620845065368920025317422) (lf 3391835)) (node (node (lf 12550791339) (lf 1062930883168141332) (lf 12550791339) (lf 12550791339)) (lf 132505178595529) (lf 16577896691) (lf 105563719991326)) (node (node (lf 12282388627) (lf 9445795916415010439224) (lf 12282388627) (lf 12282388627)) (lf 1810587) (lf 68727329366077) (lf 136354475212896))) (node (node (node (lf 1188963496369373188) (lf 138554572243056) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12953575607) (lf 13282196222757368004680) (lf 3227943)) (node (node (lf 972861642219094152) (lf 950373882530496562) (lf 972861642219094152) (lf 972861642219094152)) (lf 119311039013001) (lf 70926084202605) (lf 3195245)) (node (node (lf 26941189316623) (lf 936839987327369254) (lf 26941189316623) (lf 26941189316623)) (lf 102762089264516544363790356) (lf 16712114405) (lf 1966192)) (node (node (lf 1499191) (lf 1071984262045827132) (lf 1499191) (lf 1499191)) (lf 1843421) (lf 16846282943) (lf 7822320290746845429784))) (node (node (node (lf 96217938911367) (lf 8855301948771138011194) (lf 96217938911367) (lf 96217938911367)) (lf 4362575929) (lf 1925227) (lf 3178813)) (node (node (lf 87421510402190) (lf 950373883335802942) (lf 87421510402190) (lf 87421510402190)) (lf 1495245659191197764) (lf 70926084153393) (lf 3375481)) (node (node (lf 131403519221927) (lf 8707718980185845383210) (lf 131403519221927) (lf 131403519221927)) (lf 1777815) (lf 66528306077753) (lf 123157516910646)) (node (lf 35737953558553) (lf 876647) (lf 70926620958785) (lf 6862972508620426952734))) (node (node (node (lf 1243039678052057092) (lf 9150666047623862812768) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1613893) (lf 8389533805) (lf 3440973)) (node (node (lf 1368103) (lf 9445831918823750402056) (lf 1368103) (lf 1368103)) (lf 936862535504150670) (lf 132507057856721) (lf 1245208)) (node (node (lf 8781505959783715651726) (lf 8781695110963702595632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564368585) (lf 9445854497302006923448) (lf 131954281152576)) (node (lf 136902151184537) (lf 7315693637) (lf 141304224555201) (lf 9298113863140357341214))))) (node (node (node (node (node (lf 155655) (lf 123156980039726) (lf 155655) (lf 155655)) (lf 33539064487979) (lf 15906709733) (lf 3219847)) (node (node (lf 14295408787) (lf 116007604027400) (lf 14295408787) (lf 14295408787)) (lf 15302459589) (lf 139104396091621) (lf 3457359)) (node (node (lf 127005338427527) (lf 828740400788733966) (lf 127005338427527) (lf 127005338427527)) (lf 5436465225) (lf 141303419314353) (lf 109961363914776)) (node (node (lf 167133284016174) (lf 8707718984583891894322) (lf 167133284016174) (lf 167133284016174)) (lf 15101272217) (lf 16980599019) (lf 123158724870216))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 35738356244527) (lf 16577798375) (lf 3359007)) (node (node (lf 1253401) (lf 1062965521945559082) (lf 1253401) (lf 1253401)) (lf 57729796874249) (lf 16175194319) (lf 3440993)) (node (node (lf 15906201765) (lf 882795691481989156) (lf 15906201765) (lf 15906201765)) (lf 131955422773448) (lf 68727597867093) (lf 131951999451166)) (node (node (lf 16443187379) (lf 1153025966801928252) (lf 16443187379) (lf 16443187379)) (lf 1663131) (lf 114852675792886373586534460) (lf 7379409281792660979736))) (node (node (node (lf 110511187370119) (lf 7600923345159537033262) (lf 110511187370119) (lf 110511187370119)) (lf 12819325087) (lf 136904835915977) (lf 3260715)) (node (node (lf 1269907) (lf 950373882933149752) (lf 1269907) (lf 1269907)) (lf 8560262138234951729288) (lf 62129856913457) (lf 3244399)) (node (node (lf 34637770743847) (lf 792726996932493354) (lf 34637770743847) (lf 34637770743847)) (lf 9003002018649834406084) (lf 8121147447) (lf 105564793733166)) (node (node (lf 105015777091751) (lf 1153052355081388092) (lf 105015777091751) (lf 105015777091751)) (lf 778319) (lf 140753999085758) (lf 9298167903037351002136))) (node (node (node (lf 113261375774854) (lf 9298059835337991585850) (lf 113261375774854) (lf 113261375774854)) (lf 8657575985) (lf 16040960235) (lf 3440961)) (node (node (lf 4362330137) (lf 747672308961034248) (lf 4362330137) (lf 4362330137)) (lf 100949364644900102929465414) (lf 111225898279995991998988336) (lf 3506553)) (node (node (lf 96218744414351) (lf 8707691961886615994416) (lf 96218744414351) (lf 96218744414351)) (lf 2023575) (lf 113643491687329514818043960) (lf 109963645616186)) (node (lf 1405189058732695606) (lf 1925349) (lf 17249050817) (lf 6863008537417445982238)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 138001528610987) (lf 16443613413) (lf 3350935)) (node (node (lf 2080579607) (lf 950352990869733412) (lf 2080579607) (lf 2080579607)) (lf 5302198343) (lf 1135039063399416036) (lf 3424597)) (node (node (lf 126456052375686) (lf 1062927584633257998) (lf 126456052375686) (lf 126456052375686)) (lf 62127843434569) (lf 9445818464107210014896) (lf 131951596797976)) (node (node (lf 16174686383) (lf 936849882932019256) (lf 16174686383) (lf 16174686383)) (lf 778333) (lf 2056379) (lf 123159127523406))) (node (node (node (lf 10134610055) (lf 131954818023496) (lf 10134610055) (lf 10134610055)) (lf 35738356146207) (lf 16577781927) (lf 3195173)) (node (node (lf 31337759285257) (lf 950357389721616432) (lf 31337759285257) (lf 31337759285257)) (lf 128107132035271) (lf 16040943791) (lf 3162467)) (node (node (lf 1941669) (lf 1098968476816998436) (lf 1941669) (lf 1941669)) (lf 696403) (lf 139104933028083) (lf 1490998)) (node (node (lf 12416491669) (lf 1071964470836232252) (lf 12416491669) (lf 12416491669)) (lf 794717) (lf 1153060609606910172) (lf 9297870665461944008728))) (node (node (node (lf 13423018121) (lf 9150666020136072118318) (lf 13423018121) (lf 13423018121)) (lf 12819226783) (lf 136905372803273) (lf 3211569)) (node (node (lf 1810581) (lf 116012436029500) (lf 1810581) (lf 1810581)) (lf 647243) (lf 70926084186217) (lf 3441009)) (node (node (lf 61026049810447) (lf 9445561721537805353002) (lf 61026049810447) (lf 61026049810447)) (lf 778329) (lf 2023667) (lf 136351119769646)) (node (node (lf 135801968418983) (lf 9445831951809099235396) (lf 135801968418983) (lf 135801968418983)) (lf 1153045214430691536) (lf 70926889590881) (lf 105563719991326))) (node (node (node (lf 3422724115) (lf 8855446067257749012544) (lf 3422724115) (lf 3422724115)) (lf 141300197744817) (lf 16846282987) (lf 3260741)) (node (node (lf 158336117375006) (lf 855758700152324104) (lf 158336117375006) (lf 158336117375006)) (lf 131405666967755) (lf 132507192107185) (lf 3375485)) (node (node (lf 131403384971407) (lf 936845484885508144) (lf 131403384971407) (lf 131403384971407)) (lf 5973385289) (lf 136905641238713) (lf 131953878499386)) (node (lf 16711622839) (lf 1990891) (lf 17248952545) (lf 7379535385880762466334)))) (node (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 1126004372998013082) (lf 15369543845) (lf 3293449)) (node (node (lf 10268893331) (lf 950356289807319082) (lf 10268893331) (lf 10268893331)) (lf 13893165191) (lf 62129856700463) (lf 3424599)) (node (node (lf 1342130966965370923) (lf 792714902304587796) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 62128917192777) (lf 9445818463007429755056) (lf 95668115193886)) (node (node (lf 1378133375436873746) (lf 8560172056890246201400) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1810643) (lf 70926889558125) (lf 131955623329876))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 34638307647519) (lf 66528037642313) (lf 3326245)) (node (node (lf 101715094446217) (lf 1071972721602969648) (lf 101715094446217) (lf 101715094446217)) (lf 114912455598217) (lf 8855513644349823500462) (lf 3228009)) (node (node (lf 34637904994347) (lf 828753594928267302) (lf 34637904994347) (lf 34637904994347)) (lf 1744981) (lf 139104933028069) (lf 1687630)) (node (node (lf 101167016476820) (lf 1071971067906097212) (lf 101167016476820) (lf 101167016476820)) (lf 1024093) (lf 17249001711) (lf 131951596797976))) (node (node (node (lf 43433863667727) (lf 9150593966940080570422) (lf 43433863667727) (lf 43433863667727)) (lf 4362592305) (lf 1117020816129425608) (lf 3277107)) (node (node (lf 86441664369572064459407374) (lf 140746078969916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 7315480645) (lf 70926084186161) (lf 3277173)) (node (node (lf 131403519221931) (lf 1062942977796046890) (lf 131403519221931) (lf 131403519221931)) (lf 1777875) (lf 70926621139049) (lf 109963377180726)) (node (node (lf 9076626847213796245654) (lf 9445831971600308535400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140752589619408) (lf 70926889394241) (lf 131951999451166))) (node (node (node (lf 1220629) (lf 9298276015816687157320) (lf 1220629) (lf 1220629)) (lf 140750441922744) (lf 15772246187) (lf 3457353)) (node (node (lf 160535408844804) (lf 1062924286098374664) (lf 160535408844804) (lf 160535408844804)) (lf 113813078204559) (lf 141303419363505) (lf 3506557)) (node (node (lf 131404458745999) (lf 1098975073886765104) (lf 131404458745999) (lf 131404458745999)) (lf 8120901705) (lf 9445854497302812360888) (lf 113262583201856)) (node (lf 12953526425) (lf 7852597349) (lf 141304224751809) (lf 7822284265248361283614)))) (node (node (node (node (lf 1543577607) (lf 109964048269376) (lf 1543577607) (lf 1543577607)) (lf 1423205656265465914) (lf 7047274567) (lf 3277077)) (node (node (lf 10671546515) (lf 950363986388828202) (lf 10671546515) (lf 10671546515)) (lf 57729259986953) (lf 13503516619794991923246) (lf 3490139)) (node (node (lf 15772016811) (lf 747687702123823140) (lf 15772016811) (lf 15772016811)) (lf 132506252353743) (lf 16846332147) (lf 109961766567966)) (node (node (lf 16308986035) (lf 9445831945212029468728) (lf 16308986035) (lf 16308986035)) (lf 1728715) (lf 114852675792889672658419804) (lf 138553498501216))) (node (node (node (lf 1188989884648439812) (lf 138555109113976) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 12953575599) (lf 13282196226605860044872) (lf 3326247)) (node (node (lf 972878684850667668) (lf 1062965522482430002) (lf 972878684850667668) (lf 972878684850667668)) (lf 128107132035209) (lf 62129856946257) (lf 3244397)) (node (node (lf 61026184060967) (lf 1044926379994873894) (lf 61026184060967) (lf 61026184060967)) (lf 102762974726248130400632852) (lf 16712114389) (lf 2031736)) (node (node (lf 31339772796967) (lf 1153049056546455612) (lf 31339772796967) (lf 31339772796967)) (lf 16980353237) (lf 16577847487) (lf 9150485864056349065240))) (node (node (node (lf 113810124955783) (lf 9150449853951027707962) (lf 113810124955783) (lf 113810124955783)) (lf 4362575921) (lf 7449976939) (lf 3244349)) (node (node (lf 104464276209814) (lf 1071986467847127148) (lf 104464276209814) (lf 104464276209814)) (lf 1495254456089575498) (lf 62129454063665) (lf 3408249)) (node (node (lf 105015240155279) (lf 8560172049193664806954) (lf 105015240155279) (lf 105015240155279)) (lf 1728711) (lf 70926621024313) (lf 131953610063926)) (node (lf 66524816023607) (lf 942183) (lf 70926084087873) (lf 7084333437505344225310))) (node (node (node (lf 1243039678253408260) (lf 9298240000213807661152) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 5704851525) (lf 13429788193594314408036) (lf 3457357)) (node (node (lf 1324114369164197927) (lf 738668408241160206) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1071971074416656526) (lf 132507057856689) (lf 95667712540696)) (node (node (lf 1450033) (lf 8781713125362212110384) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 9445854496202495295672) (lf 136352327729216)) (node (lf 1116998273120780440) (lf 7315693605) (lf 141303956250849) (lf 9150593953745941037086))))))
set_option maxRecDepth 524288 in
private def p17838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a84344461d8d42187230bc6a10c2d196e364865a8c3f1b2430f43e38dd60f8a34ec6eb0d850f8e35783e2872b1a7c1ca469b8d360e5234bc69d07290d5634b83548d331a641aa4b158842040a589c0c50132037a4eec54713b92bbe1c68aee950707d45414a5b8662296a4fac42d13e9148e199852280eb0cd403a434d86620d321a4c33106912b862c18ae095b708f456d4a238a9e288a588c3bd161f0e0c1e94b0d870a0f4a585c3bd16130e0c19083d0960f0e24227857a86970dfc1e08331011a0d2a582c39b01a10d2e29f834a9607113c2ba4b01881215141f6845294cb15445324aff8b06295a240c48115812bf6213845695f70acc1b446818d5a1a02339c6730cf52be62bc857d0a62110a346c68d05512bde19083d68de30dd42e786f10b452b660f68ad893f727ec1344af58a7615e2579c5870b0a0fc2578c3a90b6119d6371867495df15340fa857c95270e045494a57849a295a19ec32f06792bb62338ac095d71b8437186ce95d31784573c54b0af12a4e2a18a9295430a445504ae5870e0f4a341c6f90d051b4636986d095c715042d84ae18bc2152c2e14a5f848e297a549c331077e2a4a378c56503a7074c3784adf94de1992567cacf0ac92b76042800c957f0cc41e0808d157d074e37986de83a307441b381d295b7154c56b4ad9811602741c080be95af179c55c4ad5865e149c19f4a59848a2962569c387013a07b45544ad185ea01a2567c4410dbd2b360628acb814a093406f4a0f8662283a564c32f04fe0cea562c3871589196637c8658958f0ef4562c5f307a529e61e08a78895f12bc5604ac38366034234ac6f90d2a0d52560c54f0aa20fc2506c33114192afe1c0834a8cdb0c841c183ce8cd719b43354abd81122aee1e180d08d0f1b4c3434ab98b06170a55bc1f701752ad60fb827a956708ec13c4ab18bfa2ab24efc24713bd2abe2f28aad87760f4a555c377086e15a2554c089017d2a9e1c28a72954b08e44ef4a37866228da043c08700192a8e1e185890b592a8625382fa953f09042e183a901bd2a7612089d8953716342c583f094470ccc5114a99829e25d254bc33106950d1e19883468d571ab43554a95878616a2549c08b06952a4625485c6888711242214a27884a101c5134a8f895e12cc1f84a8d8a6214f41f84a8b8b02086c2d14a89878616ba543c4a109460fc2542c38d017d2a0e1c68a6295030ef40684a7f8712113c2be4a7d812e026c0064a6d870a29b253dc08901a129e604580d0810302040064a77877a29d61c285eb07a529ce1de83d294e30a441644a6f8de61bc2536c3bd0c020f4a535c2ad0d1b1a34339c6f30ce51a3e371868e8487090c05289de94d3163c2a585ed0476170a2fac3850be9299e04c80be94cb10942e049ed93da1bc2221c54b08860fc42c684a10b81298e04e80be8a6f14bc29b83f08beb0eec2fa83d294c31aac35686e694bf02644ef4a5d803203da52dc37d07820d2231cc03f086318e43758612885f10c4217836894b3163c52bc5530b850fde1fb8559087115fe218857e94ab00ac0864a5384b213740c24a51880e114a527c3d907b6126a526c56f0d8f1024229463d8c7a1b6c363849a947704fc51d4a4b885a042a523c03102111b06360862e8cab10ac52346318caa18c2524c0a703d1291e0188110948b118c0a780510231290e0ad8a4188562872330c6c90cc128fe39e873b0ba61d0251ec0510292046251dc423093528e630f86c90c6528de1dc834a946b0ef41ea4a33878616b2518c6b10c5928be14a800c945b0ce41404a2b82720456028811494530fac1f7811100160682513c4eb08a91b161fd80f88aff00dc08745778aee0d6c2bf46b78db61ada321c101000a0462303c6430c0e1b1424d4a258c8a182450246d98286061232fc6390dd619340c146558db6197a312c3c30b61036e06d80628c2311d41d5460d8dd61952295c6110c4901f6295807d0c1a1b622d9c417051516ae2d5839b0b65197632e821c9447162c2914a21884a114a337c66f0daf1b2436b4a1f88fe061436086bc943b00c408646c18dda193a307c60f0d811ac637586388c13182431e465387c6183c358462b8ca61b243154a1b88c2045a50cc48f142f11a450ac46b0755284e31c86eb0c99284632681868caf1bb4321460b8c16195a310c417050d183630686208c831bac3204a0f86fa28361e0834a8d7f1afc505c6db0c61282600a80f8940f0ee41bd83d0940b00940a481008c4f1be43134a0394060c4c183879094071e2418587828f63077c0f187b093fb15644fe4a018042108408049ff907a20ec419c527106527f62678597110111b6236812093f71b84371866688b7116c3e847d98dca19de369867688b71f6421b87d688b3116c1f2845893f3142c0c945ff870a17fc1e949f7818a03724fac1690b2311cc25b42cb8432164c2c883f0858b0b2c1ac82c4868b0d144f9c413051511be238846f075527c6063800c93df1a94220c6f30d1910fe22083d9087d27b637986a485bb0b3c16e49eb85220c02109c58f0b8903062398120817703041ae80ba8423084c1d4821093d3118423f49e78836118c24e49e582ea04424f1c40908a12786242848d07e1277e06680de93bb0de40f0856493b7131425f89ba871f1dfc3ce80eb0e510d3e197834f071e0cfa4ecc0c501bd) (ReplayFast.packedGroup 6 0x1ed260bc6fb01d61c321cac3b7072929ae1b78a6a8d1b0dbc346456786f2159a5f7c3fb01e92e3e1d68bee971310945c747bd885a2e22122c3790f79066e122819a8b4f0dec2d34c15870e2ac2609c19f144530461808297001909d62f88274981f15442a78a9b150e1712567c527159e0cea17cc2f9075530360dd81b70a4215122b3c54703c2159a605c21b0729302629d85aa96470edc5914c0783ee09ca602c08915052e561e08b9498070e0c18d86f287730dec1dc834696570dec1dc8b2a980307f42a585ed17512b9e0fe838d15cd02ce2a381e101652ffe1d485ae97fb160c2d74b91875e2e42106c20d07552fee090813097f316242d74bf7832209ea5fac0c90b120eaa5cac38117292fce120827697e302940ec4ae98a760e340fd8ae8974317a459944699742123c23485c097df0db41e245a787720d222d0c5a10722169a376c3750dd92fb6208828a97d720a4411852710552fa623c83f095eb009457a4be7838e2f96215810a823f185c31a4107823e041c1f84be3885a043a27dc4fb14a12f8615f804c820f041c00647f78856043a0bdc02b004e05ea3f9c7f704fe1fca5efc46102312f760d8827a97b7048c10b4bd985ca279a5ebc02b021117de0fc85f697ab28c45df45298806146c2944bd3823a08625e8c02117712f3e216810c979b193c0c34bcb8042040a5e4c2a708752f1e2318118978b0fec263841b16d203d25e1c4c71783106c21d4bbf804a054c5dc4bbd88be12f42cd847e977702c401e4bb9884604025dbc05117492ed601f86150ca12ece080843b17631a7c31f4aa983ee2aa25d7c715175b1cec07486fc975710b450e4ba9871a15f25d3c01101ed2e96231813b030e2d5c08c4ba3804a108457ac13d030e284c08045f78bee2bd25d0c467091d2e7e19582fa973b0ae43644b9b880e103c2ba4b9988160ae4143482d886e20b25cbc18d04f12e5604583489727104420985aa97230dd418a8b8a971f13ac5284a898b062a225c6c79b0f6e03a43eb4b8b8bb22d8a5c4c16902152e1e3b6870301d21c6a530ca610ad1279621689e4970b0ee41bd83d297070c543874b81875e0f125bfc3af062a0f1202fc05f00192df61928b7b8a2e0bd42874b7986fa0b225bbc5f1048209e25bac09f16de038a5b9cac10b8d2dc64ec809f16df028c0064b6d8b02168a5b5ca9b095f170c25785c496d310ec065c69f0c6d027e065809f01bd1bae06586ea954b027c5524b6787862c9e06280d095f30bd419442eb859e0baa57bc48b0b5d2a7e0518af88f7b0dc41bb87bc8dd317cc31583d30d330d6c1ae8a9e8c631a642b4462b873a0e6c1208b270c4709042e1452b8952143a1cac58108fa16921a7c38315ed038603080e08683031c19fc2d307550a7e06480d0853b0e5437b429b8a8e0cfa059c32f05361a2c34984410d2a14ac36f80b3053e159a14dc32f069e0d0414e80b30c4614ac34a86e905350a7614e82a50d2a1b742b342af85760abc1b444278852109c1b442218c620882077c0ef0c56062a5b2c27f06792d8e2b28a6194c20f125b0c7110e5203a43ce4b5f8b1216bc5aec12904312d6e13f82dc96b30c7c1ea433f86e2149c1da833e960b0ea45824b578cae193a5aac5270ac92d4e29d85768a0b14141e74b518056012214dc29b0acd2d3e2128a9a969b0d9c0724b4b9536170256bcb490b06179c1e185af081e2b5c57685c49693179c2c18a32968f119c1f84ae78bda2b9a0cdc0c9033508562a984b1168d066e0cd858f04292d1e11e8a9b0b852d1607c86718ce218da5a1c38714e512b625884ad07e12d062088286967f0bc406e46e7870e2aba33fc6ef0b3d0b761d982dd0cfe0cea34dc5810d351a6634c86e6967b009c0264b3b8d4219d42b04b2188fa2c8416d448782de1642240c48709012ce6209828885cf0a3c173405d80ba0032578c3c315e1279601889e495e32bc455d4b3793e2034235cc38d03f6152c35c4b358bc2160c599c54b0b812cc604c89f6965f0e5c068439387260b7a596c36107552bfe2f28afe94d709fc1d98a6b06790cfe567833e965702341a44b2980be27da593c36701bd2c9605289f696470b7c590c3930b3d2c7e2a9824d0b912c76013804a9633091c550c58f0b851af6064858f163118a6343862885c311ec170446f86f61af2050c0a115410be623782f905a52c6e14782e893df27bc19d467f8cfe1a4258cc5c105de0eaa346c3b304fe1a3419e4b1786f62aba339c2a90ce60b6a57cc09f00192a860ce80748df3104c14346f3877a0f42378c0f70d82062a376c3ad0b9e149c1e289ef067d1bae04f80748dc7160c2e246e188820cf236dc5e514b11b4e20582868ac31b842b0434d8d421b4c36d827d0a4a0d32370c35305511b6e21b85d90ad51b4e33a86a1086e176415483530ad11b2e2c185c085cf0b3c17346c988160a0a361c02d06d11af61dc83ce8d7317a457c46ad87621bc2221c5e908850c7618e8aa0879b101452e4341865e0d02174c3c705d10cfe197833e86770cbc19d43c5878a0f3206bc3c901ad0bb61e382ec85cf0f1c17342eb878e0baa1cac6ad07291a6635686988c2b1b6c30a462f8dda18ba357c6ed0d7919fe369867e86ab1b8c1aa46a18dc61b8234bc6f30d2d19ee379867a8d371be434d46638cc61b2a34fc6630d7119c633186708d13)) (q (ReplayFast.packedGroup 6 0xc2c23e82cf076e1a0454543919806091216ec54703be0e42122cab105ba169c12283b70e161c1c13f8527086e0c4c59d867c85bb0b74558870e95d709f459542dd956227fc2d382450e161c1c384827f0a4e0c1c16e49ff877a27fa56acab10e091a0637b868105bd25261b085c08d1b17e457b4391876611f4293856512921b7c33d839086a70ecc21b8b650d1a11041a986df1555169e04685a6956b17bc52c4ab181ce1cca548c55304961722535c55304962a424ebc5ef15211a3e2c083b70ef2275c19785270d161a3c60586f5059e167c3bb847d0efa27fe2f78b5893af0edc3bc87750a4e2b2233ec67d0dea2c824eac5530b8119fe167867e93a3187c03c47bb8a8e077c2b24629808e18a43dd499d880e11423ddc0d3182e1eea4a7c617007d138e1e184e2905b201c0c088348c53039c31445a38a4e168a343c5410a6a2a3a314c0470ef50abe157845689d310dc18984e889c7178c57b42eb8616015c17543ed8616015c06b862905d50f9e2928a0e86a31a1c34840b386a22bac27140478166011c1c3808903ee02fc54081b9813627c2063c47d164501d6217810e808f02cc55a80b303ee0224023827b156e27544a78555025630c40f8899c808f20e405981f7129e02cc12980d30aaa022455b85f1185e11f461881f113ae09cc2dd823f00ea06e40dd812f01f6266c4ea855503420fb4229804680eb15540448ab713ae11f41f38c510242266c58081310356011c0638074808f0034023832b105a30442b189d093af2754095899c93ab002c04b899f817e0e2c026499d981a311c0db40458792030c2c080449337009c0314999847e2a424a7cc33016702cc4a78bac815b02b40588a6a930713b42e0494f877a1d0455885fd06b60e0c1ea8b490b0614d42d785c109da0c9c25889e091db2e4c14142e180ee14941704833857e1162084c109021600d421745a786f628dc37c85a69023179c5fe40b3816620cc476446b8be608ec61a83d287d311ac20883ab0b26123a13bc2b50da502ce1f48833175a09dc1de80b3097215542f98b0f08b2261c4eb4277877a02cc23e84b90b2a15546288b01036617cc5878277133a27543da823d086e078440848fd86e22b52431c0c90b1e085a419c08d07d120be17883aa88d71044235848e87d7101c22883eb091d02ce2ca8555011a02cc4ff808d01a62ebc43180b3077a15542f98b0f08b20a144eb89cf009e23f4152882e8167023441980d3175e2c2c05988ed8a4e1ce2059c24500ee0f240f5872f0e721cd437e8095016520ce046886301a62ebc5fb85f304ee08f44198c55133d218e0698baf077a16542aa8345011a0f9c0d681b30be62c3c13b823d047e08ec5fb81211602013c62a89951332260c4a7899b11da081c152886297ef17cc5fb43ef804e01221f4cbad077a31341f480d1075207ac2f983d507a62c3c1ac835b06ba170c2e0823f14960c9c02782f5189d0fa61f48bad037604ac62d43e9975a0ef462c8c4d0b2a155462883e916021cf423e8c6104e209b41f74c61961e261c4ea43ef8be609e21f3c3e707de15121f4cbad18b2316c09583bd0aaa165406880c7053e30340db83e90342317e11e85f304ed3176056891c98b717cc13d4c5198a2312262ccbad18af17cc5c24c558f6e07843af4c538aa6171a33fc581181619fa628c3e907de123a626c0d3175e180c1de80d107522c2c1ea83d306b631340c88279009e07ac1ae835916b2170411f8a4b00d2313e01c8b36989b09ec27c85c098170f246054c4b86122e024a4c9490ac931262078544988f0fa40d04c4587320e9c0684275847a09d2050c0c70141310e38c8c4181d21c0254ec099153930be6178c3d0ef930fe29387a280e301c44ec4c3d953e2a7261dc055060530be617877c986b0d6c5504c2f985e30d45c64ab781122ada0f8c553047a02740f880bb017e0e2c0ec8c398056013261acc39106930ce0448c34808b29bc22083b706e2149c19d8c33008930e60fb8089187230d43cb4c3986ea02241db852713de1e241c58c25186f02fc04b800c93df0c4413f89ef078930d61c0898b14f230944f84c3385ae167a617cc2f0f4530c611d80c90b1e085c0fb812304e530be5c68ab587862af41d485e70b5e04b455a4c2d86221e22615c525157d2f4e11f8ad6957303a43874987886e1cd24c2c26915be1682175c49705d50e4e064858917a50e461c8839292bb179455c494983a6167a104c20912ba261c10389a2841308244ab820312910826104820513090d0619a8340985305740ac85c880eb025c03a4a0d813600e24b4c339122d0b26164825d04c625e2164c96904be2652161c2c90586102c145498b972a0e04506496192c2262c10389b88d2f1e7c2b5c0eb0e55158e18a830b0f1d011619783b30d2d010e021800100890d462b183510ad529ae189843714d5302e061869a8eb306ec0db852103410a761e487530eb21d7c3b18c0b0b02030c167829c984f08a41168752984b026c02380bc941b1be45064af1819229ea506c08b14190b861708af09847160c12785c2867b0c4c19e4c2195ba2aea60fc3c10192307604680d0867b0ecc13f8379155610dc36f86e5088219dc19e80ab0559306e1c1831b07a130662928a97877a0dec0468a968493029412489d881470ecc5b24071814601c400647b5886e) (ReplayFast.packedGroup 6 0xba616782e897171a2c34182e6961b152c58c45fd8bfa0f52300c60116192d6e1bb852716b528561e180c9142a21d259bc53b0b061784519447188e20b4a347c54b0d1e29d2558c0cd0b1e091c10b43df87be040a321c42308c6052c3214a058d62190450283dd14792a060808bb108712106203848e8f0b271c4ad814b12890d9612780610b920e941d4830306ca03922dbc7850b9e176443943a790822cda1c3c7630bf21c6205ec7dd0f9d026e0448b430bde0e1c3798b8b1082026c05e8b3d005a2a0419383a3074e0c0c2db822c90db172c55847e78f421c9c2fc87a28fbb011c41447db849e2c4a114c2290fba1f9c11387da8fbb089411587dc8d8721b413f886a845b026c3614229845208b25c5c089077a2cda4c5c98b05092e0608780b5085d2dbe42287df0466210a417c0d9105d276e5b789db136612ec4da4b6f936e26f426889c0837313cc54240bf8702022c53c81b9017d2d9605b83ee96c700445e58aaf946203da552c13f0939180e2c183c3018a2abc2f2835706b60d742e082f913ed08e611c80cd154a2dbc06f434f8c060d3a5aac23f172d071609a81c4969b0634139462b84820314315807101a127b64f68b809677295c1d48aca96470ef42ff4037806e0432542c4430b162e8253eca7d15091bce1c386f296430264542c08903f707ec5424b17814a276229ec53d080e15da512ca2514792c062a585c695ef059c520466f86660e7c1d08be88a5b100419c8a2d0cde14b20e4c35d039200d62bf810f006a0da2578cbd501ed28262118af4848b173c12245f98ba217e248dc3ff01f218b432084611479245648a80150032246a48ac915002e249a05cc0b90582013a201c4031411047e009811f007d016e0288a4500b61874324463f8c7e192c3214ae3875203921a8c60316b10ba6051835105d12aa61b2835915512b7e1208ad695ab009c0334ad3818a2af2558c3cb1557011c39f4a8b982e1c12531c8fb054a26c2530c389070a0caa51cca37104a20dc2ed8834946f1de42ec85cf1079047e08f83cc94530dd45304a2387ea108415384d108750e462c78390941b0be45a649d3878230724e6c2fb05fe0a5c0314999871a15e24c1c025027a040247ec583077617942d6487587862fe223aca590aa6048423a85c090e3163c2e041f1811207c214fc077053d214e22684471535028e1b780a290830e2c612447788ee048240bc1cd02ca082c5148120869b0ddc1a647d986ea2e2a3ccc54b0bda26623cbc4a917411e1643a85d310e11de63d085d30f491da640280571041112e22587688ed708d44294769888a0fc2280c50113051d6e19a833303411c2e02b87948143021405046758aa608f42e3433d94462a1a155c6850cea0aaa056c0ad06791c0e60785c28b530a2c5f68ae289d329944ce89e30b5108b611684e88dcb198c31f46cf80f228e407c46cd810e283a154c2a90fb22aaa347c39b0b850aae147830705551a06018810e8cff17046098a868cef104420783468c630de40f085470c610d4e18983528c53009c006462786e22d52063c527018d17e607580468acb1e6413f878c8ac31d440c087a28a83149c54544e9845e2102271c1ed14c50a7e1de829e888300c403142e7860e0b9a1e4c6ff03021c3a156c3b511f90a761bb8437051e0cbc318428d8cc618da122c3b101af0dd45b140c78626110205dc3090ed1011e122873b008e0e1c0458b95077a02ec1e84047808e031c3bc82450e760e1c1de83d10112035c5ca80bb946e262c15b8c25017627c456140d7848a1cec37382450e762b4c063828d048a1cec5a183bd018e2b4c578829d01ae1d6c2a387990f0a1dac555821b03a60e52146c1df0eb5035e2f78796818f091439d83bd15e2031c5a185ef0bca0dc419b80470f021df43b2852708fa13a434740c78e7609145a185e509c6031c29380d703be205a06bc2450e760e1c1de83d1168617942f784e3018e022414e8c3f15e2149c1b8832f060a0f243c68c270ec61dcc13f84370a8e025406186310ad20a3436e86e50c4e196433b80d7038a0ab402a80fd0076283459b429d848a1cec1de83870112309459b40c789c61cec1228b430bde17941c383bd07a20c142a0844115e2031c0ef875707660cbc60d829c818f091439d83bd070e0f44182854108821cd4122873b077a2bc41c383d1060a15042718b430bde17941d98371065e306c14e85470aca1b7c33d8a6f018e1d022a0c2450e762d0c2f7873c89d30ef457883b3065e306c40c867f104111061d9827f086e1102271c73b15a609121c8c39107550b363138095018608cc60580d7059a30ea141c411050511061bb856086172b7c13442e18a8214d41f84245808e18a41228ab1077a1a0417087090bca0dac387830b162e1c2c2208b0f0e0d110614c843704fe0c9c4e986c913990dae2c184e285c3091455885f90e1e17942c183bd18362abc5c283d50e0e0d6c1b5870b060a10dc13f85c10766124425a86ff030213a436686cf0cf6110459d82e116c917e612283bd0bf22d62340c04715a9091655882450e2519f61c1831b079d158619d8691088219dc36f85608723163c10b82dd88ee0b4a122c24515aa2ac4340870b06e2149c1c8870916161c3c185867d0e06066c16e87008d03091456a8ab107221c2460c8b0b0e1e19f460f87028cfb))) (q (q (ReplayFast.packedGroup 6 0x7a21efc33107bd085e003889b07420d840ecc26b04e2170a0cac39706ae140c282400781e2001c449889d032a225c12d81d90856085c317864f030604cc5208889028a22a409881e98666101c5a341e780562f820ecc19501e204c40ca8897113a22941fd80f50c5e193c12d81d9110a2d8c444818b0306131c26e8141115222b42dd889e83cb0cc400c81e483b322940ca88970662076415281e597da22820cac00711260ccc0ca88a9085a2eac44280110872094c0f2846707e20fcc203840f01ee229445586330aba196c05881e883cb10e41298007112606544548bab110a004421e80f30c66196c0f381e517c9079e0038893032a22a45d58885002210e444e80f30c661b5c330865b114e094c1998335114a124c45087cb115615742ce852903ce22623e5c33113e5124e0038893032a22a45d58885114e0a9416c88a306e6222400e811e8873227412e8007112606544548bab110a10b40ed833306be0d841ab843908ce0fc4203840f08222294455857b11420b1c2ae82a510d510e621e8195115210e427b81928873229c44e83a1072e22b42d7859b10550bee2778467096d07960de81e4832b10f41cf835f0922065406987df0872124c4fc82fb00d1124e1af839f09220c0c4448439032a10f444e825d0ed110e63ef849107420d84249419589220e841b085c106be0e7c248819505f610f41d08361092627e20cac7df092210f4003889307420d842e4826f032a22942838be5163e1f2c3e984970fad06563fa8885002210f444e83fb083610e4362862d04ba06523fac7df092210f444e800711260e841b08bd70b922c7c137825d0f9d1f7e248849587422522249c26f0b91065620d849107420ccc19a83610b92125442387df09260f8c1268ab1108606840ca8844892b12441b083a10b920ccc19a8495092e1fd41f1824d156221540d08859032b065444c41e58162079221cc3fb0662221400886c50c6e1a7c21c843b0aba0a6415288ab1672228221ec00711260e841b08c2887bf0a6415282851141076600880f30c6a185c0038893178a010445481751111010600e803e800f0cc40ec82170c6a185c02088a10032001c5b1888500422eea003c2170082228400c888915e222a400383df037e226419981bd066a068444e86330cb6097421e8897027a303221ec3a306c603741cb835702c216ec1e9843d09e608ec0c9443d915a076c1b08357114a15f42af8a4916c10f7e44e82170c66196c12e81e5014e02c444283a306c60e5c1ab83df114a0f461f7804f01ba0afc1e88bae87bf18b43588b15004a2d8c44440418c6e1a7c31a8617066210f445183df114a2e7436488850532004401080b1008110f61988277114a27cc142842111560a642ae843c87bf0cc45f688a70842134421d84390532157459c88aa842f03d419881d8800f0cc400381d9880a0ffc4508bed114d001e003863b020718bc07a4007913e070419880070c1a18b40ec8b15020622941ec80f7003200444508b9d110907661988001004203dc3628885080a22945ce88a0800f227444f81c106c2076c1b180fd03b20e8c1d08333066a085c0d088990406065c0cc800707bd2d8e19a8628959f0d5c1d54ac988462efc372849c945b039c01e497f883600441538b6892fb077c3e6436f86de2b2243dc27f10f50bde1af82f7075525ee4ea8250909f108c5b1420f879a30744d6420d841e0832385c70b12fa133c4bf470b897a130c4bd42218e161d4210fc4ad166903e611080f883cf079c10f81bd14590dce17a803106e51a3e27c8af88a5b005c29641c986ce072202dc14f00b519fe1148b6e8ceb0ed433a428180320a0219dc3af067517ae0b9884e880317ac34740b5880202d21a6c58f0cfd0c5e18b834c86a70dc41a9467586e22b3a10ac2150ce91b6612c86d896d32da40794bcf87820a2a5d5c02b179d2de65f68b79168105d60ba8baa983b0ffc07b4bdf827201445ef4c1b86121e4260bcb830e1930461ff8ba6981f0d8c1d54c0d83061944505860901ee0f644c14bff82de03025c5c13b08c6081c08b4365896a0d92070c24f01c11a361dd85890d192b8e1ad86ca8693151c0498694868f0d1c0da8348957f0e2416349d7847e275a54ac54103a6189a318c0930c6127be1268a57014a2b8a1b9c17500cd0cee1b689ee85cf0edc197827f06de302c33c868b05b6165c19d42ab84fe0dcc5c582e701560aaa532c59d05b51afe22f83ff08fe1afc5d3439d873a2ffa4f1c15b1439194e2118652933b07e413d45398a7216b2274c58309d10e06532899d13c62a52045c381157e022c1e080c51586299a601c3bd08d52b1e1c18ac6877311bc13b83b897f30afc1954b5d8a960e24429857c969f152c5808b4f0b85052649a89050292251a428c1731495213e0e38a4a8217042c52585510d95140628083d4909703245ae48499092212c2ee85d7109e2cd44284bf7901a20142eb8806979f05745e74be986d2072c03a4a01883610ec35986b1029628025eac69d093928b610081a0816b005c5164029805202d40244bb3884200945d94bcb82ba04325d8c2b71316012a540c287141e0a2a338cb43065501f62108a8080df01bc28d807c85031014140867107992e2e5c580a295972b2c1d48b1e972f176c0234b95953e0da25c9ca6508ad22e6459859d1171) (ReplayFast.packedGroup 6 0xba201bc03703ad09be13f87ee806f0da4217803683db02740f6824d04de0d92302c3ed0f2518063a787290f4217bc4ff80690f26015c48945fd8a6a304a2f4c7a10b9306043a743678ee2089c3a743658aa609345f8405d849e027c02e40e3849e0d94030836701c5170e2c681208a5f171c29785c88b4b1b2c2428ac08b33241454c89468ad32a6c599455d92ca25ac0e089348a9b06043a1452f8b061812296c54b0a532e6c23441b983fa30040dc827a8387070c38143c586ea177c1d88581043609a433286670cd229bc35086ab0b4a15a426883c48a4707d42a68998842709340e18a56819b163c066824716320f441094505877617f2281c2dd04190d1e310834685ef00cc17b806689f725640a2890289e7162410c44e58ab214b2261c42b0d010f661ec83db093912fe0fc8b5288f315bc22b436f87660dba21ec019080a2bc221cc13d1265017602e8b7483ab0d8c1b081d484e701cc139443195c62ab2137cacb02ea038a0c6c42f14a901ce039818d17e601cc1378b7083e31ba403941b796220c9a039c18d00e6317c03981f1175d01ce0c681910e5e10c45d78c31156e0224005c12b036e1d640058073133d10c61de8c570e7217cc39e8b0f0c022b1422c87350e7e1bf421b827f050a07844cb43df8e7a11f43a04271862a1cf211bc237106e2b5c51b423795ae28dc41c85cd10690636138862b03ee2ebc0c6827104d607ac5398b11077a0d641ad835d046e0f542e385c314962b441d4803915ba034211bc1f7009d08c61d285bd060508a6114867f07be08c411b87ec87bf1dac3f443d186c228321cfc2f901c90cb61c4854b0bd22c0a18dc0c5153e2ca461041fb95e628ca04cc09903f50c66545831901da039c39243198ef603a438e42fd85fa1ecc3d887b885fb0bf440781e110510bf60ee87b1102900f601e843117a10bb6297852285871b4427240db805e036a136c537146508765b584b6842f04e45ef8b57030d06962e981a48407162c2c68a8f16e507962108a248387162c2c68a8716e5069618a89ed072904364f2894480ff02ac03f40f1827e03c207fc145030d03e60e38171148d03c621180fe81bf04ec5e34007800e223c1d08397113a02440da88ab025e229c2d8859d0e8102de1aa813f0cbd01960df880e800f0d841ab80071136019408688a501be223405b81b3034a22640788b6516a22224449802517de18b43588bbf162a22a40de81c3113e09ac0ff85bb0ae903c6003889b01be223444e81a5113203c409881e5021a229444b80f30c66198412f821d0406227c0d988ab07f603e42cc88ad04da1cca0f4c421130507661fd84210875043608680df11190436032800711360e8c1b1839706ae02dc1e840df80ee02461d18b2e80cb043445188850122222400e835f073e0bf4032801101e61cdc39d8635061a253a048c88501be024444b81d9002203cc31686b10872043445183a1073e0ccc198819309fe13cc453847905b2112c18c41d98122085c44b410d8122225c003889b07420d840ec888501be024444b85090879037e4528885002203cc31a86170122225c06f88a9021a00fc00e80211112224c21689e2821b0f7c44240df800e226c44280110122225c1fd80f30c6a185c31b869f0c5a1ac41ef841b01be228c01f843b003a130c44488ad087209c44fc40df854e00fc00e80211112224c4f18175083222a4262843a812322140088007113603cc31686370c5e1ac434f864f01be228c04888a9099a0d540c388930266050c44f8be7114a0fec1538bc28123221406f88a3002203cc317864f0c6e1a7c31a86890c2e220c196810d114a137c1538091032b062c0768042821b10940f480df11460cc41af8357114e0b64450840b05860a2206fc88501be0f7c086817f01e204c41f988a4821b221406f83df114a0a6425f88a881bf221400880f30c6a185c020888900ca037c452810d021f13c457c410d914a221400880f30c5a1ac41d088a906aa224c21580310fee2a4408640df802203cc31a86170082222431b869f07f62f0c45483730a050196442819500ca22941ef8735032a221403280f106620d7c1ab82c717da04c2032c89705da13ec28288a90a520c6c00880f30c5a1ac428288a906aa224c003889b085618d430b8041111200c408781c707460d8c06f80648a5312fc44b4505802203cc31a8617008222240ba85039126008401f44fb8532225c17684bf1152109424980f1026112fe00880f30c5e193c31686b106aa224c2158493114e13040c38133028a28744444493880e13f422a4355827e2f42176c01101e618dc34f86350d12185c1e58883065a0cc41cb835711460f3c04888a505da0a6415183198d922282176c007113615c400880f30c5e193c31a8617008200fc4448021112610ac0ba8a1d09f622a409988a7097e061a048c01107f6137c1538041087610fc18c803f0086106c20f841d06f20b3c04883550d0a0bb20cac885000e226c0ca8493072e0d5c13883d2832b004425c8195114e0ffc28188a501e618dc307869f0a0a13dc28588a91146106c5e44505832a229c1ff839706ae22b41e784f911522ef444e4503872e0d5c2838509079d124e442843d832600441d1836301e618b431a86b10c2e10e444480dd003a1c545168732887304cc0b1815b11522f4444943f3884a)) (q (ReplayFast.packedGroup 6 0x24c44bc89c5182218d430b862f0c9e007c1e5819512b60cac25c84f1138e04ec0c3419592f23044317864f0c5a1ac401b83cb065612e427889c706aa251407f8af71225007e4bc89c51372136415181948037271449883ff11f600441e5801b1372304400f862d0c6a18dc13b869d0c2e1a7c4df812312b60a1c14c8023138e1a3c0208912850f11844dc83cb06560c9425c84f905c6271c20d8498804712ec5e0401f936226e41e588fb07fe0f3431b869f050e0cac14c8281171e1a8c1b688d711b60a2c4df811f003e007401189130d2a1a3c20e89c7097610ea145c11f003a008416a42878972142427c89bf138e0a945e0401b92620b644d8830507fe23ec0088c110c6a18dc30b869f050e0f9420589bf054e1344511843b007e251420d801b1796271a143c8fb050e0a2c14c837d007e006c00e802112262514521815b14e2019a0f8cba5138e07c40c386510c9a1adc320811907b60f7421d41f1827204d40f8891286e313b457c42f98d1e2eac4898945140a18b41e642e1862a30b2151c2a7054626fc36989b085ab244c5218944806b15b401a4229938e07c60ba8944806f00dc39d81f10d1a0ef43368b850bfe2d6439f87390e6a1d04330873683e307c416a8b110f6208a44bc811d12b60ef4064820105c2162455183930a4204bc4f0837108320be431642e19686013c1de80c905c10b560f8811d02660804096895b1686271450d864514162c4402788fb0256304449841f196860ef4064820111b207c44bc82d512b608a450b8b11009e1ec4170858915461234279852107e2106417c862d025e0dc649883cd0df226c217cc8d907560b8c320869d1456244c17c82f1138e26e409d8463099a1272170c8d9142e21041f489bf14c61cd216ac1290453271443a83de83e307c40c941f5928a117c56441778b1e171455082ef06b60f3a063c1f50f4d018617a8486806f018425c803701a6031439d8a73146a0ef45a18b0b06ba0dec18f89d913ee0a1458e88fb018e04cc0bb815f02e2271c4bc894506aa03be3588a10818f034458e88fb13622364033801b006225140778229059206bc4988745023e13f4063422991f626c425c850909f2048c4df89c712b6298c1fc8a0081df12e411480ef12f108a60c887328373129c11885c081c3154408840c794c626fa030c03700c2031a06ec0a10019018606283bd14e60d7406e8a350706276446c87b1105e01841bd828513620e14301869916761634090895b037217a408687390aca1d0c1b88746818f031c01b80c501c218ac3bd882d0373064c4bc40c78f360ca42b189b8806f031c0dc803683eb011c3df409d8ed21c7201bc037077a2c2c5c285ff050a26c404e87dd0fe502765c2828513622d0c1ca83ea806f0e3c01b879707360ea40688089063100de1c788d904520c642a5838d0a4602740fa8a83035a00da135c6b9063106e61358a6d018e09ac39281b9175909ae06381c504d612e4539835b13ae011c30042ab847e09e2135c9ff077a2d0c5888a7318ae0a141ad83d51362275c32f806912260aac4bc84f904d6171a155c7390e3e1c8416a8145055509ae135804f132a02c447d42d58fc209fc3f141c58a521f52063c0c705aa071418c85f505c10e56073839484df09bc3f843eb8e7209fc38f42e1818e0b540e2831905c20fac07382d5038a1b0a1f5c31905c20e56023871085c30eec58784e908b626fa0e2c0c705c20712086c135027204ec08642e187762c4453684e90eb1071606382d5038a2cdc5a48ad704462b6c5e982e0838b2d241e18811081e149456d8bd315ae1eac3f587e50b4a03044ad81c5166e1ffa0e2c093044607844ee8547132a1b741358659038a25e216ac0c70dce0b52114c22904a2269a16ac0c715d20b541c7c7d5008e0e3a16ac0c705aa0e5429d8ae6872b2d2456b822315b62f4c60a82e18b060f0c2d78485081e011c43e886910ae213406185a5012a0fb443c84b105c10b560638c150e49031e063839505aa031c5a183eb0a53011c3ce43eb83fa0ede039827a85ab031c16a839596861c9216ac0c71686011c1c782d50e5e271216ac38d0a59031e06382d507d61c9216ac0c707d62e1c3cd804716c21e7c46b83b708fa0e544e286ef05aa302a1f5cb1114da0f7c4e283eb0eb111a62a58a610a510b562a584691736104453089b105aa26e232fc7a904fe1e9a063c319170a1b0c32f83bd162229d439487e70e561ce4063871e8cbf039c32f8a770e211b0e18c8b850d862c44142876a8d872e141de8b11050a29d44d880470d851ec6501832713711dae3f989b08eb326fc555845a8e8b04c45fd861188ee1842397c79f08fa1e6a381c85b10be149c43046e98e2e0604393410d938e043448946d788c60084211814b0d9318f4080468587521702257c5db0ba221fa1b8c5d10a4e0dc42a381df095e1a14334874503021dba344c5470cd11a160ef89fb0f7519fe2a381df0cd30ed433445e98bd21dfa332c42315490bf612982fc8a830ed42a044c5898a19920e4c363039110c62f284308a93004436242ed8a920bb2334c5d115290d261bc83488a8317442a0466787f62eca332c14f17b1164e2c98a148cc30c1c5ad465f8e2617e437d44af844a08ac3a2442f859e10ba101c203095d196e5c28738885f0c1c58d43658bae1e8a174c28f060e) (ReplayFast.packedGroup 6 0x25d40f284bd0d7e165c526897685170a8c39e41f582622bdc145893509ae25020f8c9351282250c260829283cb10ac13b801b0022083c31b860f03ca25b4482897312ea101425e828d0812007413b896d023e0a64228832b14c229ca0f2c2a3002207d420281f103ca241a151c4d709962702140c4b900360a2c1408293926a247c4a089431202304436080fe850312e413b801b026210ac149813302ca0a8c490892b124e24b447f8281124a061c22f83fd002609643288a1f0c2a165c020892f0532102423c42a38266004410786370c5e183c327818712da080c202840905190a561e686c10db10a4e098847517c90a364b9897512ee117c2cb847e851704c457b8935123e25040c5cc110c5e193c133818a85032484493892d124623fc00980ff003a194430a8bba83eb00444d6898d12da0ffc0f241f1879a18bc3278405002203fc37882651325079613286f08233059c23a8654821b02e415f8be11066013c2b6822c81bb1a7424d403782e6087200fc355084604fc31e401b806e006c096812f003e03744dc893112f204a44ad8119137e137c1fd81e503e20a6408689b117da10445e7828103ea2512140c135026d07d601589f1010e034209bc3fb0842076435986b50d6218bc080810f800203da086c9790032043c09a810d026e1bc44a289a7038e0b220f8c2e1168226c41508309094e1e0a0f2c9bf07f625e44dc89c70a2a0b8414c8bc30d661ad4320862f01be000c07b41198252256c5cc89b10232271c27582708233133409d810f879a040e3178bcc81bb24c44bc83cb060a11ec094895b01ba271c2768af90656244c14c82b7027201444d883cd050218b41d68b8f0c821a9408c867b08ca0b7a06ec0dd137e0fec0818299056e2f0c02989b0820704ec06e89bf098e0c945a082e31362279c14683cc81bb13f45fc401f825a04bc47d88d9003e037408182c517da10445bc83c105260a4414a89f1142e0fc451786cd0a3e0d02081c9bf11f626e4153873481bb25e449880dd137209c414c8011097213ac4e3812912b604ec5d28187000a2ed206ec979137224c417086d3054613ac4d889c7080a2e9c08f862d000a04a432080df12b5007e47d8979126200441e5801f137e0fec06e829901ee0fec00886350c6e185c34f80411786244c1b889c681bb24c41fd8979065613b44e38b411362298c036cbc300a71ad431783cc803f24c44bc8277136210141e584fd06560a64182801108f62e9c140862d0c6a0eb45c786410c2e1a94020867b12260b7c1b882d1138e037c094895a803700dc00d801f025624c44e283ff079601b44dc8053137e134406e829904e214345d5894503b2040c35a40dd937e26e44e2812312b61184170850d167a2eac06e891280db048c4ad83ff08c201b44df810f05320adc4d882f9079a271c0cac6370d3e008a087c06d137e048c4ad832b09f2271c20d8b3d009a244c0158a25128901b62848bf8803f006c01b806d003d02a6014804d05620af45f4406d879602a44bc89c5024a256c0368299057e0a2c4df891309a601440f8406d824a256c4bc89c506560c941718b3d122601b45ef89bf0a1e191425284ab0c120652036c4b917c213c4092802b138e1e140fa401f938a25e4498801b006e007c03680a9938a26e416c89b11732145c138406d85320ffc46b88db060a0adc15f89b1137e00641e6828109a618cc31b836d171e187c307869f0d461a9c21d843f0d420f7420e841f08fe1a543768627015201b403c401f938a007c4dc80530a2e0b82029cb9900a5007e1e5832b064a27144bc893105c6007c28784a50956043c0f289b10453262c02741e5922626fc4bc8931079a18b4358819583d229544a2401f89722e6427889b1138e0f3422f862d0d3a199461c89448037006c095801e81bb07944a2401f803600dc4bc89c50796007c4df84d3032a26e428b80dd058a16cc1be8a71183506564e289bf12f2134c1148299032a0a2e4e289bf07ea25e4269812512b61184143894506e6271c2878bc3083604ec19486b305c62f52143c135084210ec34f863e845325e44e28229021f2df4195401f92f2271400f89b909b2043c0cac1951225043e4dc812512b609c44dc89790a2605d44a28309026a1cdc255872c81bb1884029c2d91361007e4bc88fb079609dc4d88013003e0a6402989130082184c3208bdf01b9014e1e588fb003e0a6413b89b10026043c4e38053004218e41aa401f803e08a6489832b0972065610b80dd824a256a00fc32b064a043c25c82e3138e117c00f8053928a010e01880dd0985007e1aa86e50cc9006e47d89c5006e24c400883ff003625e460886350c6e185c34f801f053201044898043137e134c5e181d90451010e0088c110c6a185c14c83ff00a626e426c804301da1bc2029c011182218d430b82990082244c31686410796235c46d830504ee26c414083af05ae2e3c351810f138e130435f819512b6037c09d80530d36286a0cac011182218d430b82990082244c31686b106aa2bdc4a2401f91f627144988037003625e4608862f0c9e18dc34f86350c2e0ffc00883cb003e06544df84d3050e298c0208bc303b2244c4e3837312890a1e4e28931182218bc3278131050a0f044bc89c5137e134c46c832b064a143c5bd82ef09560304489820d134e05040c34195806e)))) (q (q (q (ReplayFast.packedGroup 6 0x115c57e8325085210ac01a81b9126a251c59e86d711d106262ee84ae830b0d2c144417b8496314a088c35906b610cc5a5406d86fe0f041a34035838617040dc887102d6170a016c02d006a000400d850f05460444092806c82832d0c588804e80db01b45a180ef0a960e342ba81b1175101b602483ef02f60334404402d806a000400d82a3005a144c088806d1666152c1d08853026f0134027838d045901b622c82c107ae03ba016cbe1057e00b4013804f168602240364119907a209c2e8883a82230e742d581b5157501fe2db886e806b00d4000807f003501be19c859700dd03760d885aa80ff0a8c03f80dc81df1e8c3cd85cf0f4101fe03f82a3081a06c40d785ab150203bc55b81f9022228dc22c8b1110690446289811106420ef457e868501a1044661e8bae81df0a8c39e85ab0a26099c077882a80ff0a8c06e827b00fd040e320864280ff049403f82a3104e144c13b80ef06d620aa077c0ef150a20a2077c5cf104a0c7c1908b2b1042207c330882280ff0a8c13288eb132624dc36b894a80871e043bf85cf0ef500d6000801b05460374151807f081a0494215866f008606c42d580ef09862f940be8103022210ac2b980348223094c0ff8b43021f1cfc2e885dd1071040e3998ab7048207e422b8baf0642114a077c42b0392072c0f782ae8087049415180ef00860382077c26504f61cca070c9071322085c4a540cd89f604ec09c8910815325544dd8217121901b61928c450605008e01580a8803f05945f340018002006c00f88e900da25bc4b98921004625c45cc82d912d9008e4b98975097a0ffc20d82d912da033435a83f7004625dc14c86f8819b25cc4ba84bd07fe18bc3578c1d051a00541a2891680db006c00f800111d225cc4ba84bd08be24840368905019a143c4b880e1005624d40a98ac9026e0b8c14c832681c30ffc5d881e512da0a640ca83cc819b09dc0f3896d087a24d2036c01f000223a4013897312ea24841ff8bb112da0f3431b869f00da07c414c82bf004625c2036c001003e01b4474400180360a8c000807e819704fc5dc400180360a8c00f81310002270449688f907fe032c48880e10a1e26f4077894303d2108431d862f019903be0158bb1135e0f3431b862f0d3e193c0778133028226940f28299087610fc20c855f0222071c4c940ef94a626940b2880881c309dc0f389af12860f3409e81028197006c00f800111f204c4469892d054603844a180cb03e20a6415f82b7137a26bc02981d88197007c000806d11f1000600d82a3003e000449588e508be032c47f80dd028a079c15f891f15920b8c1928b43009d032e000892b08be007c472889100360a8c09880cb01c2247c211813f023205ac49280ef0db1032e00f800100da2392000c01b0546007c098800101960376287873c819b0f3406680dd056e0a145c2832a81bb242457a893a819b239c47a8ba311c5032e13b80cb019a0374487843d1359037609f842304ee03741e68af51211033649d8901079a0514317864f0311032e13b81e711e2238c1e681450c5e193c36c818511de09940b28be711d5000600d82a3003e04c40c5800111ee03340658941027e04640b589a30db219443268a0b0c121a745dc8a4f021d0466013899b00ce0bc4006809f035a09041de88488197009c09881670082079c03389bb05e20fec0d683bd019e0cac48e8299056e00545e180cb041d033600f88f700db009c5f0850e8003006c098801f03160a8c22f811901c201b4099816b037e09f40fa842301ba307400086c880db04c4151818b01c20ffc06683bd019e0cac14c828b050224fc03681f4851709dc15f891511ce083c211813f01b9033609882a30316038406681f5050304fc40441f59276239c15b898b1639033622f818b079a18b434e8a3b11ce266c06280cd0e8907c601381e58ce2012a070c167008200c403382f1035a0e6c23a80e10b8106b6062874501a20834038418b96c6221a08cc01b0546007c098850f04ee04640c581ad026605ac0dfc1bf084603741e68c1d1342000436c8a131771037622f80dd0c5906fe49d82951271062e13b845f019e24540c5820e835b09dc0d688f113360afc0138b1d01022c9a0d6c45f079a062e316869d1476239c15f8b3c8233046428740fd854e0fec2a480cb178501060b38440803f006c00f8041124225cc4ba89710e160ffc35f8c110b2e18dc4bb869f00460a6415286f912d903be06e864c8083006c00f850f0515007e00d801f00820084077896f124225cc0088c110c6a185c16c896d0da60a6401f40ef80420a8c05789c1136e24b40088c110c6a185c16c803f135e0a6436940af86aa04fc0774041803e04c4057892112e624d4008896f182218d430b82d912da1b4c14c811900822412057c01b0546007c03fc5130e79007e00d81e5003e25d42118973097a117c13b892107fe004407e813100fe083c35f884f12ca18b43198597037a06fc2ae83e30c3e25dc4b18519035a082c48b81a1015e01e60358078803f079413b801f00350626133818880ff09dc00f892112e625d4008820f07fe12f422f86330c6e194c35f861f0c1e14642ca828d081215bc2a281b3066e01fc48b401f8316135c00f818b938224ac1aa80111462083a00fc18b125a117c00f41e58502006c0fa81f1003610ac145892112e6) (ReplayFast.packedGroup 6 0x1ef200dc1470325005e52c80c08003005c09580730002005c0c9801b000204240278017028f05740ac8b00809f013c039c073002d050640385d3101904e6138873a823f047c2ec85cd0f3d047e3bc879c821f1d3c2ec874a809f000400b804f032501fe49e8953029626da027c04f0002005c1958329052201fc0f44109951228e203fc4b516022ccc0af8230809f006c000804f151206e403f89b5099e26ca03fc4d509b626ea027c01702460424544807f02c2013c2268b4e80ff000400d810f00fe11342238568821f043c4db84bd1369043e26484d513810426000801b021e2a2408484b5140626d408f89b28213000400d801713b6042403f410f8002006c00b86d308b204240b184b5140624a449e89b512a626a44858019123504260998b3316020e940af82ff140624f44db89b512a6242c25e842308c6181c52241019602010a06ec03100cd0006544800080fb16ac1ce8ac280df07f45d740018002006c0c8806d8e761d042eb8732806b01b401a8943028e2562036c951134a052c49c4061892a314c2e3835b0211013e021801a806b05440a68932805b0c0c55f83248003005c00083bb17f900060168017006a006c00083bd14ea25cc0278971099e0654098892112e6013c4b889fd12ee133c1de88b300de27d40368935026601840b782990cce2412037c973077a22cc25a867d02821be4064858f12da0eac17780dc809f10940278177096a0ef40db896f079e0e0c501404f881a0762016c0171646000400b802d0a2e0c7c190803512e2006c25488b312e60ef40368621170a25b40278977036225942af873e80db04c40a080c90a060e42027c5590b2e21ec0274061826625cc1fa8131124205a40b78b85050a24d4482896d0842009400c8aaf0201013e2ac859710ed00b6000802d002f01bc4ce804f003600d45448017027225ca00bc06f0036000401a8061009e152c4b98425081a115400b8389069615e42d9853112da12b419480dc809f006c000803500de01b42a584a3094225c4030897303922a340c289770aee15d44b68597071a013c47481af054a139448b406d806a0004037801b00c2113c0c2896d00da1ce42508449084a2a344bb833d035225a2030c10f026201840b4893502de2414012816d026625cc49083ff08e6155425984b5043a0ca44b784d5140601f42268970821f12a4030c921026225cc0a08875021e29a452c8061027325c408fc4cf037101862128a4b126a06e426a896f0656018413b8299057e24144b688e9004a047a087c14114d20504586826a80df00d400d8001027201bc0e5818900de072c4b981e5021e25c2037c1cb026201bc0df81ca82730004254801b000200d40f481bf12e607bc4b88a89027225dc2ac818a8273105409c41ef806a000400d81e9037e25cc13d8017881a005a0f4c01b03972a240214141826211cc5fd4035951200d201cc77f0b9a1e0201ac03914ee006c01a8039133a04d639d81b90bbe1cca08cc953026a24f201cc0350002006c0f481e5039603bc1de8119162229cc0a08279146a0d5c1ac835d0b7a08f4428832705ea0bbc1d5803913e104660f281cb023107a6098847303d207bc08c813108e607bc26b81cb084a05dc363816d0772270c4d1825917d507be1de827908d608fc5fd41e9826211cc51c80ef09ae13844da8329096a2fec11d823682ef0ef40988473084a16445fd80c902ee16fc51a83d306ae1af20bbc58f02ee2cb455041bf826211cc0df41e5881a28820eccb1108a1072e26b84dd1375061620b81848393152c19681b114fd00d601a899d0036099c39940a9953e27da01ac035000202a407d8139827209ea054c01b000200d402183bd1612072428b83bd1612072425c801b024a072c05481b1034603ec19e41cb877a12a456880c501a206a407d81b5067904e60d181b1067903860708903026a2402070c139087102a607080a904ca157c41441c9884a103422b40358002006c0988473006a12a40dfcab317f506b60fb8bae80df05b413c403580860ef409884730952129c5fd84710b1e032456783d2805b13c451a400180360004016803500de2a9c4b98c09035a07e413d81ad92ea12f459981bf035a06c42a589770aea165c1c6887f0f9203b443941ad96660e942a58b5d0afa06b41ac8b9e837f0e94206885315361884214896d173e0c8c06e41b9904e0d9441a41ad96ba1884191896d01bb0b644b7406f806a00b44b9801b12ea12f4000806f12e2065406e89650abe20ea0cac9fd12ee2f7408c418981ba09ea087c9fd17ba25da03fca8900fe062443e85d7110101be01680350002103400d897300de005e0d7801703622a044b6406f92e625d425e827b1512046201ac035150a143a00bc1af002e245a01ac0010a1e144c0168973003600d420681af021e06bc48b801b056a25b400bc3fd002e06c40d1897700de258a087cb05172500d6287840d0a2625cc01a83211686115c027842b11d225d449a84bd024a1b5c4a3403592ca143c206851312e625d422f84bd006a16541e185af04ee16142c3812512da112c192894707fa115c17189e9083210ac35d89350d3a052c24e40358a1e144c4b98975097a065401a4043821e010a0cac40d088a0ad454d85c10a9e06544bb81b514b615120cac55b0317165c41f40358a1e10340e1851312ea)) (q (ReplayFast.packedGroup 6 0x2e00585f3008901f603782728017002c2f6804580de0eda005c06f00160904139400b975e01bc05f806f01122adc618800b04f6172c54e80450389002e037800a808b01bc0668a9d18622aa41298c0704f6088c2e585f10b7601143b087710f4a01fc39c87a10e520cbc1b68b7f0186025435182cd00f901163a087310e7230bc38a837516fe011435240d78c220482066c06f047e2d3203ec7a10c0a1d3a037c06f15be01f2056c3af01ad01fe1d6873880fb01bc1e1807f0bf6122c03e407f80de2cdc03783c3102212345a485e70a6a02b40378adb01d21d74074806f169203341e185e717a614d44088ad7044601fa074c06f15b607dc62181f700de2d242a1852503b61ce40a687151572151c1d687d901d2305a066c06f169214d41e18811091a179c0fb8151170e02b62828b11086212b4193407f891a1e6c392874b018602540a583ed095a1e3a023c0470e4901be03f819116ee01bc3a0807f02a206b41e583bd06a20d3c62b87150e621cfc39b873502121ce203fc1f900fd01be536806e80ff30f40f5807f18ae02b40fb8b60815b01fc62b80ad0e3207dc0a380ad80fe315c0568725015a1e7c088879a815b02b403f80e903b61c9c04683790bb203343538b7e819b17641e086a1062e27741f387d0815b01fc0fb808d03b602b43e387c30b9a0562056cc170a8e1c4c1d885cf048a28a429287b7141e1ed203fc73f0e8201fc2e6873c80ff02b43e6807f008d02b603f81f702c2011c0b48547019a20043fe8803015a2b1c3fd40cd8fae033439c85810a8e076c29386270dbe29bc23e859e82d3011c2a381db0f561ebc3d486750be62c4432f416182a2011c38d407f83ee01fc0a6c3cb16c101fe0fb81db079601fc6218161029a1c4a0b0c1610e4e1c8c2a385271721058607487390762151c1e58527182e035a0a8cc0302a105663e280470f55054611c81ac829b03a439541498192163c5ed414798821d720a0c0470e3104d64be87ce81bb059c06e411f82b60372000c5cb000104662e880468213042402341118b9a011a087cb3b0ead042e167828f060e1a5433c82da82130b3c18382e6820300dc2e8802c81c3149c1da862703a62db206dc5cd10b903361da873880db0f1c14e406380c601843d6406381ce1c3a030c0e70e4d010e073872a806f1cac0738712806b0ed42d1402d8e22039c394401b8bf21c82000c149006a0004018801b005a287452383e5006e04d41098062806f00d4000802d02ea0422016c035000205d40bd8035000205c434083e50405006e01a800104f603e413c40018292006c016800102520334396401b806e03040168035085a292c000806109de0bec021801a80c300d40168a4b000201842758aef021e27bc18c4061805a00d42168a4b0002119c01b84b7026a010e08c8214806f00042458001025a00b401b80350086292c56d804e808700b40008129006e033403640378002122c016803500022b84084810b0b06119c21684b70bd6073429e82ed043d00b60a48001005a0aac021804f095205a2016c035006e00b4030802b092a05ec2a5804901c22ea2030c02b17c62bbc024402d806e00d4000811100c2145408f80db020229ac3cb857f074a08c4016832517da14fc19640db8222036c030411f8f320182088c4a900c3044451f4037800200dc2758061023e00dc00084eb15090186000803709d613fc2038035028e08fc030413798361e6a01bc001006a10ac5288407006e15a208fc169008500de2038467006d04660f9853c82232f4c0a68bd3006a05cc570804e821304dc36540e180560e345c040db82d2000201bc42d096a00da01ac00101b6122401a80db094e12a40708ad5000213b4275806700662de4162848b00d213bc09484a308ce2a6c560862317ee042408840e1806a000406d84ef095204a4070872c821f07cc13a40db821e04d4087804f0002043c01a812d01b6047c08c8af90281036e0008035084a101c23380da823f00042c1803508ce12cc13641198252038440488070bbe2012088c11912dd043e0a48111021e00d40008b89023e08dc120827b03ee2e32088c10f006a00040888141823e1cf2088c54b08ce210451383890bed043e000803516aa043c57c811100d9043e0a08001006a119c25f810f091d05062a58001006a119c203842509260aec2fb848e823f047c27084db12e1047e4b784dd1365044609480e0806b00d4000410f83f214f2077c3c317e9036e29b81fa806b04a401a407f823e03ba036c10f0e9900d60a4806d000201fc0b0814101c200d406d8b35166609041d2806908d2273206dc14b018101fe0a4806d000205840b68489092a2c040a8854b04821cb4070807f02b201a417980db02220da20b6c001091603020b4c4810d950586036814902f209040d6827a8283201c40481410bb22cd4405406d80da04d40a6cb35009d01b60a6806c82b312e427e844f136e24f44a98b3d0dae23ca0a8cba10b160c142218514829b122c000414b891a1692027c04f0296176c2ef8836829720d42ee883a829304b4000406182fa018200bc169002d03360668598828f10ac54d81c313aa05945f241378aa6042a014c0b90052109a070c0e10291042639d8735061a129c39b40c18e761cfc2e7874080e715b42b9802915f604da027c827104a17644144017802e) (ReplayFast.packedGroup 6 0x23dc00c892b123a0054319861f18ba18a403c891c801b24ac00e891d002a006400888f7004e26d424889bb13b60fec20d86c50c6618dc0dd861f0d3e10ec14c82a1135a104c144804b001a0cdc053806b00f5007600c801111ee02241f74011925600444da84911376276c1fd897e802300744b980191256290c4a080110246255a008c011020618b4079403b8a221cf200ec17f026224ac4da84cd003203f44dd80af02ce1cb40a189a302ce01041268654803324ac487803b12e6051400c88f7003a26d417284cd01fe19443268a0b0d3a0f645d3401f8c5e00aa00ec90f0076006447b892b026225cc00e8145092200ac316862f0d62193c06580ff030625040b9897300fe095c00f89a2805715241e689bb04ee26b200cc03b12e6243c02d84b90056006401d897312562f844dd80530092012a029c3fb05320adc5e1805313590126495800d00d6029c040891d002a1b1400a89d10c65006602d803b12e6243c49584910a2212e45cc8019005700ac5048940803326b42028019001a01ac02480a701021b3c48e405b807625cc487849100b626d417284cd0f2227ac1808045052e1bcc025405b807625cc487892b00b6250401280cb0c7618bc1e689ad056e08a202dc03b0922079c0b9873c8077243c495803b11ee048c4ab8a450c8a282c304805b136a2efc4a081e7187226ec15b83fb14ba26b202dc03b11ee048c4ab890f148a192c33184c5137619143048a0b1256016c61c82b9079a26b202dc90f177e250201dc03b001623dc495890f003a04240a7812312ae016c17182e5136a142c194414f8b9600741e5809b0dfa048c4ab8051029e2914322864914161874058854900b226444dd80d301ce15c405e4109921e04240c780e9003a048c4ab805b05c60b940db89b48213048c084895682db0ae45ce816d02f506262e583d7000106162dd89a2807b16ec4e24021804204fc01e417d835e24720bdc46f01d105de12b89a2815f02bc4a04159877604a40b2405782b2174402b4175831e14aa072c0c5181e03920b9c9731376131c4e0416f886e0ddc154416d8a0e15c422c416982d605bc297402f848e277c0178b7482cb17945fe40e181da1e1a00dc01b0612071200dc79500361e4a06dc5d101b5023620086fd02ca039c0ee8071044a1cac394821b0ba2151c07087391656023448c80ab140e169c15b88ee82cb1bf40b280e700e21c620b2c24902a3044c38a41278a4e0542089c0e70df903ee1238b70812319fc39c406f80161c141b5870f01220c6402e83c901f60dac3878583078616bc0378485091a2b0207dc0910e1a1784388837500161c142ef858307862dfc35386a101f616c429287bb0e02041e566831881f7024438685e10e220dd400587050bbe2dfc35486d109722e0c1e486ff08f6139c24b870900160c6c18c406f80161c14048870d0bbe160c1e184b90b5e1b2c23d8b830922139c36a86ab16fe2e3c1ba873900de1c42048c00b0e0a0f2c30186fb172e17d43884017811a02fa004c017001101962b08780802f0cc42d9400987460e8404881b5035204ac00b800901f622cc45788b9024a019400340fb820e005c004800b012206a40da81af07460e84198836101f611f44138125160e001c10c8beb1032235410388c281f702440d781b50352005c004826301f5041e04881af036a06a400b800901f6002c131882a81f7231446688bb0b3a03ec092800681f70e8c1d0811300cb081c10c881c802f02440da83a1072e04bc2d84009825600240038127116a02440d788c911a2096c0da88e106c20d8c0d4806503ae07540058331002e237c5f5812b0012001c09388b5012206bc46488d104b606a403281d506c20d8c0eb8165001606d41ab857b15ee222c0a28804801302440d781a900ca06f4095800b036a0e8c1d08113043203ec00488c5119a232445d851b040e05b40cc83f30c16232c3238b8a81f704bc45a4009812206a40328009025e2342004c1bd001204bc45f400984b6081c004865c80cb04ac0058091035206bc1d183a100ca001c10c812f11a222d446488bf040e05a2032c12b01f6002c04881a9035e049c46888b5119222fc12d810700ca2252083c333066a0d7c1ab810717ca2f5c163416d919a0cc41b083570af6097c381416984b620620acc2210e5501c603880be821719cc2ab810a80df0efc037410f8a420fc2085c3c70215028e13f86790d1629941b740578f261ca402b874e80ab17bc5c2873902d20ef405f8ae50016056403b8b0b00aa1c1c0f186030f1a174414d810e80ab0ef41e9835d13ee015405f8b5900ee028c3458683085e1cda0b4cb0b077a17fc5ac8b85077a0f4c1ae89f700aa1ce405f80770f160ba43c9415982b2180c3c04159877a17fc3bf8b0b0eea03140ac816193a61ce20acc66113fe1dda0a8ca970e71046e40d88310436207a004c6410c1a065c0cc800907c2046a018c0310019053639c827f0ee9021e076870680670cc404380a900662e520a3cc2b0e71005e2dd8016826f06bc0d186ea822301c45b34109829e1cb2081c6b1020503a600089c4805f00bc00640cd8ac604da05fc3bd164d02561dd867c80ff01fc12f8263132101fe4b9825d12cd01f6130800080df160c2f08538808b0b843c383130f35002e005806f0bce09ec1e1812d1021002e005823d00f9))) (q (q (ReplayFast.packedGroup 6 0x29dc04d8030804f009c016403d805a06043a440298f1a00a457f871f007700640164029959a00a4016403180621efa01bc71f0063039c016c00b0ee900ae07d80298e3e009e0758786804b07743df402381da1e9a010c75701221d9a00fc00b03fd007608782ca8023002c0278b37147d00361618690800b002c2f780050022026c0068b8514ee00742c7884b090612240cf8ac10a8a0d3200eca77077a19b402a802d0e7200dc29385d105060f2c00e8c490a3e14741de8500803b27244e7821b003a09ba006ca7713fe001423d83bd0cda026c37e805507961dfc3bb871d017a1dd41bc808f0019001600883bd0cda026c37e8055079627fc53b8005003e1e043bf87770e3a02f43ba8379011e166c006c00d0cb5007e5c28739065e001453b89ff00220ef4336809b0dfa01541e583b300321ca4390871f0e5617441e382cf051e0c1c051821b06921c6c55a8140803b04640164011877a122c0b2400d860e0b3c147832f076609fc085400580aa026c008800d002217bc00288db11ae0ef4584809b00aa27fc00586fd03c6265400c87210e3e0c1c14789b9003a007c0ba8a6b086a18c438c401f8e3601a438b8913044e269c12881c7128a04f40a9897909f2271a00ec09b14ee002c55a81fe8033026c0894011800a015453b800f80160f2c05e400580160014399400d94ee00b2002c5ef1512026c02a8a770201000600089c1001a00141de8055002217bc53b89ff095205944e28069001d0046006800500aa00044e0800b13fe12a40084013877a0592002c00d077a004c0b28005002b002c3c04005800a005400089c10b762714005877d0b9a1dfa009c0050002270400980190ba200f200cc013000a005400089c10f42175401e4013801a00541de801302ca1e92009c005001a0ef400089c102ca16ec3d185db1389001600683bd134605940028019003a004c3a88227045e08ac3b9872b04861d8a00ec019000a268c00a87a10b920d9c0a489728027006400589a30ba2004a00cc005001a026c37e83bd02ca002c4d180150efa1dfc3a387810b9a006429285a10dea1a844ee8755162e1c7411a819b0ec9001600580050e650066006812713850016006809b077a059400589a3002a00044e0808d000a271412c897302ae218c3b880db0ee5001600580051345005653b800c802700144e2401180d20274487400f80ae243a006c00b000227040748733030a001600089c104ae25cc27b819304ae25cc00089c10266058c0ae8157121e25044ab80d5004a014402c861b0c32182432b8a3d022a0f741128104800713d457c4001800226d4006812b024a25cc4ab84cd00062edc4874003801a04ac0928001136a124400188f7000a14441f786f302710016006862907de2cf400880830582266c09b8a66800700340958973024a255c09d8463000226d4266872d174a061c00180050ca2193430a8641020600fc08b8941054e05c401889bb0412067426140018016006447b801512e60c1400e8001003e1ccc39d825701d603b44d187150dfa2cc404580f90e7225041b683ad171e0084352800f00261b8200fc07f0e65007600c88f7003a2644058809b0df9007600c88f7001a026c37e80ab02f90066005801f12820074013801512e600644ab846309222cf45f08299056e26ec0b989ad07f20a1a00fc01500320074314802712e623445a88c3900460e2c04b82b1132201d40c6836902e2073c4d182110412095440c401d802a00644ab8973121e014400e89411872079c14c82b7137626b41fc8bc30d66190406f401d921e255c231842314490066092800c802b04ac0064011801a04ac1f78629012e009c026838b11a20acc1b484910136028407484c30b7205e2006c0110262003400c88d1003e00544a0803101ba0bc4220809f102e007406786ea802b007c00c801511ee00a44cd4015802225cc006892b002a0d52014c011003e00644b98029134604fc2118131001a24ac46880270c522b5417182f1003a2ec406789ad0dd60f34105862d02421a7422e849e8053088c12b80b711ee18a404f899a803f00440988973003204cc0b3816b023a25044d18257016e23dc314809f12e6095c00581830e3a1d9432882330c1203c200ec0d9041a035a008c01d002223dc00680191256002c01581230c5a255c0818941023e064c4fc8028803b24ac00888f7001a0064099815b12822f4400ac01f0c75004600c80111322007400a818f02b6057c4a089a303821d7c0e8819d0c51005600c8027001a0054033850b00530c7c0744015801a002c0148015137500a62848192803b0064013800d003a2f844dd401d8972005649583fb0032002c07a862d0326056c0aa89410206255a008c00b001a006449588d116ca247400a80110972064c0ad81551282255c081810d0c5a1b144dd4011925600645b2891d002a003459e8299057e26ec1fd841b16d1003600c892b0922004447b8027001a00a45b2801d123a26ec4ed801507f6106c36286370d3e10ec14c804c8053124400c89b512e604c4266803b15ee250409f872d001605ac0bb8732803b24ac5b2891d002a234405c816d135a101459e802900e60a640c489c50a0e1b1c4e18b450169003600c801111ee2644013892b003a247400a800d0082100c07b89c3080a26b415c8b9d00960d0c61b40418022) (ReplayFast.packedGroup 6 0x8144674015802603140008011001e178c005858307860054071824f05ba03941d5836100a100560008583002603141e184770756002c39f8011001e178c01881e302521894068831b0366033419488c68027029c5d7801180160034000400f814e2ebc00083c30b0616b429a8bfd081e008c00083c3018a003c2c18a5706d600445fe8485000a03341948341034211b44b0400f8b06093c61183d10dc5001601d800f0dfa004c39f8a770009004e00786fd007600042aa8005001b003401c400f8076026c3b6800101d62b4c38d400b966e0002002c0ed0ed90006018800501ce000400a8005014e2ebc53b803100261cfa000c00500620054076872514ee0002002c6fd001e002c01880150e8217e400280130e350016002801500621d042fc87190a8e077c2c0821b0cd2051c356400b8016003e53e873e8017005404d8725006217e43a04005800a00546028baf14ee001601880150e821cfc2e8800f0796004c0268ad90e72009c293833b0041000600280310e82005403080190002002a00ac0310e82005453b8016802b1cec02a80150e82297c045873901122c9c1cc80990e7e077c2a385270122091418883150176008418e876e802f031406989d300150056566803d002a1bf4076875d14ee005a00ac03d002a1d4c062809b00fa026c3ae8a790e720db401e8741043616040d2875f0d721cfc01a85270dee0cec53d86ab00420e64625831d10250056121803d002a03b452f86fc802b090c02c875c801f003c3cf85f9159a1c92009c0150dfa03b4007879f0bf203ec392400f8aaa003c00b80130bf2002a00ac0c90aaa026c52f8a7901821ce453d819b0732011c1c3854703be03ac34b86750a4e09fc5c880ad0036008418e8726802700140098727006e307c000401390da2e12005c01701361bf439f803703c6001439385cd0e72002c00a819b0025005637e803703c6001439385cd0e36015c38b82270049000600c801508fa000200bc00b00e1005610d80170e3500061bd83310b2a0ef400280010cee005438d80c51431005639f85d101361bf40f18005001601c402b87170dd2089c60c8984801f002c01c807101361bf402180148017002c007801c804b1c6c374821b0616150200ec09b02a1004e38c829f0535003e04d86fd0e7e002c0f1800d000a0934123801d0e72003c3af876f0d121e8a007c01d0e7202fc03b809b0dfa1cfc00581e3077a176c0078b0f06a60082007c0bf0e7e088c005809b0dfa078c1268247049e01dc00e8739001e00342ed87730ea21d8c04280930a8e001402785bb0b6a16e400983630eb627dc02f8795092e22dc46988c10246081c0034013817e021406283bd01522a7c02f82f70f2a0da400983830041007605f837b170a16e4019400f8bb60ab414d86930a9a1d4c335821b04d1002e006809b0dfa001439f802d0016005400780bf018a093403b803d03c20a6c0b0400f800a00b4006800b001d004e036830f051e1ce4575816e801b007404d86fd0c06014c01b808f000a00b400688fd0026103c2f2822307961cfc02080290092137402e803b00b600ac04a84ad004a14cc290846d11da012c4d5895f040e262202ec005005a23f4009840f0a4a1b6c01e85670bfa1b74256868305d600aa029c00d0c06179400988fd000a0064393818102961a1c38b400d801a007647e86870861003647e8013081e11ec29286030bca088c04d86fd000a1cfc020849100a600b401b8029011e007401d805b0056025425680210a6610dc39c8313001a0dba02dc0c3000a0fb4016401d8e7e026c37e80050db600f40f0801c8083160c2e084950082164c56040538136180c002806301361bf439f81e3002611ec47e85250c0617941de80050bb6039c2188b0f146a116c24883050165007600985e50296121424688fd01920ef40ac812d16be00740d384b11162014a02cc24700e1015e01c808c80ab03b437e4053891e0b4c0774039802623f420785e512ba2bb4371400b801600e2028c00b02d1013e0058064809b002c083404b80160532024c00b01790106005897a807f002c0c9403d80161d5201dc00b0ec900de005871c8063002c399402d80161df2015c00b0eed00a60058746804f002c044838b01d6138c09a856b0e721c64344871a804b160c1c04023895a052a010c0210e0e00b4011803100aa0382010c0270e3e008c35c8025005a022c0f68ad30052219c01088648053008c569878d03da022c35c802d0f1602443ab402380461e22012c029006e00a4011802d004a0f2c04d870f14ee0dac3df87c10ba2031a014c24700e20096015802c804700b401280e1004a008c0148247006d00a60128071006d00960188023048e2c4c38340238ece00a401d8787013629dc01280310c0600b4011821b0f19009601681df0049008e0058023006200ec3c380bf00ba00f41de80c5040212e40c988b312ca035c0d781308047002c018803b0f0e180c04d8a770402008c016812d00ba00f40ff82fd0236259201dc031005a00ec01e87db010d00ee01d802d0052089401f878d0f16077c2a383c4807f00c4569802d01da01ba01dc02d006203b459087068063009c38f402980461d5a013c02d01d600ec3c34023805a00a401185f9159a1f42011c02700622b343fc802d0f0e3014011403194ee2b343fc4027804e)) (q (ReplayFast.packedGroup 3 0x5454f80030022000400785e30271000e0008583002603141e180050022003c2f180190006001c1d58009167e0ca2004c00300161cfc053803103c6002400f898e8013000c00c800b0e7e029c000803103c600142c18009003e260409781ab0c490026103801f1299001e00480070eb6011419588bd040e233a001c019002603140008011001e178c0028583078609340528b25163e0e7c5ff80030012011400b40198026006418d80008033005400980c50002004400785e3000a160c1e180cd065200640988485067e001c4678017040e09343ad88bc80330004008800f0bc600fc0008013049e044200bc00711ba) (q (ReplayFast.packedGroup 1 0xc37e808900020f0c1d3800106d6002c39f8459000a261c39e40058022000400186fd06d60cac022802107862a4c2c185a90e7209fc4e540038026) (ReplayFast.packedGroup 0 0x80030bea0032001c001000603241e180d1157a02140178bae8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17838 : (runProg 6 (evenMask 217) (s17838,get4 s17838 0) p17838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u86 := (R (R (R (R (R Z4784 u8 8) u20 20) u22 22) u72 72) u84 84)
  have u69 := (R u86 (R u78 (R u70 Z281 70) 78) 86)
  have u66 := (R u86 (R u78 (R u70 Z290 70) 78) 86)
  have u102 := (R u86 (R u78 (R u70 Z293 70) 78) 86)
  have u38 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u102 102)
  have good : Claims4 f s17838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5305,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1466,(R u49 Z2530 49),Z3309⟩,⟨⟨(R u78 Z486 78),Z5869,(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1755 u33 33),Z2762,Z3677⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z7086 u94 94),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z2047 u111 111),Z2880,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z1210,Z7691,Z1210,Z1210⟩,(R u107 Z2272 107),(R u45 Z3115 45),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5375 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1545 u14 14) u22 22) u26 26),(R u49 Z2579 49),Z3418⟩,⟨⟨(R u107 Z554 107),Z6422,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1849,(R u127 Z2815 127),Z3756⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z7425 u94 94),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z2092,(R u113 Z2928 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z1306 u81 81),(R Z7769 u94 94),(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u109 Z2323 109),Z3180,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5521,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u127 Z1608 127),(R Z2654 u20 20),Z3517⟩,⟨⟨(R Z617 u80 80),Z6522,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1883,Z2844,Z3817⟩,⟨⟨Z1156,(R Z7535 u94 94),Z1156,Z1156⟩,Z2179,(R u90 Z2990 90),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1365,(R Z7791 u94 94),Z1365,Z1365⟩,(R u109 (R u78 Z2362 78) 109),(R u127 (R Z3258 u111 111) 127),Z5027⟩⟩,⟨⟨⟨Z346,Z5715,Z346,Z346⟩,(R u16 Z1641 16),(R u49 Z2688 49),Z3602⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6694,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u38 (R Z1969 u6 6) 38),Z2860,Z3860⟩,⟨⟨Z1183,Z7622,Z1183,Z1183⟩,(R u107 Z2233 107),Z3073,(R (R Z4846 u8 8) u72 72)⟩,⟨Z1423,(R u49 Z2499 49),(R u127 Z3291 127),Z5226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5336 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1477,(R u113 Z2550 113),Z3322⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z6118,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R (R Z1781 u66 66) u97 97),(R u86 Z2773 86),Z3694⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z7138 u94 94),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u38 Z2051 38),Z2885,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z7713,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u107 Z2276 107),(R u109 Z3141 109),(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5379 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1575,(R u113 Z2604 113),Z3464⟩,⟨⟨Z568,Z6438,Z568,Z568⟩,Z1858,(R u127 Z2822 127),Z3761⟩,⟨⟨(R u86 (R u70 Z1131 70) 86),(R Z7455 u94 94),(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,(R (R Z2099 u72 72) u102 102),(R Z2968 u26 26),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u90 Z1341 90),(R Z7776 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u109 Z2327 109),Z3205,Z4931⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z5547,(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,Z1615,Z2665,Z3524⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6554,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1888,Z2848,Z3823⟩,⟨⟨Z1160,Z7584,Z1160,Z1160⟩,Z2203,(R u107 Z3028 107),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1394,(R Z7796 u94 94),Z1394,Z1394⟩,(R u45 (R u43 Z2395 43) 45),(R u127 (R Z3263 u111 111) 127),Z5052⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z5744,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1647,(R u113 Z2712 113),Z3618⟩,⟨⟨(R u16 Z784 16),(R Z6820 u94 94),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2018,Z2865,Z3864⟩,⟨⟨Z1187,Z7651,Z1187,Z1187⟩,(R (R u107 Z2241 107) u111 111),Z3077,(R (R Z4852 u8 8) u72 72)⟩,⟨(R (R Z1439 u20 20) u26 26),(R u113 Z2508 113),(R u127 Z3295 127),Z5248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5354 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1513 u94 94),(R u113 Z2554 113),Z3339⟩,⟨⟨(R u43 Z521 43),(R Z6314 u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u107 Z1815 107),Z2787,Z3712⟩,⟨⟨(R Z988 u81 81),(R Z7142 u94 94),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u38 Z2060 38),Z2889,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u86 Z1242 86),(R Z7737 u94 94),(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u45 Z2300 45),(R u109 Z3150 109),(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5388 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1583,(R u113 Z2617 113),Z3491⟩,⟨⟨(R u16 Z582 16),Z6454,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1870,(R u127 Z2830 127),Z3774⟩,⟨⟨(R (R u86 Z1143 86) u94 94),(R Z7460 u94 94),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,(R u109 (R u107 Z2129 107) 109),(R u90 Z2976 90),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u90 Z1348 90),(R Z7781 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u45 Z2332 45),(R Z3209 u94 94),(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5582,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1619,Z2675,Z3547⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z6586 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,(R u45 (R u38 Z1899 38) 45),Z2852,Z3829⟩,⟨⟨Z1166,(R Z7597 u94 94),Z1166,Z1166⟩,(R u43 Z2213 43),(R u127 (R u107 Z3042 107) 127),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1407,Z7833,Z1407,Z1407⟩,(R (R Z2483 u80 80) u111 111),Z3277,(R (R Z5199 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5783,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1669,(R u113 Z2719 113),Z3641⟩,⟨⟨Z883,(R Z6849 u94 94),Z883,Z883⟩,Z2026,Z2872,Z3874⟩,⟨⟨Z1191,(R Z7655 u94 94),Z1191,Z1191⟩,(R u43 Z2245 43),Z3096,(R (R Z4856 u8 8) u72 72)⟩,⟨Z1445,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u127 Z3299 127),Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5363 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1517 u94 94),Z2575,Z3384⟩,⟨⟨(R u107 Z545 107),Z6406,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1837,(R Z2808 u63 63),Z3722⟩,⟨⟨(R (R Z1065 u17 17) u22 22),(R Z7257 u94 94),(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,(R Z2074 u8 8),Z2893,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R (R Z1276 u17 17) u26 26),Z7753,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,(R u109 Z2315 109),Z3171,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5410 u20 20) u84 84),Z139,Z139⟩,Z1601,(R Z2650 u20 20),Z3498⟩,⟨⟨Z611,Z6486,Z611,Z611⟩,Z1879,Z2840,Z3800⟩,⟨⟨Z1151,(R Z7531 u94 94),Z1151,Z1151⟩,Z2175,Z2984,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),(R Z7786 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u109 Z2356 109),(R u127 Z3244 127),(R (R Z4949 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5710,(R Z321 u8 8),(R Z321 u8 8)⟩,Z1634,(R Z2679 u84 84),Z3572⟩,⟨⟨Z764,(R Z6598 u94 94),Z764,Z764⟩,(R u38 Z1955 38),Z2856,Z3848⟩,⟨⟨Z1179,(R Z7602 u94 94),Z1179,Z1179⟩,(R u107 Z2228 107),Z3063,(R (R Z4842 u8 8) u72 72)⟩,⟨Z1411,(R u49 Z2490 49),Z3281,(R (R Z5205 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),Z5844,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R (R Z1675 u80 80) u94 94),Z2731,Z3671⟩,⟨⟨(R (R (R Z908 u17 17) u22 22) u26 26),(R Z6853 u94 94),(R (R (R Z908 u17 17) u22 22) u26 26),(R (R (R Z908 u17 17) u22 22) u26 26)⟩,Z2038,Z2876,Z3881⟩,⟨⟨Z1196,(R Z7659 u94 94),Z1196,Z1196⟩,(R u43 Z2252 43),Z3101,(R (R Z4862 u8 8) u72 72)⟩,⟨(R u90 Z1452 90),(R u49 Z2525 49),Z3304,Z5282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5308,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1467,(R u49 Z2531 49),Z3310⟩,⟨⟨(R u90 Z488 90),Z5903,(R u90 Z488 90),(R u90 Z488 90)⟩,(R (R Z1778 u97 97) u102 102),(R u86 Z2764 86),Z3680⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z7098 u94 94),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R Z2048 u111 111),Z2881,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1222 u8 8) u20 20) u22 22),Z7696,(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,(R u107 Z2273 107),(R u127 (R u109 Z3134 109) 127),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5376 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1572,(R u49 Z2588 49),Z3432⟩,⟨⟨(R u107 Z556 107),Z6426,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1850,(R u127 Z2818 127),Z3758⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),(R Z7444 u94 94),(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,(R Z2096 u102 102),Z2942,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u90 Z1335 90),(R Z7772 u94 94),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u109 Z2324 109),Z3181,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5522,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,Z1610,Z2659,Z3519⟩,⟨⟨(R u45 Z634 45),Z6526,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1885,Z2845,Z3818⟩,⟨⟨Z1157,(R Z7536 u94 94),Z1157,Z1157⟩,Z2195,(R u90 Z2991 90),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1371,(R Z7792 u94 94),Z1371,Z1371⟩,(R u109 (R u78 Z2365 78) 109),(R u127 (R Z3260 u111 111) 127),Z5047⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5721,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u16 Z1642 16),(R u49 Z2694 49),Z3613⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6739 u94 94),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1996,Z2861,Z3861⟩,⟨⟨Z1184,(R Z7634 u94 94),Z1184,Z1184⟩,(R u107 Z2234 107),Z3074,(R (R Z4847 u8 8) u72 72)⟩,⟨Z1432,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u127 Z3292 127),Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5337 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1503,(R u113 Z2551 113),Z3324⟩,⟨⟨(R u78 Z498 78),Z6154,(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R (R Z1782 u66 66) u97 97) u102 102),(R u86 Z2775 86),Z3707⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z7139 u94 94),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u38 Z2052 38),Z2886,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u22 22),Z7722,(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,(R u107 Z2277 107),(R u127 (R u109 Z3143 109) 127),(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5380 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1577,(R u113 Z2605 113),Z3472⟩,⟨⟨(R u16 Z576 16),Z6442,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1859,Z2823,Z3762⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),(R Z7457 u94 94),(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,(R (R Z2101 u72 72) u102 102),(R Z2971 u26 26),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u90 Z1342 90),(R Z7777 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R (R u109 Z2328 109) u111 111),(R Z3206 u94 94),Z4932⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5577,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u127 Z1616 127),Z2666,Z3525⟩,⟨⟨(R u109 Z657 109),Z6558,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1889,Z2849,Z3825⟩,⟨⟨Z1161,(R Z7588 u94 94),Z1161,Z1161⟩,Z2204,(R u127 (R u107 Z3031 107) 127),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z1395,Z7818,Z1395,Z1395⟩,Z2435,Z3264,(R (R Z5194 u20 20) u84 84)⟩⟩,⟨⟨⟨Z406,Z5758,Z406,Z406⟩,Z1656,(R u113 Z2713 113),Z3619⟩,⟨⟨(R u16 Z787 16),(R Z6839 u94 94),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2020,Z2867,Z3866⟩,⟨⟨Z1188,(R Z7652 u94 94),Z1188,Z1188⟩,Z2242,Z3078,(R (R Z4853 u8 8) u72 72)⟩,⟨(R u90 Z1440 90),(R u113 Z2511 113),(R u127 Z3296 127),Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5356 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1514 u94 94),(R u113 Z2556 113),Z3351⟩,⟨⟨(R u43 Z522 43),Z6350,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1818 107),Z2790,Z3715⟩,⟨⟨Z1042,(R Z7144 u94 94),Z1042,Z1042⟩,(R u38 Z2061 38),Z2890,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R Z7738 u94 94),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u45 Z2309 45),(R u109 Z3151 109),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5404 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1584,Z2626,Z3493⟩,⟨⟨Z589,(R Z6458 u94 94),Z589,Z589⟩,Z1873,(R u127 Z2831 127),Z3793⟩,⟨⟨Z1148,(R Z7492 u94 94),Z1148,Z1148⟩,(R u109 (R u107 Z2140 107) 109),Z2978,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u90 Z1349 90),(R Z7782 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u45 (R u38 Z2334 38) 45),(R Z3210 u94 94),(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5653,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1625,(R Z2676 u84 84),Z3548⟩,⟨⟨Z724,(R Z6590 u94 94),Z724,Z724⟩,(R (R (R Z1939 u69 69) u97 97) u102 102),Z2853,Z3830⟩,⟨⟨Z1167,(R Z7599 u94 94),Z1167,Z1167⟩,(R u43 Z2222 43),(R u127 (R u107 Z3044 107) 127),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1408,Z7836,Z1408,Z1408⟩,(R (R Z2484 u80 80) u111 111),Z3278,(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5784,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1672 u80 80) u94 94),(R u113 Z2720 113),Z3653⟩,⟨⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R Z6850 u94 94),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26)⟩,Z2029,Z2873,Z3875⟩,⟨⟨Z1192,(R Z7656 u94 94),Z1192,Z1192⟩,(R u43 Z2246 43),Z3098,(R (R Z4857 u8 8) u72 72)⟩,⟨Z1446,Z2522,(R u127 Z3300 127),Z5268⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5364 u20 20) u84 84),Z88,Z88⟩,Z1523,(R u49 Z2576 49),Z3385⟩,⟨⟨(R u107 Z547 107),Z6410,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1840,(R Z2809 u63 63),Z3733⟩,⟨⟨(R (R Z1067 u17 17) u22 22),(R Z7258 u94 94),(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,Z2080,(R u49 Z2902 49),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u90 Z1281 90),Z7762,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u109 Z2316 109),Z3173,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5412 u20 20) u84 84),Z141,Z141⟩,(R u127 Z1602 127),(R Z2651 u20 20),Z3500⟩,⟨⟨(R Z612 u80 80),Z6494,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1880,Z2841,Z3810⟩,⟨⟨Z1152,(R Z7532 u94 94),Z1152,Z1152⟩,Z2176,(R u90 Z2985 90),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),(R Z7787 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u109 Z2358 109),(R u127 Z3246 127),Z5016⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5711,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1636,(R Z2680 u84 84),Z3585⟩,⟨⟨Z767,(R Z6599 u94 94),Z767,Z767⟩,(R u38 Z1964 38),Z2857,Z3854⟩,⟨⟨Z1180,(R Z7604 u94 94),Z1180,Z1180⟩,(R u107 Z2229 107),Z3065,(R (R Z4843 u8 8) u72 72)⟩,⟨Z1413,(R u49 Z2491 49),Z3282,Z5223⟩⟩,⟨⟨⟨(R Z483 u26 26),Z5860,(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R Z1677 u80 80) u94 94),Z2734,Z3672⟩,⟨⟨(R u90 (R u86 Z927 86) 90),(R Z6855 u94 94),(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,(R Z2043 u111 111),Z2877,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1197,Z7678,Z1197,Z1197⟩,(R u107 Z2269 107),Z3102,(R (R Z4863 u8 8) u72 72)⟩,⟨(R u90 Z1455 90),(R u49 Z2526 49),Z3305,Z5283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5330 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1468,(R u49 Z2532 49),Z3316⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5978,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R (R (R Z1779 u66 66) u97 97) u102 102),(R u86 Z2769 86),Z3683⟩,⟨⟨(R Z962 u17 17),(R Z7109 u94 94),(R Z962 u17 17),(R Z962 u17 17)⟩,Z2049,Z2882,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨(R (R Z1223 u20 20) u22 22),(R Z7701 u94 94),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,(R u107 Z2274 107),(R u109 Z3137 109),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5377 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1573,(R u113 Z2602 113),Z3439⟩,⟨⟨(R u107 Z557 107),Z6430,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1853,Z2819,Z3759⟩,⟨⟨(R u86 (R u70 Z1127 70) 86),(R Z7453 u94 94),(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,(R (R Z2097 u72 72) u102 102),Z2946,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u90 Z1336 90),(R Z7773 u94 94),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u109 Z2325 109),Z3182,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z5532,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R u127 Z1611 127),Z2660,Z3521⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z6534 u94 94),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1886,Z2846,Z3820⟩,⟨⟨Z1158,(R Z7538 u94 94),Z1158,Z1158⟩,Z2201,Z2993,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1385,(R Z7793 u94 94),Z1385,Z1385⟩,(R u45 (R u43 Z2383 43) 45),(R u127 (R Z3261 u111 111) 127),Z5048⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5722,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1643,(R u49 Z2700 49),Z3615⟩,⟨⟨(R Z776 u111 111),(R Z6784 u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,Z2006,Z2863,Z3862⟩,⟨⟨Z1185,(R Z7643 u94 94),Z1185,Z1185⟩,(R u107 Z2239 107),Z3075,(R (R Z4849 u8 8) u72 72)⟩,⟨(R (R Z1434 u20 20) u26 26),(R u113 Z2506 113),(R u127 Z3293 127),Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R Z5338 u20 20) u84 84),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,Z1506,(R u113 Z2552 113),Z3326⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z6182,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1784,(R u86 Z2778 86),Z3708⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z7140 u94 94),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z2054,Z2887,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R u86 Z1229 86),(R Z7734 u94 94),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u107 Z2278 107),(R u127 (R u109 Z3145 109) 127),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5385 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1578,(R u113 Z2614 113),Z3488⟩,⟨⟨(R u16 Z577 16),Z6446,(R u16 Z577 16),(R u16 Z577 16)⟩,Z1863,(R u127 Z2827 127),Z3763⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),(R Z7458 u94 94),(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,Z2102,(R Z2972 u26 26),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u90 Z1343 90),(R Z7778 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u45 Z2330 45),(R Z3207 u94 94),Z4933⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z5578,(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,(R u127 Z1617 127),Z2668,Z3545⟩,⟨⟨(R u109 Z660 109),Z6562,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1890,Z2850,Z3827⟩,⟨⟨Z1163,Z7591,Z1163,Z1163⟩,Z2206,(R u107 Z3035 107),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z1397,Z7822,Z1397,Z1397⟩,Z2456,Z3275,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5776,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1658,(R u113 Z2714 113),Z3620⟩,⟨⟨(R u16 Z796 16),Z6847,(R u16 Z796 16),(R u16 Z796 16)⟩,Z2022,Z2869,Z3868⟩,⟨⟨Z1189,(R Z7653 u94 94),Z1189,Z1189⟩,(R u43 Z2243 43),Z3087,(R (R Z4854 u8 8) u72 72)⟩,⟨(R u90 Z1442 90),(R u113 Z2512 113),(R u127 Z3297 127),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5360 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1515 u94 94),(R u113 Z2557 113),Z3353⟩,⟨⟨(R u43 Z531 43),Z6386,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1819 107),Z2791,Z3716⟩,⟨⟨(R (R Z1063 u17 17) u22 22),(R Z7193 u94 94),(R (R Z1063 u17 17) u22 22),(R (R Z1063 u17 17) u22 22)⟩,(R u38 Z2063 38),Z2891,(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1267,(R Z7740 u94 94),Z1267,Z1267⟩,(R u45 Z2312 45),Z3158,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5408 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1586,Z2628,Z3495⟩,⟨⟨Z599,Z6478,Z599,Z599⟩,Z1875,(R u127 Z2833 127),Z3794⟩,⟨⟨Z1149,(R Z7503 u94 94),Z1149,Z1149⟩,(R u109 (R u107 Z2141 107) 109),(R u90 Z2979 90),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u90 Z1353 90),(R Z7783 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2335 45),(R u127 Z3241 127),(R (R Z4943 u20 20) u84 84)⟩⟩,⟨⟨⟨Z300,Z5665,Z300,Z300⟩,Z1630,(R Z2677 u84 84),Z3553⟩,⟨⟨(R u16 Z732 16),(R Z6594 u94 94),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u38 Z1944 38),Z2854,Z3831⟩,⟨⟨Z1177,(R Z7600 u94 94),Z1177,Z1177⟩,(R u43 Z2225 43),Z3052,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z1409,Z7845,Z1409,Z1409⟩,(R (R Z2485 u80 80) u111 111),Z3279,(R (R Z5203 u20 20) u84 84)⟩⟩,⟨⟨⟨Z455,Z5786,Z455,Z455⟩,(R Z1673 u94 94),(R u113 Z2725 113),Z3654⟩,⟨⟨(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R Z6851 u94 94),(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26)⟩,Z2032,Z2874,Z3876⟩,⟨⟨Z1193,(R Z7657 u94 94),Z1193,Z1193⟩,(R u43 Z2248 43),Z3099,(R (R Z4859 u8 8) u72 72)⟩,⟨Z1449,(R u49 Z2523 49),Z3302,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5371 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1540 u14 14) u22 22) u26 26),(R u49 Z2577 49),Z3388⟩,⟨⟨(R u107 Z548 107),(R Z6414 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1841,Z2810,Z3735⟩,⟨⟨(R u86 Z1070 86),(R Z7261 u94 94),(R u86 Z1070 86),(R u86 Z1070 86)⟩,Z2081,(R u113 Z2921 113),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u90 Z1283 90),Z7765,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u109 Z2317 109),Z3176,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5413 u20 20) u84 84),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u127 Z1605 127),(R Z2652 u20 20),Z3501⟩,⟨⟨(R Z613 u80 80),Z6510,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1881,Z2842,Z3811⟩,⟨⟨Z1154,(R Z7533 u94 94),Z1154,Z1154⟩,Z2177,(R u90 Z2987 90),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1360,(R Z7788 u94 94),Z1360,Z1360⟩,(R u109 (R u78 Z2359 78) 109),(R u127 Z3252 127),Z5023⟩⟩,⟨⟨⟨Z343,Z5713,Z343,Z343⟩,(R u16 Z1637 16),Z2681,Z3598⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6606,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u38 (R Z1965 u6 6) 38),Z2858,Z3858⟩,⟨⟨Z1181,Z7608,Z1181,Z1181⟩,(R u107 Z2230 107),Z3067,(R (R Z4844 u8 8) u72 72)⟩,⟨Z1419,(R u49 Z2495 49),Z3283,Z5224⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),Z5863,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1731,(R u38 Z2748 38),Z3674⟩,⟨⟨Z936,Z6883,Z936,Z936⟩,(R Z2044 u111 111),Z2878,(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1198,Z7679,Z1198,Z1198⟩,(R u107 Z2270 107),Z3103,(R (R Z4864 u8 8) u72 72)⟩,⟨Z1458,(R u49 Z2528 49),Z3306,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5335 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1471,(R u113 Z2549 113),Z3320⟩,⟨⟨(R u78 Z492 78),(R Z5994 u94 94),(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R (R Z1780 u66 66) u97 97) u102 102),Z2771,Z3684⟩,⟨⟨Z981,(R Z7128 u94 94),Z981,Z981⟩,(R u38 Z2050 38),Z2884,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u22 22),Z7708,(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,(R u107 Z2275 107),(R u109 Z3139 109),(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5378 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1574,(R u113 Z2603 113),Z3460⟩,⟨⟨Z565,Z6434,Z565,Z565⟩,Z1856,(R u127 Z2821 127),Z3760⟩,⟨⟨(R u86 Z1128 86),(R Z7454 u94 94),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R (R Z2098 u72 72) u102 102),Z2958,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u90 Z1337 90),(R Z7775 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u109 Z2326 109),Z3184,Z4928⟩⟩,⟨⟨⟨Z176,Z5544,Z176,Z176⟩,(R u127 Z1614 127),Z2662,Z3522⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6546,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1887,Z2847,Z3821⟩,⟨⟨Z1159,(R Z7569 u94 94),Z1159,Z1159⟩,Z2202,(R u43 Z3009 43),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z1391,(R Z7795 u94 94),Z1391,Z1391⟩,(R u45 (R u43 Z2393 43) 45),(R u127 (R Z3262 u111 111) 127),Z5049⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5723,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u16 Z1645 16),(R u113 Z2708 113),Z3616⟩,⟨⟨(R u16 Z783 16),(R Z6797 u94 94),(R u16 Z783 16),(R u16 Z783 16)⟩,Z2017,Z2864,Z3863⟩,⟨⟨Z1186,Z7648,Z1186,Z1186⟩,(R u107 Z2240 107),Z3076,(R (R Z4850 u8 8) u72 72)⟩,⟨(R (R Z1435 u20 20) u26 26),(R u113 Z2507 113),(R u127 Z3294 127),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5353 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1507,(R u113 Z2553 113),Z3328⟩,⟨⟨(R u43 Z519 43),Z6298,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u43 Z1789 43),(R Z2781 u102 102),Z3710⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z7141 u94 94),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z2055,Z2888,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u86 Z1231 86),(R Z7735 u94 94),(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R u45 Z2297 45),(R u127 (R u109 Z3147 109) 127),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5386 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1580,(R u113 Z2616 113),Z3489⟩,⟨⟨Z579,Z6450,Z579,Z579⟩,Z1869,(R u127 Z2828 127),Z3765⟩,⟨⟨(R u86 (R u70 Z1140 70) 86),(R Z7459 u94 94),(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,(R u45 (R u43 Z2103 43) 45),Z2973,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u90 Z1347 90),(R Z7779 u94 94),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u45 (R u38 Z2331 38) 45),(R Z3208 u94 94),Z4935⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z5581,(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,(R u127 Z1618 127),Z2671,Z3546⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z6578 u94 94),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,(R u45 (R u38 Z1892 38) 45),Z2851,Z3828⟩,⟨⟨Z1164,Z7596,Z1164,Z1164⟩,(R u43 Z2211 43),(R u127 (R u107 Z3037 107) 127),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1401,Z7832,Z1401,Z1401⟩,(R Z2482 u111 111),Z3276,(R (R Z5198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5779,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1660,(R u113 Z2718 113),Z3637⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z6848 u94 94),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,Z2025,Z2870,Z3873⟩,⟨⟨Z1190,(R Z7654 u94 94),Z1190,Z1190⟩,(R u43 Z2244 43),Z3093,(R (R Z4855 u8 8) u72 72)⟩,⟨(R u90 Z1443 90),(R u113 Z2515 113),(R u127 Z3298 127),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5361 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1516 u94 94),(R u113 Z2558 113),Z3357⟩,⟨⟨(R u107 Z542 107),Z6402,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1828 107),Z2797,Z3719⟩,⟨⟨(R (R Z1064 u17 17) u22 22),(R Z7229 u94 94),(R (R Z1064 u17 17) u22 22),(R (R Z1064 u17 17) u22 22)⟩,Z2066,Z2892,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R Z1275 u17 17) u26 26),Z7749,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,(R u109 Z2314 109),Z3169,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5409 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1589,Z2645,Z3496⟩,⟨⟨Z605,Z6482,Z605,Z605⟩,Z1876,Z2836,Z3795⟩,⟨⟨Z1150,(R Z7522 u94 94),Z1150,Z1150⟩,Z2155,Z2983,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),(R Z7784 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u45 (R u38 Z2337 38) 45),(R u127 Z3242 127),(R (R Z4948 u20 20) u84 84)⟩⟩,⟨⟨⟨Z320,Z5699,Z320,Z320⟩,(R u16 Z1633 16),(R Z2678 u84 84),Z3559⟩,⟨⟨Z750,(R Z6597 u94 94),Z750,Z750⟩,(R u38 Z1949 38),Z2855,Z3847⟩,⟨⟨Z1178,(R Z7601 u94 94),Z1178,Z1178⟩,(R u107 Z2226 107),Z3057,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1410,Z7848,Z1410,Z1410⟩,(R (R Z2486 u80 80) u111 111),Z3280,(R (R Z5204 u20 20) u84 84)⟩⟩,⟨⟨⟨Z459,Z5814,Z459,Z459⟩,(R (R Z1674 u80 80) u94 94),(R u113 Z2726 113),Z3656⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R Z6852 u94 94),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,Z2035,Z2875,Z3878⟩,⟨⟨Z1194,(R Z7658 u94 94),Z1194,Z1194⟩,(R u43 Z2250 43),Z3100,(R (R Z4861 u8 8) u72 72)⟩,⟨(R u90 Z1451 90),(R u49 Z2524 49),Z3303,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z5373 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1541 u22 22) u26 26),(R u49 Z2578 49),Z3417⟩,⟨⟨(R u107 Z551 107),Z6418,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1847,(R Z2813 u63 63),Z3739⟩,⟨⟨(R u86 Z1072 86),(R Z7402 u94 94),(R u86 Z1072 86),(R u86 Z1072 86)⟩,Z2083,(R u113 Z2924 113),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u90 Z1287 90),Z7768,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2322 109),Z3179,(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5415 u20 20) u84 84),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u127 Z1607 127),(R Z2653 u20 20),Z3506⟩,⟨⟨(R Z614 u80 80),Z6518,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1882,Z2843,Z3813⟩,⟨⟨Z1155,(R Z7534 u94 94),Z1155,Z1155⟩,Z2178,(R u90 Z2988 90),(R (R (R (R Z4796 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1362,(R Z7790 u94 94),Z1362,Z1362⟩,(R u109 Z2361 109),(R u127 Z3255 127),Z5026⟩⟩,⟨⟨⟨Z344,Z5714,Z344,Z344⟩,(R u16 Z1639 16),(R u49 Z2682 49),Z3601⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6690,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u38 (R Z1967 u6 6) 38),Z2859,Z3859⟩,⟨⟨Z1182,Z7613,Z1182,Z1182⟩,(R u107 Z2232 107),Z3070,(R (R Z4845 u8 8) u72 72)⟩,⟨Z1420,(R u49 Z2496 49),Z3284,Z5225⟩⟩,⟨⟨⟨(R (R Z485 u14 14) u26 26),Z5864,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,(R u38 Z1742 38),(R Z2756 u22 22),Z3675⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z7073 u94 94),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R Z2046 u111 111),Z2879,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1201,Z7682,Z1201,Z1201⟩,(R u107 Z2271 107),Z3104,(R (R Z4865 u8 8) u72 72)⟩,⟨(R Z1464 u84 84),(R u49 Z2529 49),Z3307,Z5304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17838 ok17838)
