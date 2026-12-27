import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s42667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 792726996664057898) (lf 57349)) (node (lf 57727112241189) (lf 900827140743299136) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 9371864829330008408128) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1062937482117349384) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899282953) (lf 3277107) (lf 114362363183160) (lf 4899282953)) (node (lf 11879669927) (lf 7600815246673852039192) (lf 11879669927) (lf 11879669927)) (node (lf 130306960662733) (lf 74773166489608) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 1153011673955860492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1008900885806055464) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 129756533358700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 936852086518677524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120957017686156) (lf 1008913529116033048) (lf 120957017686156) (lf 120957017686156)) (node (lf 17114341567) (lf 1144024268058640456) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 130856044576824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140753999134952) (lf 114362363936836) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1204363) (lf 3178765) (lf 1071971071932874794) (lf 1204363)) (node (lf 57728185999369) (lf 927851485340483656) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 7822347338732888768584) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 8707628889501600137224) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3440961) (lf 1153029269363392572) (lf 2885787659)) (node (lf 12819161231) (lf 7084369463003828371480) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967755) (lf 950362884863918092) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855504637150434525356) (lf 8707709956493916209164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876933) (lf 3285391) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 7822284270745919422504) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 950357389050527782) (lf 6510288969) (lf 6510288969)) (node (lf 16846332147) (lf 846768000148668454) (lf 16846332147) (lf 16846332147))) (node (node (lf 12953329817) (lf 918826693899681832) (lf 12953329817) (lf 12953329817)) (node (lf 1441187618913452080) (lf 1135030262943416416) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942187) (lf 116012436930622) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 936839992964333604) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 1153024870511509552) (lf 9463472261)) (node (lf 1044931881915957384) (lf 1008918477656555596) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560226109437932765320) (lf 8855392030659290234956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 114358336552968) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11610988683) (lf 3244363) (lf 1044949475510779966) (lf 11610988683)) (node (lf 11879686313) (lf 9371810764144247308312) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579145) (lf 950367283044712462) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 801728704132038670) (lf 16175194343) (lf 16175194343))) (node (node (lf 1499287) (lf 3375485) (lf 1499287) (lf 1499287)) (node (lf 1405158271937216536) (lf 9298086847040151207976) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1007691) (lf 950367284923760682) (lf 1007691) (lf 1007691)) (node (lf 16980549875) (lf 846773497706807344) (lf 16980549875) (lf 16980549875))) (node (node (lf 1315106069458231330) (lf 105564659540032) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1071984268823871592) (lf 1990819) (lf 1990819)) (node (lf 9445872510601273245884) (lf 936852087592419364) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1153055656837546032) (lf 9597689991)) (node (lf 103915728511141) (lf 1144030866671910996) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710789) (lf 9298240000213807661152) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 1062963870396416008) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3359067) (lf 140753327751276) (lf 13892706439)) (node (lf 1089971177395601554) (lf 8265096191712208519192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 116012436586516) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1153024868229808142) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7969714099905612644488) (lf 113262784528419) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581245) (lf 1135007173199233078) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 140751649767472) (lf 8389369933) (lf 8389369933)) (node (lf 2023667) (lf 13959954488) (lf 2023667) (lf 2023667))) (node (node (lf 10847144904496058220550) (lf 864791188510081078) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477)) (node (lf 1153061709118554302) (lf 8560081975002093977638) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 1153019372550635562) (lf 155659)) (node (lf 31338833174537) (lf 927847087293972544) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 9371873836529263165504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 738665109437841416) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3178809) (lf 17181573176) (lf 110511187370119)) (node (lf 12819243175) (lf 9297915701458217795608) (lf 12819243175) (lf 12819243175)) (node (lf 130305886822541) (lf 116012436488200) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1153014972490792972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46730922074131) (lf 3228009) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930791) (lf 7084369471799921393704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 116009483042852) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 936853186030321684) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805764239) (lf 1135014318682636312) (lf 10805764239) (lf 10805764239)) (node (lf 17114325175) (lf 1080976072298594380) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 17180647480) (lf 141302345474257) (lf 141302345474257)) (node (lf 140753864818904) (lf 129756332032108) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 936846590839504944) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 954873085252239432) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013061) (lf 8265096218100487585864) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 7231916385199915925512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 3547567) (lf 1098992670905106492) (lf 5033517067)) (node (lf 855780697633505422) (lf 7822239225953552613400) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405532717199) (lf 1098994316951322636) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1153025967607234572) (lf 1957999) (lf 1957999))) (node (node (lf 1745045) (lf 3457393) (lf 1745045) (lf 1745045)) (node (lf 855784546461073558) (lf 9371810772940340330536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 950367284655325222) (lf 14564368585) (lf 14564368585)) (node (lf 16846315699) (lf 140748629737510) (lf 16846315699) (lf 16846315699))) (node (node (lf 15100813465) (lf 1008898686447255592) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 1144052855360962684) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925349) (lf 116012436979780) (lf 1925349) (lf 1925349)) (node (lf 141304224768245) (lf 1153014974101405732) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 936856486444302384) (lf 10000375941)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9298167931624653324364) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1098953083654176776) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472325) (lf 3490125) (lf 140751448555582) (lf 13758472325)) (node (lf 16174686377) (lf 8855337958876459368472) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360118984) (lf 1071972719321268238) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718443) (lf 140748226936846) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 3473789) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254906429) (lf 9298167911833444024360) (lf 8254906429) (lf 8254906429)) (node (lf 1810635) (lf 1071972721200316458) (lf 1810635) (lf 1810635)) (node (lf 2072821) (lf 1044931881311469616) (lf 2072821) (lf 2072821))) (node (node (lf 11611218085) (lf 116559776604244) (lf 11611218085) (lf 11611218085)) (node (lf 1630403) (lf 7600977392753112088630) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 140753327775852) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544365527102) (lf 1153029267752779812) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 1153024870645727282) (lf 10134610055)) (node (lf 130304812916909) (lf 1135030264486920288) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 14161674335) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 1153049057083326472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3288457225) (lf 3490139) (lf 1153052362060709992) (lf 3288457225)) (node (lf 12013838485) (lf 8855446045267516456984) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 1098994317488193556) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1044949472289554446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972865490711117960) (lf 107213927677976) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548461) (lf 927847087897952320) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 116012436832306) (lf 1843421) (lf 1843421)) (node (lf 17114783987) (lf 17181179960) (lf 17114783987) (lf 17114783987))) (node (node (lf 11342766215) (lf 918834390481076278) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1153002877594271752) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002353) (lf 114360349818918) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8707709972986590625834) (lf 1138821)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1153011673687425032) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756688309476966532) (lf 3359035) (lf 140753863868472) (lf 756688309476966532)) (node (lf 16040583345) (lf 900814493675225112) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132620) (lf 1071972718918615048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 936845488911941644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981044251920580612) (lf 3178861) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 7822239234749645635624) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 116012436717604) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 792723705108496420) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10738647182) (lf 107213927809064) (lf 10738647182) (lf 10738647182)) (node (lf 35738356260913) (lf 1008919577772163150) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214430691488) (lf 1044951124644003900) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 1040507) (lf 1062977066146562152) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3440913) (lf 1044931877552980016) (lf 2483101701)) (node (lf 97318121808009) (lf 1135017070347386952) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 8855446071655795523656) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 1153018270757289992) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 3260741) (lf 1153049060572987452) (lf 11476787339)) (node (lf 1071961176731336846) (lf 9371765728147973521432) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1071971074416623758) (lf 950349690858405902) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13503584177088541573222) (lf 1071971069919608844) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3691192343) (lf 3195253) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 8855337967672552390696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843417) (lf 1071972720931880998) (lf 1843417) (lf 1843417)) (node (lf 68727329300565) (lf 846770199171924010) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 352291) (lf 1135014319756378152) (lf 352291) (lf 352291)) (node (lf 141300197630113) (lf 7822284278442500816950) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925351) (lf 140751649931332) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 936845490522554404) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 1062963873080770608) (lf 13221666949)) (node (lf 97318390292621) (lf 1008919579315667022) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 9298113889528636407886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 8707709954294892953608) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3375445) (lf 1062963874422947908) (lf 5301723147)) (node (lf 132504104607917) (lf 8265060162915189489688) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 950349691261059092) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1153014972625010702) (lf 16040911055) (lf 16040911055))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4093992987) (lf 9372080988917983051816) (lf 4093992987) (lf 4093992987)) (node (lf 2056395) (lf 116010288349232) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 140749300826160) (lf 16980549861) (lf 16980549861))) (node (node (lf 15369314469) (lf 138550009159804) (lf 15369314469) (lf 15369314469)) (node (lf 55531042054213) (lf 9298077847537477845046) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852630117) (lf 720652915320127496) (lf 7852630117) (lf 7852630117)) (node (lf 141304358985919) (lf 140751448342564) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 140751448457266) (lf 13356032135)) (node (lf 130303739076749) (lf 1144046259834699888) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 116009215262728) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 936826797213990924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149536802717708) (lf 3440993) (lf 1153055660998295662) (lf 149536802717708)) (node (lf 16443220133) (lf 9372026936926361485336) (lf 16443220133) (lf 16443220133)) (node (lf 9003002017000365523092) (lf 116009886548010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363561) (lf 1153049057485979662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14832378005) (lf 878307490654584856) (lf 14832378005) (lf 14832378005)) (node (lf 1564735) (lf 1135012670757371968) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1098994319501459506) (lf 16980353229) (lf 16980353229)) (node (lf 16577781943) (lf 1044938478381236284) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282290311) (lf 1008906378532012067) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 8855337980866691924032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 792721504474628104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249067201) (lf 8707709970787567370278) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 936856486041649194) (lf 1138823)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 9298239982621621616704) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294652502150) (lf 3277117) (lf 1153025970828460092) (lf 900812294652502150)) (node (lf 16040419495) (lf 1008900884732313624) (lf 16040419495) (lf 16040419495)) (node (lf 12322920488879339946054) (lf 950352989259120652) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307497500845) (lf 1153019370537369612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268876947) (lf 3309933) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 9371765736944066543656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1098994318561935396) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 1044925284241702948) (lf 1990771) (lf 1990771))) (node (node (lf 12751913102) (lf 878301994170105896) (lf 12751913102) (lf 12751913102)) (node (lf 11806208975238779568176) (lf 1080980470345105492) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 140750105501756) (lf 942181) (lf 942181)) (node (lf 17114816755) (lf 140753327358060) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 936852088397725744) (lf 4630618117)) (node (lf 792726454291169416) (lf 954875276826345507) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035209) (lf 9372026963314640552008) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 1153019370268934152) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3375433) (lf 1153052359107919932) (lf 1155085)) (node (lf 62126769446953) (lf 7822284261949826400280) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595533) (lf 950357387439915022) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584176538450182222) (lf 1153052355886694412) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282175639) (lf 3252619) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 8855355982071061905448) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777817) (lf 950357389318963242) (lf 1777817) (lf 1777817)) (node (lf 1675407238955302996) (lf 1062942981286101034) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1400995) (lf 100067101401142) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595480224) (lf 9371810780636921724982) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1990891) (lf 17181573203) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 846766893926121508) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 8707908134668730171440) (lf 2617319431)) (node (lf 130303739125925) (lf 1008922877850550356) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 9371954912317672259668) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 936856483759947784) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3539285) (lf 1062977069367787624) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 7822347312344609701912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 950357387842568212) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1153019370671587342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929289) (lf 3506559) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548349) (lf 927841590339813430) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 114361021128752) (lf 6510321741) (lf 6510321741)) (node (lf 7986896951) (lf 114361155977266) (lf 7986896951) (lf 7986896951))) (node (node (lf 8412490009117514285188) (lf 139649520484419) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1152998479547695112) (lf 7852564517) (lf 7852564517)) (node (lf 140204578889919) (lf 792724797640802342) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541666164743) (lf 3326257) (lf 114361826246712) (lf 22541666164743)) (node (lf 8707655931444491223180) (lf 6715371531134182948888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 950356287525617672) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 87970325921804) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (node (lf 134153036513428) (lf 900814494748966952) (lf 134153036513428) (lf 134153036513428)) (node (lf 778263) (lf 116011094507580) (lf 778263) (lf 778263)) (node (lf 132507191877809) (lf 114359947919380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684796045) (lf 918841536568459288) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 954873083708735560) (lf 8523341879) (lf 8523341879)) (node (lf 778319) (lf 116011630624824) (lf 778319) (lf 778319)) (node (lf 17248985321) (lf 140750106132540) (lf 17248985321) (lf 17248985321))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 4899528711) (lf 7822338327135587500096) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 855771899257929736) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 1071971071664439334) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 9482770506746634698944) (lf 936845490925207594) (lf 90117)) (node (lf 31339370061863) (lf 918839888039215168) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 140748226887688) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926082057) (lf 3359031) (lf 140750642249784) (lf 40134926082057)) (node (lf 12819243179) (lf 7822176175558769311768) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 950362884595482632) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 936839991353720844) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 1080958479844114472) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 950350791846445092) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 8560136008302017871892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120958896832660) (lf 1080953530968047640) (lf 120958896832660) (lf 120958896832660)) (node (lf 17114341567) (lf 927853684967718988) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 134154579509304) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140753999134936) (lf 1062957274937262148) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 1335435) (lf 3244301) (lf 140751448391722) (lf 1335435)) (node (lf 89464347790445215167578120) (lf 927851487487967304) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128107132035271) (lf 8265069196502723313736) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960348811304) (lf 1153014972222357512) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885804043) (lf 3473729) (lf 1044949475376562236) (lf 2885804043)) (node (lf 16040583335) (lf 7379517368183718068248) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967751) (lf 950367282910494732) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368015970476) (lf 1153024868095590412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253525) (lf 3342703) (lf 1253525) (lf 1253525)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 116009617260582) (lf 6510288921) (lf 6510288921)) (node (lf 16443662515) (lf 114360350670886) (lf 16443662515) (lf 16443662515))) (node (node (lf 15100813465) (lf 918841537642201128) (lf 15100813465) (lf 15100813465)) (node (lf 106115691421857) (lf 1144037462198173792) (lf 106115691421857) (lf 106115691421857)) (node (lf 876611) (lf 1062965523287736382) (lf 876611) (lf 876611)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 936853187909369904) (lf 10000343173)) (node (lf 1044931881915941000) (lf 1008918479804039244) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262138234951729288) (lf 9298113888429124780108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 1044909887320424456) (lf 15638012073) (lf 15638012073))) (node (node (lf 13758472331) (lf 3375437) (lf 1062963874020294718) (lf 13758472331)) (node (lf 12953460909) (lf 7600959361861928157208) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 116012436537358) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 846764700405825550) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159239) (lf 3391869) (lf 12282159239) (lf 12282159239)) (node (lf 4228358195) (lf 8855392010868080934952) (lf 4228358195) (lf 4228358195)) (node (lf 614427) (lf 116012436766762) (lf 614427) (lf 614427)) (node (lf 16443662549) (lf 855780696961564720) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348921001831055364) (lf 107215270019136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 8855337975369133785142) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1099005866588143720) (lf 1597603) (lf 1597603)) (node (lf 2089087) (lf 8560136017098110894116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 140749434191922) (lf 10134560903)) (node (lf 97318390243469) (lf 1080987066810892384) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9372026976508780085344) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1071971069651173384) (lf 15772246187) (lf 15772246187))) (node (node (lf 1695887) (lf 3391835) (lf 140753461969006) (lf 1695887)) (node (lf 12685041829) (lf 8855392002071987912728) (lf 12685041829) (lf 12685041829)) (node (lf 102762974726248130400632900) (lf 1044951121959649300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171696) (lf 936853185627668494) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 972865490711134356) (lf 756694357796782104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16980123837) (lf 1144014372453990454) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 116010422566962) (lf 15101305045) (lf 15101305045)) (node (lf 2089207) (lf 127554087092280) (lf 2089207) (lf 2089207))) (node (node (lf 88859811120682653817520134) (lf 878307492667850806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 9298239977124063477814) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 6493920521460625080328) (lf 15638241445) (lf 15638241445)) (node (lf 1153061708850118846) (lf 1153018272770555942) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 1044928579018096682) (lf 548875)) (node (lf 57728185999399) (lf 927848738507571264) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 6936714436824497684488) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111943) (lf 3227961) (lf 140753058463800) (lf 110512261111943)) (node (lf 11879637135) (lf 9371702677753190219800) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629901) (lf 114358336872456) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 792710503989641228) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46730922074117) (lf 3260777) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772698647) (lf 7379517376979811090472) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728711) (lf 950362886474530852) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 140751448211476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112087) (lf 1144003925751349272) (lf 12819112087) (lf 12819112087)) (node (lf 2089151) (lf 1135019267827138636) (lf 2089151) (lf 2089151)) (node (lf 141302345375905) (lf 950363987596787772) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056315) (lf 130855843659886) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1153019372953288752) (lf 1089541)) (node (lf 97318121824393) (lf 1008916278633300040) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 8855392028460266979400) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 936845488643506184) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3178821) (lf 140751448539196) (lf 9597722763)) (node (lf 1071961176731369638) (lf 8264961083723387158552) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071971074416656582) (lf 140751649472524) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 69826572574799) (lf 1153029266142167052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408773) (lf 3482023) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 7527172394363048755240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777877) (lf 116012436733990) (lf 1777877) (lf 1777877)) (node (lf 9224480056519836713138) (lf 792727003643379754) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075617) (lf 1008913530189774888) (lf 15101075617) (lf 15101075617)) (node (lf 106115557105825) (lf 7379562420672666271798) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990885) (lf 1044951125180874820) (lf 1990885) (lf 1990885)) (node (lf 141304224768237) (lf 792723698129174564) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 8707746005082144538672) (lf 11074117765)) (node (lf 15772000427) (lf 1144026466477916236) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 140746615619592) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758734477) (lf 3359055) (lf 1153049060707205182) (lf 13758734477)) (node (lf 16174817457) (lf 9298059816646293913624) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898670284) (lf 1098994317085540366) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040943823) (lf 1153011674090078222) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094058539) (lf 9371954888128416448552) (lf 4094058539) (lf 4094058539)) (node (lf 2056413) (lf 1098994318964588586) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1062946279820984368) (lf 16443547861) (lf 16443547861))) (node (node (lf 95119098552453) (lf 116561320181844) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7822338321638029361206) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1099009165123027054) (lf 7852597349) (lf 7852597349)) (node (lf 14093884494345342271550) (lf 1044949473765949476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 8707718984583891894322) (lf 11208351879)) (node (lf 130304007577741) (lf 1144037463741677664) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 950336496316022792) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 1153051256106614792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288440841) (lf 3318163) (lf 1153055660595642472) (lf 3288440841)) (node (lf 16443138213) (lf 9298167903037351002136) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 140751649538068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 1062963870799069198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 221195) (lf 819744752580083736) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 954868685662224448) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1044951123972915250) (lf 14832804045) (lf 14832804045)) (node (lf 16577880247) (lf 855787294031331388) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503532199) (lf 918841538581725238) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 7600959383852160712768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 738678308946083848) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002337) (lf 1044926379994841126) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1153024870108856362) (lf 1204357)) (node (lf 57727649128485) (lf 1080969474624847936) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123534404) (lf 8855446067257749012544) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 3178813) (lf 7231979464182001549372) (lf 900803497552822404)) (node (lf 16040468623) (lf 918828892184739864) (lf 16040468623) (lf 16040468623)) (node (lf 8707854107422429315212) (lf 1098994316682887176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1153018271025725452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243039678052057092) (lf 3195245) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93694038668630720082395158) (lf 8264961092519480180776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1630359) (lf 1044951123033391140) (lf 1630359) (lf 1630359)) (node (lf 9445818464107209818288) (lf 90170691354660) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12751995030) (lf 819747494782369827) (lf 12751995030) (lf 12751995030)) (node (lf 35738356228145) (lf 1135020367338766414) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214162190496) (lf 1062965523153518652) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 17114833147) (lf 1071984265401319528) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 140749299974192) (lf 4630585349)) (node (lf 128104984289445) (lf 1144024267454660680) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 9298167929425630068808) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 801715504221143048) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 3293509) (lf 8781713131959281877052) (lf 13624270987)) (node (lf 1071961176328683662) (lf 7379562404179991855128) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1071970524325265550) (lf 950350790370050062) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503521126143666995278) (lf 140751448145932) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893331) (lf 3228021) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 9298059825442386935848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1098994318696153126) (lf 15101272217) (lf 15101272217)) (node (lf 1675407238955417700) (lf 855777398426681386) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 417827) (lf 1144021519011135528) (lf 417827) (lf 417827)) (node (lf 869299194305052832) (lf 8265006136212335362102) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990887) (lf 127557510496360) (lf 1990887) (lf 1990887)) (node (lf 141304224653501) (lf 8560081973902582349860) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 1071971072335527984) (lf 13221798021)) (node (lf 130304007577771) (lf 1080977173353726030) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 9298167932724164952142) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 1153024867827154952) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723143) (lf 3391829) (lf 140751448604740) (lf 5301723143)) (node (lf 132504104607913) (lf 8855355973274968883224) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 950350790772703252) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 936845489046159374) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560988168) (lf 3408255) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8254890027) (lf 864791195556511798) (lf 8254890027) (lf 8254890027)) (node (lf 137453719142602) (lf 950362887279837232) (lf 137453719142602) (lf 137453719142602)) (node (lf 16980549845) (lf 97867272749106) (lf 16980549845) (lf 16980549845))) (node (node (lf 11611185285) (lf 138551552737404) (lf 11611185285) (lf 11611185285)) (node (lf 46734143692805) (lf 9371864823832450269238) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 6493884492663606050824) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953199) (lf 1153049058962374692) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 1153052358436831282) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 1144052854756982908) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601103884) (lf 950349690455752712) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630630988) (lf 1152999579327774732) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149536802717704) (lf 3473761) (lf 149536802717704) (lf 149536802717704)) (node (lf 16443023509) (lf 9372080980121890029592) (lf 16443023509) (lf 16443023509)) (node (lf 729159) (lf 116010289201200) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1153051256509267982) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684894349) (lf 900809545872900120) (lf 12684894349) (lf 12684894349)) (node (lf 4362592311) (lf 1144019870012129344) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 140751649783858) (lf 1810637) (lf 1810637)) (node (lf 17249001717) (lf 1062952876890751036) (lf 17249001717) (lf 17249001717))) (node (node (lf 15503646887) (lf 1008913531129298998) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 9298059838636526469184) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 801728703729385480) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 1153024869840420902) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1153029268155433002) (lf 1204359)) (node (lf 31339370061833) (lf 1144019869408149568) (lf 31339370061833) (lf 31339370061833)) (node (lf 12101532535098123517960) (lf 9372026958916594040896) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040712) (lf 1153012773199069192) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900812294652502148) (lf 3350935) (lf 936856487249608764) (lf 900812294652502148)) (node (lf 12819193999) (lf 1080958478770372632) (lf 12819193999) (lf 12819193999)) (node (lf 12322848423038629232654) (lf 950356287794053132) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127393965) (lf 114358604988428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 7379562412976084877352) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 140751649669156) (lf 6510288981) (lf 6510288981)) (node (lf 8255348851) (lf 140748495519780) (lf 8255348851) (lf 8255348851))) (node (node (lf 1319065) (lf 864783498371137576) (lf 1319065) (lf 1319065)) (node (lf 1441187619047702584) (lf 1135023665873649748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 140751649865788) (lf 827459) (lf 827459)) (node (lf 17114816747) (lf 6494001601647080685604) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 8560136023695180660784) (lf 2483200005)) (node (lf 1044931881915957412) (lf 954875282128011340) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906121) (lf 9372081006510169096264) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 846751500763332616) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5167489035) (lf 3408201) (lf 1153055657642852412) (lf 5167489035)) (node (lf 7583703081) (lf 8265006119719660945432) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 116008006647822) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 738678309348737038) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237139) (lf 3449251) (lf 1237139) (lf 1237139)) (node (lf 35737953443865) (lf 9298077839840896450600) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 116009885696042) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 140748898172970) (lf 16980549875) (lf 16980549875))) (node (node (lf 1466531) (lf 107214598930486) (lf 1466531) (lf 1466531)) (node (lf 1153027620231053472) (lf 7527172402059630149686) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925315) (lf 17181597904) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345000124) (lf 114360215601188) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 1153049059767681072) (lf 2617368583)) (node (lf 103915460059277) (lf 1080980471888609364) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 9298239993616737894484) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 8707745983091911983112) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892706443) (lf 3359063) (lf 1071984268622545000) (lf 13892706443)) (node (lf 12282388627) (lf 8265069170114444247064) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 116008409301012) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 140747018272782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389140541) (lf 954863188104085558) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 116012436815920) (lf 8389402717) (lf 8389402717)) (node (lf 8523800679) (lf 1044932980823097394) (lf 8523800679) (lf 8523800679))) (node (node (lf 1368103) (lf 139651064365182) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8855392018564662329398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 720654014831771656) (lf 6778560549) (lf 6778560549)) (node (lf 140204578824383) (lf 6936768496512700645414) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1677795333) (lf 3162419) (lf 1062952873400696888) (lf 1677795333)) (node (lf 8707709976289488486540) (lf 7084306412609045069848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 950357387037261832) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314358860) (lf 846764700271607820) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1812111379) (lf 3162467) (lf 1812111379) (lf 1812111379)) (node (lf 134152365310100) (lf 918828893258481704) (lf 134152365310100) (lf 134152365310100)) (node (lf 974919) (lf 116011228725310) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 140748226986004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832279693) (lf 927848735823216664) (lf 14832279693) (lf 14832279693)) (node (lf 12953575607) (lf 1008916279237279816) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 14161674296) (lf 1040479) (lf 1040479)) (node (lf 17248985305) (lf 114361961283646) (lf 17248985305) (lf 17248985305))) (node (node (lf 26940786663461) (lf 1135014320695902262) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 882793497022201864) (lf 7449927719) (lf 7449927719)) (node (lf 141304224686273) (lf 140751448358950) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 1153018273038991402) (lf 90119)) (node (lf 26940786663433) (lf 918839882200670272) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 127557308317752) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 8264898033328603856920) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 950367282642059272) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1153012773467504652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 945853788350218387) (lf 3178857) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772796967) (lf 1135001675372658728) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 950352990869733412) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 8707709960891962720276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120958896832652) (lf 1080971123154092056) (lf 120958896832652) (lf 120958896832652)) (node (lf 1564855) (lf 954875282731991116) (lf 1564855) (lf 1564855)) (node (lf 193520556818524) (lf 17180549176) (lf 193520556818524) (lf 193520556818524)) (node (lf 135256306680024) (lf 140750643003460) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1597579) (lf 3260685) (lf 1153049059365027882) (lf 1597579)) (node (lf 97318121824421) (lf 954873077803057187) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 9298086864632337252424) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960214593576) (lf 792708304966385672) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5033287691) (lf 3506497) (lf 1062963873886076988) (lf 5033287691)) (node (lf 16040386703) (lf 7527091320773662916632) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 116012436520972) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 936853185493450764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295441557) (lf 3375473) (lf 14295441557) (lf 14295441557)) (node (lf 105015642742935) (lf 8855301938875533361192) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 950362886608748582) (lf 5973286937) (lf 5973286937)) (node (lf 16846348531) (lf 1044926383753330726) (lf 16846348531) (lf 16846348531))) (node (node (lf 15101075617) (lf 927848736896958504) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744829) (lf 1135039059036438640) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 1071972722542493758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 1153012775078117412) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 8560145030894435418160) (lf 11074084997)) (node (lf 1400875) (lf 1080976073842098252) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 9371900864724097204300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 1062924286098341896) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3391821) (lf 1071971073275052094) (lf 112711552835723)) (node (lf 16174686381) (lf 7822320290746845429784) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 1044951121556996110) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 114359947870222) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 4228358187) (lf 9298113868637915480104) (lf 4228358187) (lf 4228358187)) (node (lf 104576584825608356753915930) (lf 1044951123436044330) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549861) (lf 882802294725836848) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348921001831055364) (lf 109964250415176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 614467) (lf 9298059833138968330294) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1071986467847127148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902529118) (lf 8707709969688055742500) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 936852088531943474) (lf 11208302727)) (node (lf 130304007577765) (lf 1080987068958376032) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 9372081019704308629600) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 1098992667415445512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 3440987) (lf 140753864622196) (lf 1006739465)) (node (lf 12685041813) (lf 9298113859841822457880) (lf 12685041813) (lf 12685041813)) (node (lf 102762089264516544363790356) (lf 1062965520469164052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138928) (lf 1153025967741452302) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 972861642219094152) (lf 878294296514854936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 900825490133680192) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 950362887414054962) (lf 15101305037) (lf 15101305037)) (node (lf 2023655) (lf 129753110380600) (lf 2023655) (lf 2023655))) (node (node (lf 10847144912192639614982) (lf 900819991971561526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 9372026953419035902006) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 666607515399782408) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678910) (lf 936846590168416294) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 140748897321002) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 954870336271843392) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 936838891573641224) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3277113) (lf 140753326932024) (lf 110512261111941)) (node (lf 16040468647) (lf 819749700382408728) (lf 16040468647) (lf 16040468647)) (node (lf 8117504253868195217548) (lf 1044951121154342920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 6936768482219049484300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243006692703223812) (lf 3309929) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424767508519) (lf 7527091329569755938856) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023635) (lf 950363985986175012) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 747687708834709540) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12819112079) (lf 1144021517937393688) (lf 12819112079) (lf 12819112079)) (node (lf 1581121) (lf 1144026467081896012) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 950367286131720252) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 8523849851) (lf 134154378543220) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3244303) (lf 846773490995888176) (lf 872488965)) (node (lf 128104984289447) (lf 1008916280780783688) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 9298113886230101524552) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 8560081958509419560968) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3195205) (lf 8707908141265799938108) (lf 11476770955)) (node (lf 1071953479747289230) (lf 8855256894083166552088) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 936862535504150670) (lf 950340894765252622) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826438324303) (lf 1044949472155336716) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 7822320299542938452008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 1044951123167608870) (lf 14564368537) (lf 14564368537)) (node (lf 2007157) (lf 801734202898137130) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1080971124227833896) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 7527136373262611120182) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1062965523690389572) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 6936768495413189017636) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1153029268558086192) (lf 13221601413)) (node (lf 1053936882281627786) (lf 1144026468625399884) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181279307) (lf 9298239989218691383372) (lf 7181279307) (lf 7181279307)) (node (lf 8255299691) (lf 7231970428395444469768) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828891447050372) (lf 3440975) (lf 1153051259730493502) (lf 918828891447050372)) (node (lf 106114751766697) (lf 9371846792941266337816) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670280) (lf 140751649488910) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773452495) (lf 936839991487938574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 3539325) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094058523) (lf 9298239969427482083368) (lf 4094058523) (lf 4094058523)) (node (lf 1728715) (lf 140751649718314) (lf 1728715) (lf 1728715)) (node (lf 2007269) (lf 1071953479075741744) (lf 2007269) (lf 2007269))) (node (node (lf 125905692598437) (lf 123156846370912) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 140753461993582) (lf 7047258181) (lf 7047258181)) (node (lf 141304358985975) (lf 1062963872275464228) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 1153025970157371442) (lf 13355835527)) (node (lf 103915460010125) (lf 1135039058432458864) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 950337595827666952) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930661) (lf 1153055654153191432) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 149534520999944) (lf 3375457) (lf 1153052362329145452) (lf 149534520999944)) (node (lf 16443138197) (lf 9371954879332323426328) (lf 16443138197) (lf 16443138197)) (node (lf 8117540287063797563540) (lf 116009483894820) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1071971070053826574) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805747853) (lf 878301993096364056) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 1008911881190768704) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 1062965522482430002) (lf 16980353237) (lf 16980353237)) (node (lf 17114783975) (lf 882808891795603516) (lf 17114783975) (lf 17114783975))) (node (node (lf 100616656707719) (lf 927848737836482614) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 747685508200841224) (lf 16443547813) (lf 16443547813)) (node (lf 17249067249) (lf 936852087726637094) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8707718980185845383210) (lf 1335429)) (node (lf 31338833158153) (lf 1080971125838446656) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460469257547055112) (lf 9298167925027583557696) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454227529) (lf 747672308692598792) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 900812293645844612) (lf 3195197) (lf 936853188714676284) (lf 900812293645844612)) (node (lf 12819194023) (lf 927836091439497240) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898083468) (lf 140751649439752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7010564465713276665868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243039678253408260) (lf 3244397) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730989123407855654) (lf 8855256902879259574312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023575) (lf 1062965521542905892) (lf 2023575) (lf 2023575)) (node (lf 9445818464106941382832) (lf 846766900637040676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12751995022) (lf 819747502097350696) (lf 12751995022) (lf 12751995022)) (node (lf 35738222010417) (lf 1144027566593523790) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 1071972722408276028) (lf 843877) (lf 843877)) (node (lf 16980599027) (lf 140753058922600) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 7010609521500759752752) (lf 1409392645)) (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 9371954905720602493000) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 936846588155150344) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3342661) (lf 9003074060844199149628) (lf 13624500363)) (node (lf 1450033) (lf 7527136356769936703512) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 950352989393338382) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573198) (lf 1153049057351761932) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1253527) (lf 3277173) (lf 1253527) (lf 1253527)) (node (lf 35737953558569) (lf 9371846801737359360040) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777865) (lf 140751649685542) (lf 1777865) (lf 1777865)) (node (lf 1675403390463279188) (lf 114360619106346) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1351843) (lf 100067101294627) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 8855301946572114755638) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 129756533751916) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 1153018272636338212) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1098992670099800112) (lf 1105927)) (node (lf 103915460059301) (lf 1135020368882270286) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 8855446078252865290324) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 936853185225015304) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014781350232070) (lf 3424597) (lf 1153051260133146692) (lf 1216014781350232070)) (node (lf 1080969475564863656) (lf 9298077831044803428376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1745107) (lf 950352989795991572) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 1153018271159943182) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028832560971784) (lf 3441023) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228276267) (lf 900819992575541302) (lf 4228276267) (lf 4228276267)) (node (lf 1810525) (lf 950363986791481392) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 846774597218435122) (lf 2023543) (lf 2023543))) (node (node (lf 15369347237) (lf 139649520484387) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 8265069186607118663734) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 630578718380752904) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953151) (lf 1153051257985663012) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1122313) (lf 3244337) (lf 855787287454646328) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1144052856904466556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 950350789967396872) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314408036) (lf 6493920523659648335884) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 149536802701320) (lf 3490145) (lf 149536802701320) (lf 149536802701320)) (node (lf 103366039732372) (lf 819749701456150568) (lf 103366039732372) (lf 103366039732372)) (node (lf 974937) (lf 116010423418930) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 792721505279934484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832377997) (lf 900827138058944536) (lf 14832377997) (lf 14832377997)) (node (lf 8523358271) (lf 918844286689706056) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 116011093688376) (lf 2072797) (lf 2072797)) (node (lf 16577896681) (lf 1071960076145508412) (lf 16577896681) (lf 16577896681))) (node (node (lf 15503515783) (lf 1080963977066709046) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 9371846814931498893376) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 87970057486344) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 1044949473900167206) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1044949474168602666) (lf 1335431)) (node (lf 57728186064937) (lf 1144021520621748288) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614661) (lf 9372081002112122585152) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040680) (lf 765686707202113544) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3375425) (lf 8560172059089269456956) (lf 1138699)) (node (lf 16040583339) (lf 1135001674298916888) (lf 16040583339) (lf 16040583339)) (node (lf 12322920488879339945998) (lf 950357387305697292) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167116) (lf 140746884055052) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220755) (lf 3162479) (lf 1220755) (lf 1220755)) (node (lf 105015642841239) (lf 7527136365566029725736) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 792724804620124198) (lf 7852679219) (lf 7852679219))) (node (node (lf 1581217) (lf 878307491728326696) (lf 1581217) (lf 1581217)) (node (lf 1441187619047702576) (lf 1144030865128407124) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 140750105600060) (lf 876647) (lf 876647)) (node (lf 1144052860663513322) (lf 747687701855387684) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 8707709976285125509168) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 954875276826345539) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 7822347340931912024140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 855758700152291336) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167489029) (lf 3424585) (lf 936856487383826494) (lf 5167489029)) (node (lf 7583834161) (lf 8855301930079440338968) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 950362884998135822) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 765699907113009166) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 1405158271937331240) (lf 9371864816135868874792) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1007709) (lf 950362886877184042) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 801737501433020464) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 105564659515427) (lf 1351717) (lf 1351717)) (node (lf 1153027620096835744) (lf 7600959378354602573878) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1925283) (lf 17181573215) (lf 1925283) (lf 1925283)) (node (lf 9445872513899808129212) (lf 1044925280483213348) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 1153051258790969392) (lf 2617434119)) (node (lf 130304812884139) (lf 1135023667417153620) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1153029265873731592) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171591) (lf 3424599) (lf 140753059315816) (lf 1171591)) (node (lf 16308953267) (lf 8855364980474223640600) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 950362885400789012) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 936852086116024334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394313) (lf 107212584542232) (lf 119307817394313) (lf 119307817394313)) (node (lf 173731159212093) (lf 1008906383632629814) (lf 173731159212093) (lf 173731159212093)) (node (lf 6241820749) (lf 1062965522348212272) (lf 6241820749) (lf 6241820749)) (node (lf 8523800631) (lf 103364830920760) (lf 8523800631) (lf 8523800631))) (node (node (lf 10846928731713944436742) (lf 864791188308672547) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 8855446061760190873654) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 639585917635510280) (lf 15906709733) (lf 15906709733)) (node (lf 1153061709118619886) (lf 7010555472807673069606) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 2751668233) (lf 3195187) (lf 140750105313336) (lf 2751668233)) (node (lf 8707709974640019669132) (lf 7379454317788934766616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 74772361183240) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 114359947853836) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3195235) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675118133396) (lf 927836092513239080) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 581655) (lf 14161674400) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 6936768486617095995412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832607373) (lf 954870333587488792) (lf 14832607373) (lf 14832607373)) (node (lf 12953575607) (lf 1080973873275338824) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 127557509644344) (lf 1843297) (lf 1843297)) (node (lf 17248887001) (lf 1062953976402378814) (lf 17248887001) (lf 17248887001))) (node (node (lf 31338833174565) (lf 1144021519950659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 8855355995265201438784) (lf 13893181639) (lf 13893181639)) (node (lf 7986798631) (lf 114359947821064) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 1153049059096592422) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 8707664936990316838954) (lf 155655)) (node (lf 57727649128487) (lf 918841539252813888) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503777927) (lf 9298086860234290741312) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 6493992579054663139336) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325703) (lf 3522871) (lf 129756331606072) (lf 92919001325703)) (node (lf 16040468651) (lf 8855193843688383250456) (lf 16040468651) (lf 16040468651)) (node (lf 130306960629957) (lf 114358336774152) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 936842190377009164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 1144008874627416104) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023641) (lf 950357388916310052) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 1153024868632461332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120958896734348) (lf 1134996726496591896) (lf 120958896734348) (lf 120958896734348)) (node (lf 17114325175) (lf 1008918478260535372) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818520) (lf 17181597752) (lf 193520556818520) (lf 193520556818520)) (node (lf 140753999036632) (lf 127557308776552) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 1597587) (lf 3293453) (lf 1153052357899960362) (lf 1597587)) (node (lf 92919941079177) (lf 954873077803057219) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 9371873840927309676616) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 6936768480020026228744) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885902347) (lf 3522881) (lf 1071971073140834364) (lf 2885902347)) (node (lf 16040583311) (lf 7600878297068635340824) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967695) (lf 1044951121422778380) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 9002866868873060663308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 135802505322663) (lf 9298023796645367906344) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 950363986120392742) (lf 15101272277) (lf 15101272277)) (node (lf 16577880243) (lf 1062940782262845478) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953329817) (lf 954870334661230632) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744817) (lf 1144046258291196016) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 140751649882174) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 765702100364902436) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 1153025970023153712) (lf 13221568645)) (node (lf 1342130965958639626) (lf 1135019267223158860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443753096) (lf 8855446073854818779212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 1071931485487300616) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 3457357) (lf 1098992671039324222) (lf 11610988677)) (node (lf 12953460905) (lf 8265042148516679974936) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322191048) (lf 1062965520066510862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485263) (lf 1062937482520002574) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759301653) (lf 3441021) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228358171) (lf 8855446054063609479208) (lf 4228358171) (lf 4228358171)) (node (lf 1810643) (lf 1062965521945559082) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 114361021759536) (lf 16980549845) (lf 16980549845))) (node (node (lf 1315106069256880132) (lf 113262785298510) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1614019) (lf 9371846809433940754486) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1099008065611399276) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902398014) (lf 1153024869706203172) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 8707709977384637136946) (lf 13355786375)) (node (lf 103915728511117) (lf 1135030262339436640) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 9372081028500401651824) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 140751448113160) (lf 1941613) (lf 1941613))) (node (node (lf 3288457229) (lf 3473755) (lf 1153051262549065832) (lf 3288457229)) (node (lf 16443220147) (lf 9371900836136794882072) (lf 16443220147) (lf 16443220147)) (node (lf 102762974726248130400632852) (lf 1071972719723921428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921200) (lf 1153029266276384782) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 972865490711134344) (lf 94568939978776) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980123837) (lf 918839888643194944) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 950367285460631602) (lf 16980386013) (lf 16980386013)) (node (lf 2023607) (lf 130852622024760) (lf 2023607) (lf 2023607))) (node (node (lf 12282306727) (lf 900827140072210486) (lf 12282306727) (lf 12282306727)) (node (lf 125907571875973) (lf 9372080996614564446262) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 936830095480487944) (lf 15906676933) (lf 15906676933)) (node (lf 17249067261) (lf 1153019372282200102) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 936852087995072554) (lf 1106053)) (node (lf 31339370061861) (lf 1008911880586788928) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 9298113881832055013440) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 8560027915313891016712) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3326265) (lf 140753461166136) (lf 110512261243017)) (node (lf 12819243151) (lf 864785696656195608) (lf 12819243151) (lf 12819243151)) (node (lf 8707800064226900869260) (lf 1062965519663857672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 7010555458514021908492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981044251920580612) (lf 3342697) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 7600878305864728363048) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 950367284521107492) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 765702107344224292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12819030159) (lf 94569275613224) (lf 12819030159) (lf 12819030159)) (node (lf 35738356260921) (lf 954876382243618894) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013430876934635680) (lf 116012436914236) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1024123) (lf 17181573280) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 114361020907568) (lf 1409359877)) (node (lf 128104447402121) (lf 1080973874818842696) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 9371900862525073948744) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 8707655911099364409352) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3227973) (lf 9003056046445689634876) (lf 13624254603)) (node (lf 1071961176731369614) (lf 9297978751853001097240) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1071971074416656526) (lf 116009215311886) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826438291535) (lf 1062963870664851468) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910023) (lf 3178869) (lf 1677910023) (lf 1677910023)) (node (lf 1107986125593821334) (lf 8265042157312772997160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 1062965521677123622) (lf 15101272265) (lf 15101272265)) (node (lf 68727329415253) (lf 93469226237994) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 1134999476013858856) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 7600923349557583544374) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876131) (lf 1098994320709419076) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 7010555471708161441828) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 1044949474571255856) (lf 11074183301)) (node (lf 97318390292645) (lf 954876383787122766) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996939) (lf 9372081008709192351820) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 936852085713371144) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3457359) (lf 1153052359242137662) (lf 1171471)) (node (lf 132503030833321) (lf 7822338305145354944536) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898653896) (lf 116009215361044) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718439) (lf 936842190511226894) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988180) (lf 3359103) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8254890035) (lf 9372026945722454507560) (lf 8254890035) (lf 8254890035)) (node (lf 2056403) (lf 950357389721616432) (lf 2056403) (lf 2056403)) (node (lf 2007253) (lf 1098975076840013872) (lf 2007253) (lf 2007253))) (node (node (lf 11342749829) (lf 123158389948512) (lf 11342749829) (lf 11342749829)) (node (lf 46734412161093) (lf 8855355989767643299894) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 140753864646772) (lf 7047258149) (lf 7047258149)) (node (lf 141304358985967) (lf 1071971071530221604) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 1153029268692303922) (lf 11208417415)) (node (lf 130304812884133) (lf 1135039060579942512) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 950340894362599432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722662989) (lf 720654015100207116) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1225005487863463944) (lf 3408225) (lf 1153055660864077932) (lf 1225005487863463944)) (node (lf 12684927125) (lf 9298239960631389061144) (lf 12684927125) (lf 12684927125)) (node (lf 9003002018649834406036) (lf 116009618112550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 140751448162318) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684894357) (lf 864780748853870616) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 1080969475228827712) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 1071972721737187378) (lf 1810645) (lf 1810645)) (node (lf 17114783927) (lf 114361827065916) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 765699906710355976) (lf 15369543845) (lf 15369543845)) (node (lf 17249067233) (lf 8560136018197622521894) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1153025969620500522) (lf 1597573)) (node (lf 57728185999397) (lf 1135012670153392192) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532526851584983048) (lf 9371954901322555981888) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 57731139051561) (lf 936839991085285384) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7379454317793297612932) (lf 3244349) (lf 8707718990081450033212) (lf 7379454317793297612932)) (node (lf 11476983951) (lf 954857689203769368) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 950340894631034892) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 936846588423585804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876947) (lf 3260781) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 9297978760649094119464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004269683425430) (lf 1071972720797663268) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818463007429755056) (lf 114360216453156) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 104464343285902) (lf 819747495654899752) (lf 104464343285902) (lf 104464343285902)) (node (lf 11806208975238779568176) (lf 1008922876307046484) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 1098994320172548156) (lf 876645) (lf 876645)) (node (lf 16980599019) (lf 1071986464424575084) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 7231970450385677025328) (lf 2483134469)) (node (lf 128104984289417) (lf 927853686511222860) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 9298239987019668127816) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 8707664918298619166728) (lf 15638241481) (lf 15638241481))) (node (node (lf 909820592747806859) (lf 3342663) (lf 1153051259596275772) (lf 909820592747806859)) (node (lf 4362477609) (lf 7600923333064909127704) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 950356287928270862) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541540430) (lf 1153051256375050252) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10268893319) (lf 3342709) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 7822338313941447966760) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 950356289807319082) (lf 14564270233) (lf 14564270233)) (node (lf 13724936101522781798484) (lf 1044928582776586282) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 100067102187574) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151776) (lf 9298023804341949300790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 134154580263028) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 1153019372147982372) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 140751448440880) (lf 1006706695)) (node (lf 95119232770189) (lf 1144027568137027662) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9298167936022699835476) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153025967338799112) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 3490133) (lf 1153052359644790852) (lf 1171595)) (node (lf 1466419) (lf 9371864807339775852568) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 936846588557803534) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751533025017882) (lf 918834391085056054) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 6510321749) (lf 950367285326413872) (lf 6510321749) (lf 6510321749)) (node (lf 8523800691) (lf 855781796473192498) (lf 8523800691) (lf 8523800691))) (node (node (lf 15369281669) (lf 139649520787582) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 9298086854736732602422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 936825697433911304) (lf 7852564549) (lf 7852564549)) (node (lf 141304358887615) (lf 1153014974235623462) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1677795335) (lf 3309873) (lf 882808885621522488) (lf 1677795335)) (node (lf 8707709976289488486564) (lf 774711505085333528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 950352988990685192) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749317144652) (lf 792721504743063564) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 134153036513444) (lf 864785697729937448) (lf 134153036513444) (lf 134153036513444)) (node (lf 729111) (lf 14161281080) (lf 729111) (lf 729111)) (node (lf 141303419363537) (lf 846764700808478740) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14832607393) (lf 918823944382414872) (lf 14832607393) (lf 14832607393)) (node (lf 69823350956087) (lf 927851485944463432) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 116011227922488) (lf 794719) (lf 794719)) (node (lf 17249001705) (lf 1098981673909780540) (lf 17249001705) (lf 17249001705))) (node (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 7600977398250670227520) (lf 6912811079) (lf 6912811079)) (node (lf 7986815079) (lf 846764700003172360) (lf 7986815079) (lf 7986815079)) (node (lf 17249050849) (lf 1062963872409681958) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1062963872678117418) (lf 1597575)) (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 9298077857433082495048) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 936842190108573704) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3408193) (lf 8707746011679214305340) (lf 1006739467)) (node (lf 16040419471) (lf 1144008873553674264) (lf 16040419471) (lf 16040419471)) (node (lf 12322920488879339913230) (lf 116007872430092) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167084) (lf 936852085981806604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295408787) (lf 3211631) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322675) (lf 7600923341861002149928) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 950356289538883622) (lf 5973385241) (lf 5973385241)) (node (lf 16577896691) (lf 91270202982438) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843361) (lf 900827139132686376) (lf 1843361) (lf 1843361)) (node (lf 1441187619047669808) (lf 1080987067414872160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 950367286265937982) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 6936723459416915230756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 9002857881465015205936) (lf 4630814725)) (node (lf 1044928033423917192) (lf 954875284275494988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 8265096220299510841420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 882780298319167496) (lf 16175145129) (lf 16175145129))) (node (node (lf 1207006482449645572) (lf 3457353) (lf 1153029269497610302) (lf 1207006482449645572)) (node (lf 1369155863667154984) (lf 9298023787849274884120) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085556937) (lf 950363984509779982) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 792721504877281294) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 1405154423445192728) (lf 8855364989270316662824) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 680011) (lf 950363986388828202) (lf 680011) (lf 680011)) (node (lf 2007283) (lf 96767761121328) (lf 2007283) (lf 2007283))) (node (node (lf 1315073083908046852) (lf 105564660326464) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1597507) (lf 7822320307239519846454) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1062977069569114216) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 140748494667812) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 1153052358302613552) (lf 4765048839)) (node (lf 130303739125901) (lf 1144030864524427348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1044949471886901256) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3490135) (lf 1071986467645800556) (lf 13892706439)) (node (lf 16308920467) (lf 9298086838244058185752) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045589) (lf 950363984912433172) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722695729) (lf 8707709957593427836942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720660063086346376) (lf 107214597963811) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559213) (lf 1080963977670688822) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1098994319367241776) (lf 8389369941) (lf 8389369941)) (node (lf 7986798647) (lf 104464342564920) (lf 7986798647) (lf 7986798647))) (node (node (lf 10847144912192706764834) (lf 864791194952532022) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 936826796945555464) (lf 16443580645) (lf 16443580645)) (node (lf 1153061709118619838) (lf 936845490656772134) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4899151881) (lf 3227955) (lf 114361960480824) (lf 4899151881)) (node (lf 8707709976289488437388) (lf 7527028270378879615000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 116007603994632) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 140748226920460) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 134153036398740) (lf 954857690277511208) (lf 134153036398740) (lf 134153036398740)) (node (lf 974871) (lf 127557510103144) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 936845489448812564) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103364831641740) (lf 1008895936929988632) (lf 103364831641740) (lf 103364831641740)) (node (lf 1581247) (lf 1135017068803883080) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 129756532932664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153056760913527000) (lf 140750240350270) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 22542605918217) (lf 900825489529700416) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 9298077853035035983936) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1044923083607834632) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 1153051258119880742) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p42667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205448d517d927a215a8bdc45f017d45e6406885a9207169440a8902a2ef1a748b8c6550cae154a8b5c2bf22c7215c49e8870a2b321648a8c93f10cd103e2079163081e111c8a6c34506aa38d4466c2e31c9d208640388390225111e1408e1e881f103c732871b104239542078e650686111a440c80f110120862078e6505e2393c14188179c3e0bac8a7471b85e2393a24ac2c905962bda223c2eb1c69103e70b84951bce454472081b50e5a111c1848e55081e397c11985e3228e076472c804b09c245d437f8e67074e0b52353d16f1041103e8a891591c6a39041848e5505c6393c0d785f90416103c3cf87a11cc2399c2f487030d3e191c32c8e1f051e377c051913310b2202c4338246881f390410585f90b9612546f386a70c42102c4988739125e201c42b8e410b9612546f3820b0bf21a9c310840b12621ce449a880f11621874186830b06121cb48a686b9081e396235cc3c700a617bc1f6440f892a379c205893122a2390410585cb0e5a322c6438c8907820f3401e840f081a0f6c28088db11ba206c40b88ed119a25548b986b91cc211942bf8b9b1cce1fdc5cb46b9923a23ec36b85f90b9606bc64585e90d42191c32986590b4a398c70f871b22661f1c35c844b0935453624a8de708be453472c83c1007a0f6a8a6c49519120f1c02985ef22e20fba498c4dd09c2396444ac3c700a617bc1f746a78b96456471a84951bce241448388071016215c41d8895122624c439c873309ba13842d08e59078e014c2f783f108be0b8c35386791cc11a9e72784891bae0d7401a8e41041617e40d78337021a001c0f044479c2e06bc24a8de70d4e07e41198e5f0b9617e422384dd09c239641e380530bde0fbc2058621229a2412223ce170d4e08cc72f85f90b9607e439684951bce32248b58e59078e014c2f784470c42102c1f783ed22e315ac29584ee888f06bc4828907100e202c42b883b088e00048b8516b8d4e08cc72f85f90b9607e40d784951bce00f48b586d70c3a241448388071016215c41d844722e3001c089516b892a379c01e86a70466397c2fc915103f206bc8a683c10b9622ac482892f07b6187439c845f0ce21e7c8bb46a7892a379c8a88e41228e39641e085d7007a13843538e5f0bf2082c8b587390f3e45c442b8807115624141ed861d08be1b5c33891778d4639828b8ce41041617e48b6c1af03bd45ae10585f9035e24bc8a6c80710ae077a353c4951bce45448a38e5909c2175c8ac8e350e5a06d42f181d90022012c1718dd722d645d48b691711c3e1e7c05086a708be45328bacdd71cb23224730848f08d22e148b9c56f09e145c68a891471cb212546f384e10bc6456471a81b505c607640258dd722d600442eb81af22da387c050914d08be1a843238739048e24bc8b7c93d10c945b632c824ca2d7393c6eb8e590e5a1bfc3848e61091e1e842348b8b170a15bc3e05159835e12546f391511c8203f438e830505b221ec403892f22b2451c72c85d709c21cd28acce41060a06bc38e84951bce03f416c887d101621640fc82331cbe17e40ef4495a2a206d402784951cc217a40ec823305de0ba41798e5f1c9e38d473285cb22b21e7c73387030d3e19648b4c34b1c3d459e42c9165927e21f28b1c2891ca945860d9800700aa0b6418081f6a2b31c740d991611c81125624a8dd702da37f224ac4951c3e013c8a88e4105de0ba41798e4f1c6a39943d081b30e3a17448ac914722c307e411282331c2e397c1828733125e201c42b887b088e457e00382d8a2b338d405c866722a239040da8e59091e11a48ac81d9044a08cc70b830516ae1d9c197915d8a121e128acd1511c82178c0e88e5f15f6082c1408e16892b454c1778e4e891f12542a4848ea2a3454472c85ef04ca39841308e4f04c6375c1278e1f03a6454c1a58e3505d639942e88e650f42379c01a80a10c9632248ac915b8cf202fc48c882791d6209a8acc3c708be0fb41f891578a5245562b784eea2a70ba48a7515184c6375c1278e1f0142099473082611c9e174c234914d229f0d2c71a514d80720f0417482eb1bce399427080bf07b6452e41188af927222ba8a4c0a1017d451e0da80530bde07628a2c4e1152d450e48a91419272213a89fc5d50076071a89ec663016a093247fc80d11fe169289dc5f50c3944e66eb913781ce377a89ac5630a4e163a139c2730d471a8c2d486a6a26706c402d81e0a2630f3c72c50efa11242ac1c790c8a1d743bc875512f80b217e40f050f1878200fc1ed8e6509c2379a877d0ef0db243c2896c36903a6049c17f48bf925622fa895c20703f6383a894c5310ffa1642893c42f083e145a892d1210da9111e2fc81e28883111c2828440a2470f1c27485eb07e1448632e865b0aa5447e22c85530cb612ca88ec53702c9446e29b8166a23323bc312c94511a5188e31285950c45445e4a288ee88db112c236511588b612ca889c5170f9a154a3ecc5170fb2154a27cc4ff09f21f1a888c3fd08a612d4256510f87fa12c2886c5650b1905a67098e25041638b20afc1690a12057a885c64b0ce944262fa864f0d651a5609d81988d071a0c34a85c4a20f1a1434b85c4a20b15dc28d85570b05440e2ac8584a203156423650ff9cc6398436d8e2aa1fb15dc2918586a1f7156487cc57721ef148c2bf50f5815e154a879c1ad0385) (q (ReplayFast.packedGroup 6 0x201c4058905125e219c12385970b42191c3258e610bd20ba417182eb1bce399489e881b12661cda8c7c09d0f72385c70f81b1231e2164405886710fa091c1a585a11c9e0bbc6f38e4101fa0c1416c518f813a457c3dc8e171c3e06c426f81f903be0c14720515f8f72385c70f81b109be07e42ce859f048e219c434880b101a390442c887f060a457c0ee516790d245e4899513785b2459c0ee4935a34237f2402c80500191ee626f81f9081e38ac7208935072a0e4c7278e5505de0bc41718de71cca38d407e871d036644dc70b830505b221f440588590f72077a89bce41081e38ac49a8393052a395249ad1371caa24d42078e2b234a06bc89b8e551c82137c0fc840f1c560a7414d8ddf233a215c4038871057e464487f51379c82137c0fc91a3100e215c89b91851c2d44de8c79137233e137c8c984df0452397c20791a71c55464e0f38b5ea26f137c1148e5f231e0dc48cf8e41081e38ac1818e3505c60bac7278e65052e44dc8c98e610dbe1e845b78ba50ff20ed289bcdd7081e44dc71551a785321b74731518f881e38ac8d291a3100e215c8c78e4109be07e420786590cbe398c38882291c2e06bc18485fb03bd468e8d1840f1c56469605680b12271468e43884df03f2103c7159191231e197c87f82bea31f467c8c75191a33e46428d0c3a91ccd467e0e484dea33b461402d8e550f720782404c8090019466e2f4869e912f24e444b5197835e077c0f0830f00b6395414d8dde8f7317ec3dc5193815a464632c918f836a09328c2c1af0612077c0ee85fb00b6398c14f8ddea2e717d48a7c6dd0c3944f63cf869f1cce1b5c37586fb1cc644ec72f4935852a385a0bec0ad02fa44f412686610aa524ce26e84e11cb2245e1e383f189120fc244cc3c10bae13841ed487b85e23992424c48708f2154a412c80710f60b62410c93d10f520660a9880f9032212226fc4df1c811ee614e8e628e37453c70f467b8f72152c3e044df90421c6c73284df0cf6203c2eb8e59228e096470f881b904a375a407c67b0e3639942078e2b1912399c44c8053009e39646f384e11266397c37d8c89081e38ac38d8e651132013c6f380531cb213844998e5f1042393c1e0802b002e206c733879f0cf617a40da91730406385c48b86070c8a102c1ec88b1231a203c71a893506361cd472a8719068a171432c8e1ea2e7013c02981d315fe1a8c2b584f09267013c029821d03a645ca48bc60703ee01bc038877d0eee145a44cc4df1bae19ec8c282591c3e2084412ce4f081e38ac1a28e5501ce37f40c68dde903719ec2f484df1bae103c71588211c9e0e5438d8e651036245c8c2825905d2387c6f381b1014200d41ae8893112e2264403880d101e21944998825048e02fc2d0845f0e6e13742708e5922d30f1c1f84917881e38ac4108e4f072a1c6c7328053009e39646f384e12321206e410871b1c6a206c8c2804f05f1206e33d88211c9e09648b4467b8cf6014c1e3840f1c56208472783950e36399473087a1103607542e8891708be0fc435c84dd0a52464c1748e350e3a463c39b51939912455248bc40f1c56208472783950e36399473087a10ba20d7444b8899101a203c49989170cf216843994c87922e203c44c835c8cf7103c71588211c9e0e5438d8e651cc21e8440d81d50ba2137c6eb8e59078200e42348c871bce0ba471a871d232e0f5c2059193101e245c33d86d70dbe43fc72f91998c0219128c9ce5909be375c730871b1cca17442078e2b1042393c1ca87a1190e379c1748e350e3a464a8cbc71b1cca20847278e610f421744458880f232724d4399517587820f6c39b91539162322e4908934990f11a401c83c10f421744270835d07b622bc44b481b89be1c6c7329147230a39640278de709c245d226fc8211c9e012c8c282571c3e137c8a98de689bf2084727804b230a09c438d8e651cc21e840ea85d104ae387c32581b10172322c643919309ba138426f8e59078e0fc422f86791222201c432824706a20d4c05480a30a8a238440d882f01d9464e2078e2b1042393c1ca804b230a09c48c95195854639528c9c71b1cca20847278e610f4217448c8c739231f24cc406889706b946162078e2b1042393c1ca871b1cca06d40ec85e30bd2397c73086df043a1e845818af7160a1fec38b48218e3639942078e2b036a32241778de71c822084025826d03b2451c2f18e591cbe138410e9173a2e62bfa410c2e31c6a0bbc6f3871b1cca06d46eb8035230a451c72c83c10bae13848c683db104211a473085e90cb20764008824c9043375c8c291471cb21c6c73282ef1bce00d427082e31c6a03f470f882101420bbc6f382e31c6a03f438d8e650e3a06cc720886510f6091c16c914d0c9e0c1472a8e630546385a8c6c71d231322c440789350e6946161778de705c638d407e871b1cca1c740d98e41081e095413781d303aa387c730864b01421744123886510d2201c4068911125e21fc16c914d060a395470b918508be11a472c83c707e2137439a51859cc219dc15190fe902f192c0d891848e371c6c40b918904ae375c2078e2b05d638d41a18e55053644da8c5c93f10e5462640b85ed036a0764175804b1c6a103c71583431caa0a6c89c51878696393a40bc2f1102e393a8c2c0a108d219dc4889183900e219412351819cc645fe1538dde9237) (ReplayFast.packedGroup 6 0x22cc13382e705ca399c64487030f661a8c878865508f50eae0058e0d035a224a0e2c1f91c8208b470b83090756393c0e2800b1c1a06b40ef81dd0bf6016c89b43ab9c8209a4425893d10ae0d148c28e1e82f339541d581791c9e0ec422341799c82002c70681fd1c2e085c72f86071262099c0bc8e610dfe1774322853505ce1e0c1d682d4926306ec3938323126207da1d5ce552326387c1a28e4f04ce37f41d58af706ea399c58387ed05a9071642b893d1096002c70681ad05ce0b947328de70bb200ec0e251a3927a212c13443b19bfa0ec4733519384d2212c49e88572325111e7208267071e002c7068af703fa0d142238e16838f14e43b1878482f3002c70685d51c8206b40fe8e170516377c1408e1f0c96028c12388691272213c0e3913f02f1464e8c58e409127224c0e243f1a316387a133c2671c82002c70681ad07e2464c70f43f19c82002c70691a307e2385a8d1ce4f0512468a8cace631bbe219e32791a684d3002c70681ad04d1099e4338e17232a387c144826690cf465470f8e41001638341f8c1fd07e20a3c405cddf100f016c0d6880703c216542ce81c12306469a403c1ad10ae216449e893f1096219c0e08597234d0fc672a8267101509a60e0887d037e175473283f11cc1099e0058e0d035a09a41338e61100e375a8d4c0690a2d469e0518246a34b20fc4908850a3431d9c8cfc5350c861e128cace41001638340d6919384a609447308dd70baa00dc0e3884b127a215c8c551918646145a8c7c1ad03fa077a8c5c00b1c1a0a041418e171caa07f48c25187878211a41ed5183a2de212a878c00b1c1a39942ec869f0d46179c22f90f11cb1457e47588b2a29b45f4425448b835a071a23dc47b0916154a89bce630526377a403c64b0142460c40351238bf2188249bc64b0cf1209636c8824926b10040144933878213841ec493180360b82466c0a311992426426918b057d23360058e0d035a091c3278345232a398a449c03b02f300dc6f381791bad0fc62f2800b1c1a00ac01f803b006e39646f38dd7078e13a41f8487d835a17640e0487b9cc6216e2fd864f23212096324867490371b5c34e48079096002c70680371caa06b44038e17038e06fc2ea81fb1cc238ac134880b868a393a403c84b0016383401b8e55100e397c1aa880b1c69205637486449017181c0db800b1c1a06b464481c7037e171c2ea85d90bb607e47308e651cb21c8c1e385c50d0219143ba9127064201bc0fb48079096002c70680370f7306b42e781c680e301c40fb471b80a2448a005c80b0f72387c005864f1cc6167472088071c9e0b8c71a871b06064652403c7b91c3e201c8d1480d902a24da403c80b0f72387c005864f0546398a3c0c6df057d002e26f880b0452397c00585f51cc620348ca440f8f02141c3c4400b881e393c171800b1c691c6e3dc8e1f03620bbc1788de71cca03f438e88250e35002e26f880b0452397c3dc8e1f03620bbc1788de71cca1c742e5871b100e219447d82470016169238dc4df101608a472f85cb03f2241449786210e6a102c498440f89be202c1148e5f1c8207e42078e2b072a1c6c1758e650b96203472a881b1cc61b7415f861d10ea20b649c890890370a8c405480d8f72453470f471b8f721c6a405c7b91c2e387c0d884df03f2390489b880d1c6a0c140ef8859101621f48c387b91c3e06c41778de701fa0b6438e887a901b1ee470f880d229a3952406c40f1c8238ac46691370f72385c70f84df03f20b8c72782eb1cca2034730864b0f42224c8c8480d836a137c20782410bc6206c30086530dd2467c34f882d0d4215c4171880d0ff21eea416c5510f2a1f6c2e286d507920a9c256480da33e137c207824110361ba42f186530d421a7c2b887b905c6180489b8e171c3e07e40da89c30b8a0a9c3948ddf0f76028c02d91330fae216c36a880d092e20b406a481ba33e44dc26f840f0482178c720918f0f72385c70f81f91c563224731864f22be0b8c8c8880710e20afc49a90ff039e0ba41758de71cca206c49980cd16d615cc24484f0a32306c442b886503c245fe0028246a2bf103c71588cd872a233289ec395057d44de26f81c90b3e137c3dc8e171c3e06c40fc913d22fe393c17182ef1c6a379c8af80fd000a44da8bfce170bf6398c2ce87b91c3e06c48c88247229a028c8bf8e54a323103c7158e41072a44f426f81f910ca201c444833ca27b06d426f840f0482178c70b85fb1cc617cc2ce8e410f72387c0d88e2b060a0c2471a82e305d6393c7328395227a009c16f85c50ca639843d09191048e2194449c80711260d728c8ce551cc61ee48c88e1ea27b1ee472085950b3a385c2fd8e630612395470f81b1227a201c43282472323028c8bf513d881e390426f82410bc6385c1828e3505c6393c1758e650602224c482913ca31f46448c78e35233e00843dc840f1c2e387c0d884df03f2390412085e305c60bac7278e65232621944038893120a46842ca85fb1cc646946ef805b03ba0c0489ec40f1c560e5426f81f9036a0d743d082e11cc216e489e51a58f72387c15391a3868a39528d0d18f1c6a137c17187b903f2464470b8e1f2266377c055881aa327464404e87b91c2e387c0d884df03f2091c8a6859d0c9e39548999180a323463c71a919f013a00443dc8e1f0362137c0fc885710b2))) (q (ReplayFast.packedGroup 6 0x250c3b183ad131e26442a5854f0f1615443cd879906b646e43d383730cce19c457a8afb02820cc40cc81f1019e038c07891d1017214d42668490a3a31d8c3c291130c0e171431b8408a3930dc48e4409b8ec6026c8e7c38b1cc71b0c3f1409b8ec6398c1c683ad05aa026c3c151cd8802145a04dc5390a6a29dc57c807f1c62026604c800f0135472e29c852b0a6229dc57f8b010aee155c87b4e639cc60e2c3f146bb8c661aea8dcc7ed23720e7240ac6010bba2052731c2bd0d862c0a1d6ce6314ee066c1d651c986b60e728dec6c90d9e1712731ce631602067c1d6518b80fe1052731ce630aae156c8de4e638a4615dc2c188ef128a250c731918b15ee1cb48df51c78e7e1d342e251c58d861f728e1c3830fc5462e0ce83aca1e323b487e43ad875a2c1c8788b010a621fbc8c550f1a1e22bdc39687490e9e2c1457f855b220a47064778945128646fe3c7835b0f4943c61d68b0721e2379e3f88383076d15fe29c8162875b398c396874f15fe0eb457b819d0e5a1d3c57f83ad15ee06ac580855f0a3615ec6f3857e9ccb0df446b4de7a1e21d3c57f855f0e5a0eb457b81ab1602146c3c88de70f4a1e8c269857b11da23bc4a8894511c2253c46984e709c6041c0c1857315f60f3c230867115f2151458185350c7a0d1c3ff87c70eaa1e1a6f3c72d0e9e2bfc1d68af70356399458043ad8abe15ec1ba835b10ae379c4a184f5128a23bc1d68583033e2c021d6c55f10ae250c4a288ef075a4414580518f8af6463a8decaff0e8e2c128ddc04503b146e615e8b02910f22a444351b7a20a0e6c8dac8f5236723dc45251b18a6a18f43c341ab8a6206aa8d7c8ed235b25444a751ab8af61d741bb87c6a347041c0c1519d8246060a89bc125030506ae0d59136a1e343c43a78afea32f1f1c8cac94f12a222741cd518f8ab6215c6f3894309ea25144778582a30b1d741bb8de6a1e346148c790f0a327048408b8028875b463c2b485310b1e164443d87ef160a2c1c1d6837106ee2bd446bc14103250eb63f78b0710ae252c47b88d7128625144a9857b09a6379c1d684f515fa138c25d84b715f20f3c57d518f8abe155c582887b160143c68c2836115ee0d64396836d05ce43c45828b010ad214c42c887730fde2c1c1ba8de70eba2bd40a083850659462e2b48590a30b1cb40cf90f1160146061fe8444a1e3155c1ac836d21e145fe46687a4a27325144a151378ad220042c85117883643fe46988bb928a22ea878cb050f1e1e94732c8cd2209398e3a48b049cc324ec46a4e1f89a6146c2738e17a23244126f3c57b0f1a215c3e38ddf928625144a94dd791a62514421487b8a6221ea644c13502c5233688b89428d771d8c31385c50f361aec3ee48b38272058a44bc78f0f491d2e26a874b224217123a2c73b0e8a171243dc5670fee1642432c07501e5216e4a8889c90af1e343d2484f8e9e14ac3c141c3807e070a223c5290ade13b21f8c56b07ba13b21d6c7fd0fee1fbc5818b05160e1aac3c687c884e7183c306851680e306dc307807084d3092c2e241df875a05f672a81791c6a0d5470f81df052e09a40be91391c55096e2ee86a082fb0eb472a81791c6a0d5470f81b90686393c12d8c8902f9077e1d68e5502f238d41aa8e1f04d238ac0058e0d035a385c18781fb07e2377c14f8e630bf609cc0ef43f184d238ac0058e0d1c2e07ec0bc8e35075a395418781ad00b609cc0ee43b1837202b412d824c84d30eb472a81791c6a0ec449f884d06aa387c1408e171c82002c70681fd04d10ec642c8e41075a39540bc8e3523160d5470f43ad875a002c70683b11c56083c72043b187620eb60058e0d035a0eb470b829505460a8470f8e631bbe219c4348939109e09a21d6c3ad1c3e002c7068269100e212c6ef893d054e21ea1d6c1791c6a0a7473185fb232e09ce8d1885682f3002c70681ad1c8205e4715820f088e212c49e885704e6385c1d68e5507e2387c14d919d1bbd0fc61d68e5504e6385c223884b127a39040058e0d02f238ac107885b100e46021d6c2731c2e111c425893d10ca215c720800b1c1a05e4715820f035a0c248c281df03ba387c2ce917e85cb0124014427384e63954223884b127a21940058e0d035a0a5415182a1232a387a139c447109624f4432800b1c1a05e471581ad04e6375c0738ddf054a0a5c7318e1f0c9e0eb2139c1791c5639041c9800b1c1a083c0d6844710962134429893d127e23ac432887311660afc36b88971c3e23346ef82a51cc643fc32783450dba091c7278e5f1cce000c3bc87b31cca09cc172845f09120fc46f348cd888e212c49e88651bfa23340b98e4e912f05e40dd829921fe224e32c80ad04be0932405c3090bf6463a223ce41001638340bc8e2b041e09a21f8c8991cb105e60bc82831c3e0fc40058e0d05120a3c4058e1687e305e41d8ce41001638340fe82891c2d0eae44b884e84cf14d428b41c58a7205920bcce551c8205e40fc81c51c9e09a4425893d10ae0d141f841c58016383472a8179038a397c2e7823f03f20eac425893d10ca099c730800b1c1a06b4140828b1c3e377c32591a6875b0284123426782f207e40058e0d1caa071472f85cf0756213c49c8823047e099c1408e1f075a375c01b80a11cce1c0c3d9917b0d450eb60bc81f90016383472a81c51cbe173c1d5885311d6) (q (ReplayFast.packedGroup 6 0x13ba945c6a30ce23d92944c3ff0a2d4a1e1e78414a50b19c487044ef8e9e13ba941c13121ef148c2bb815323e243da940c523220a206640c88f88d1318f43bf46278fea15d43a4836d0c4e1eec3449260a4ff0104048527d86b2225a90bc7c116d519f6344867d0f791f062b784d50252485a33ec67d23711a2634487510f8149ee1fe8516a4f31f0c3c688030f4a18f493bc72d0f0949d63c28613083549ce2138516a4e3159425f858ea4df1aa43558b6907fa12ec25585490b1d164e29a87fd098a164a464c94b11ee232246ac51d09a622f446a841b09c6184c936c72d081d22ee1fa846d082a22ec462526b8bc6191257ac51d0832106c1f984fb07ea0f3c3e28b6916ce1aa425c8af4a4d32d9c35186711e95499e2bb8582a4cb47bc0a9526390b60e7a930c7970f2a171292fc93b117949768f8814aa4b7211449d88a10735443e362910ea38b1fa43c991c4a4b325442bd894f0f8d21fe49c887ea4af25444a791faa4ab1d9c3a48782a3f71e448fd525396de0aec2be8b65099a14840408619083203cc37283f3019e1aa425952518ece1e1a927c749081d263e296898ea49b02e4238524b919622e2887c0e3221d139626984e4a493020471852478a9a145a922c3f5083147de29591f6a48706d417b52418f0e181428b523f8ec61e0a91ec3cf082548ce17b923305f1204600688eb1021263e3a9898ea47717742e2523983f63cfa91bc2211c2148d6269810709cd48ce02781d8a46322a441b4155813602640aa8e30906347bc41848cb92a2232a917c7490f7548b60218090a457180436a522981360264712815580fa0204548414b82aa13dc0a552278f06103c28687650ec217742a986570b894896260848ea44747bc45051f789aa47da275c4d509d50fc626a83f0a44323e445383a0925324ac494521f8a1214543c146278eca189c3bf521d8fce1d8c3ef51f78e8e47da90dc89d073d263e26a856d131d05a67f0822102d147a689c889ea32f15ec8cb412b825647a290cc0cf017203b253bc6670f7d0cae2bb855b0f1a29da194c3290a2a0caa90bc75309dd485622984cea4270d6c1cd52118a661ede09c87b6a41f216c1ce515789aa455a902c4d3079e138a441c951110544de2b79136a3971b248dc51c9815600a246dc95111b614028dcc7690eda17128d9d1b5073d455626a9154a3471354092852d09dd2c1e262852f0b19229e45488a6960b2274420839b029e0d648d14b0391ea0d6c8d94b0182462bfe2ba836d03052bf64ab88cf9256233a57dc07f02a52be63a9856d0f752bd622984aa94ef1f1c8d78582813729dc57a809b16022bde0cf91f894ef026c58081ab15ee472c3fe8b03033e0b5415e8af914ee0cdc79f4af981362c041d6c19f0a62481204dc3ad23962be43fc8b050ab647244768951129e026c583878d033a47ec7328af495f32bdc04d8b0706ea2bf429a8af90a7229dc03f809b160e2bec582878d0a562bfc88288f11276211445e88ef128a250c4768951129e155c28c8af70af613e43e3814d09f6105427091be95f7472c57e852b15fe441447c88a9106e2bec57a87f516062bdc15e83852371479e303864495fb0eb457d8af50ece1e1430991e72396066c53b8afd16061c1c31e8af90132483603f81de95fb479c0cd8a7715f62bd40a08af701362c1c15e90fd11ea23dc49686e50d562bf41c291f495f7479c57b819b15f629da905c07f1bf9482603f8418a3cf479c8fcc141070a064a8f3caf701362c1c57a8377240e29dc19b91e6a397472c0ce91cb06c247e2903c539240b04d43db46338c4e18cc3ca87baa397472c58092038a6247962b4819f0b21472e57b809b160e0dd43c891e5075a103c309857b033629dc2918afb15ea1d9c3c1853523962be447688f100fe254449d894f117a1f1c27d841895f70cdc57d51e581362c1c7b4920314ee0cdc57a838523c9480e1d685390f0614543dbc12302c5130e2b284c30b1918ce31987b70b89480627e814ca3ff01fc0a651fd87e610628fdc57b0eba0de43e351f986fe0eda3dbc67d0f2e1eda2c0c5210b0147de2b684eea3eb038c0cc435786ae0b5c1964885927622128f9c14f23e323c48f7c93b108947b63b287610b8947ae2b491d8a3d3047c0144afb81362c1c1bb91e907360e7c1ac82bd160647ac58287f515f547ae04d8b07075a1e342ad91ab235e472257dc09b160e0eb42ba87c10f761a3c3c58afb235646bc87d51b3a3660e6a8cac377232a46aa42dc85b129d479e3c891e6a3d3026c58383ad113a22944a888f7129e23d48d5853d2391479e291809b160e0eb409891ab129e254444e884111da0e6c0a791c906b2041c2aa8182a3cb064c7bf814106ee2bd204dc3ad0ec6026c57b87f10f0614248f1c19d23c30e0c0c951df8f361e642e251dd8bba19128edc4d50ad613ba8ecc4d509dd13ae1ee84eaa39315dc882858315fe146429184d50ade47228ebcf5f072a3d0a8eac4d509d5474e2ba836d0f75474647b88f4a39329dc4c7c12509dd026e3b183ad01361f9c3f687ef160a2c0c580855b057a15dc2c288f511f223dc45488a5125a20dc8e4898f0fca1aa437286130f0a46e628485390a6a29dc57c807f01e626460678198931f026c3f38b050fda2c0c15e87ef160215dc2ad858511ea23dc45291c911f222a441b88ef128a) (ReplayFast.packedGroup 6 0x139431288ef24cd4abe09d8028a55b1e343e352ab8ce21b8a954c38b11254a9e2848190a54b14d43219175a2ea110a951cb6716e22dbc35186711c014a2e5b38b6f25162dc2950c755253f184c3c2529d85b6041294dc8e70c394a662f583eca52f033c94ac3f5093d4a4e29885690b1d4a0e225849aa4f3173c8795271a4ce4464273526982760412929c371033148a627886b905fd0d3e1a7889a91c72044471417982f2002c17b52258bc20fb26ebcdd7029948760f38330a42b19c43705211900a20e28ddc15323de23c416c51a7889612628c3c613048545d62888784a2c30dc4195513f88a612b2897c3dd220544ae23a8552a21f1aac24c51038c8611020e7c1d1039e45a2805c48d023e115c0144479879a2d9423c841509220fd471ac45316d1387e3b387849c1b0ff421e495186724a0a23ccb65079a011c2f3841507da0fcc1fa8479095a2da24a2c3f309f60fd43e28b69127f1aa4258493d8086011c276493b80ce145a49cc7c90f8a0dc43ae819902822d4a495c13d0051248e2b583dd09d6123c24685e508aa1a7a490c79f24f11d2e39e874a923b15dc88146338fea18ca489c5d722e9243e0db91609203155c70f41c38bb6070a412c5c9104923f60d791a691f7174c8c348f7840a44aa475c20d225d161e0d6913e83bb06bc0ee42d98aee161a0d9c1b305b107860d781e083cb06bc0f242478362091a1ebc3c107ad0f661e083d887b70f041ed41c1835a070224dc5790935139e26984e689c7134c27145858aee16123e3c57b0f8d1f262bd87c88f8b15ec3e2449f8af2127a24cc579093112762bc849c837f06b40df48dd91ee2372409c8f7102520d647b8834907b24e441e488b9272222a470c93f11c1202649f8808915b24fc456483b927e20ea426c93f1099231e49f8912918b24ac4634833925620ca280c93b0a01218e49d8862916f251445b48c1928a231244dc951118122464a8889087f7226c1fd48e99136248a473c89b121d22d644d88b4903f23ac40f488d9242223241fc921107d169649e85a4900b24f440248e5927a2472415c93d1055169647d85a491c724042d248e191fa16922a2c8e70a89237e472854491bb23a42a248c191c2151245bc8e30a89140646e85009027237c2804451918211421fdc8b707f50036409800c9bc717e40f1c1af03c516062bb858089d714a42b584ea929f066c4a1c13503251f2e2bd87ca926312f488748f583524842223c4d5088d23563068930913300f444c48678362219a1f4c3c707d10fbe1e383ee8e571364395410589b604120ecc1b503b107de0db81f689e3135427844ed89aa13b222ec3cb08b90fae1e383ea87db0f1c1f6440987921022126c1b90499234e0bc8e3485c306ec17048bd8a5e49c2454c19d1cc9224e3c9921c906f06e444944df8052464c099816082ab137c2b481550d7f067c89441558ad2026c5b782d505761afc547809b00fa14c40aa858d1c6240cc21c833925261e1a35fc09b16de2a3c15d807d05aa1afc04c8df10b1638aa35fc7f716e2026c5b782bb05aa14c435f927124d11afe04d8b6f151e0aec03e82d50a6226fc2c586bf16a620dc9468b6b0ece38ac6ad88a90ef2109c21990550a2e41242708143245a3bfa454c785209e1d3410b91bb1f6120de04d82bb205d1afe15d86bb867240ba30bc5350c7a1e12277c79b0f321afc35d91c7081d137e547809b00fa2db429185770c2e0ce45a988f5251a2dac2ab910511da23bc47888f912a2251449d88a911a6250c45e883709de2d9404c84df11aa399c1e78b67028212e45b483f50832087410580f302aa386c067858385120662277ca8f06722d4c3b385350c7a13bc3c344df929e1fb45b987f516e21e3404d858315ea087410b84df0e021c347178df11c0e1e848a38e271c5205bc2708de289bf137c706458389a6253c3c6809b09c6139c3d283cf020e0d645b3857315ea061c10e80b901e913be5b68a8f0a4615dc3fa8b710ab6160c47c88a9106e23bc4a2894311a61fb45b9878d06722d4c3b385350c7a13bc3c28b6b0e5a134c27187a314ee2a3c19c8b5300fa03b4800c0cf1f4f05041c2819894ef199c1e680b908d248945b348f5951e026c30b833916a61d9c03e8b6d16de0b5487e82bb11ea23e447b88a9125a20dc0798fa70a6a29dc3c38e310872415a7d3cb6d151e2dbc87e88f9115220dc478893b117a23d447b892d01360aec16a807d013238ac9299215099929de5b78767137e270c29a8845100615d43a4836d0f0a184c31686370dce498453b4845819e1e261c481410331185e547809b00fa2db429185772452185c72580990a6a18f43c387890ece2d4c098928102a62dac422874712762dc4478855b0b05185e5b692290dae2a3c04d807d0a4615dc3fa87ed16e22dcc2ad858311de23c447c8945127622a44a188bd108a20dc0a9812d09fa13fc098832b16a60dc43b381990662033c7d38b6501321064720841501da185c3808e45102e0a5c70e4fa78ece0dc4198832d0fea2dc43f68b7316da156c29a863d24f21e1404d82eb052e0d148058fa70516084c8005229951e026c03e852316de0b5487e82bb11e248a48178e251aa224ec29a8425108a054c09681310a2e4a4e3b38b528c6715d43a4836d0c66103a948c3711cc54a3e5b5928d8a5613be2b784d50252)))) (q (q (ReplayFast.packedGroup 6 0x5544df89c3100614d432187630f0a1cb427384e3020e0f343a6862708860234045927d030e030c01484db0276145a313c9bf13860ffc8ef8626a577011c020848ea5730e1490e52b38ed60b74395529d8a821f1293bc5672575489e32485c90c3e19dc90bc8c7120d44fe0218092a1ff106c87f84e29c6b04f494e492381864afa23cc19f08f112564df89c30c6511e65b6849516ca2a3c03f89230aea148c0ef847916ce15642c088ef11e2189492f91ef128a38d45b5852b23ee1d1c08391d5029a0f34805c4fd082938d62ba83cf257213924a2c041019a00640494479928a2dac547849516ca01fc5b681df124615d429189bf13860b6429591f70e8e23c447c816d23aa497c918921708f125165b6849516ca2a3c03f89230aea148c0aa89bf1386155c2c088f124be2514281900b0c2618bc31c841924c20fd471a8552a0172a3c5b6849516ca01fc2ab8581128a142447c923103be248c2ba900b019e018407680930172010c023848f030e1ed43d9840e928b12545b28b6d0aae160447c923111e2497c547807f03be248c29189bf1386485c4a2861308320fcc1fa913f16d125164e189bf124612545478b6500fe2db40ef85570b0223e49189217128a402a90bc575019e018407680930172010c023848f091a061c2a887b50f66489a805cb6d0aae12545b2858111da46b448549458a2a1d243c244a9a24212a422e493987fa12b2495c5290f81242e96481988c4f144c1f9850b07fa154c5b484490932126c35580cf258a2dca2fbc36d0f7d125649189bf138614d4313853512462a3c5b6852316de12545b3855924ce485c0aa8b6711da232c29a864311de230480581df011a1374968890b112606645b980cf259a251224acb6d0a6a055432189230aea2a3c29189bf138617dc5b5855724ce23b447788cb0c4a24ac5b98939019e125407183cd16d210f495983f3093d24e647691ad119614d40aa864322222da495989390a8212641f98945887a0f3424a492396da2dc493b8923128a4a3a881c7550ec64b4a805c15500ea440c22283cd07e60ff45b4844b08da039424d494582aa18fc2ad8a8f0a462d9c93388f9246223c492f88ef0c4a1b5c0fc89c1137a402c5b2807f079e1394271841b082a0424085872d0e620fe41fb840f0c3a2514868c905019e201405d80eca0172d9c26e81550c7e156c547852324ce23e491888ef0c4a23b4465853521a201d404692d12016066406780f3056a4b5c21e92cd87e60ff496652d78c7e45a42f385ef0e220a9411d500b8ab6148c80552d5881e1e143f6875525a70cac5b952d18a6a144c28a843d0f0a17ac8b452bd8e5a4af295fc457091949de4918147251d44be2ad900ba4ce242e47691ad259117de295857307ba44bc1f8808d011605b4805414796da2dc42ad8a8f0a46499c47c923111da232c2b981550c7e051c06785f716ca01fc07980ed056a02e448580610126011c246844908a62da47f2c3f50935242e00582428bef055431f855b151e148c93388f9246223bc89c86250ae614d449590d116e601d43c680ed092a0f3453b843d0f46144493b449591de189447691ad02aa138c3968307a3424afa0a3c1550c7e134c2ad8a8f0a46499c477862511e21b5c4de849516ca01fc4a2840f0e5a138c27383d103be148c2bb81f921ba422420681470a0217dc30e89071216213444681c3067a3f44183830d044e0bac7f2494589a6156c93388f111da46b42bb87ed16e61e344a292c9033204b40a085010eba2d4a967c61d11c2241a24ac1550c7e23bc89c862511da46b42ad8a8f0a4607e429a892b16e61e3449c86a9092a4b2438881990cce145493b87a2a1a314d48818445079a144493b84e292472dc45b7892316ce1a8c33890e11006434494752cda5062da2868cb6d16de2d9c338855b151e148c93388ef227205548b084dd16ce2a3c5b2807f079e077c86892cb808e0faa8b0c7630c8614d43c2872d0f1e1e8a491d28f151e248c5b2807f16da2dc42ad852316de499c47c923111e2497c47688cb22c2033c07180f316d20fd424f86dd083145865b68b710ab62a3c291926711da46b496491610a120662964c38b070a4b0e5b992bfa3f62d4a8b0d2c316da2a3c4918b6500fe2dc42ad852324ce23c492f88ed235a4afc5b9878d128a106430987870a2a1d548b08198a5872db4547892316ca01fc0ef857316e2156c291926711f248c40aa88030ec64afc284877d07160664067806101e603b404982b501720114023848d0476154415287e4a57f1d8c5b68a8f12462d9403f81df0ae62dc42ad852324ce23e49188155257e033c03080ed012602e402392c2a57f1d8c5b68a8f12462d9403f81df0ae62dc42ad852324ce23c492f88ef0c4a055495f92c30192024c963c063258b0e2c0cc52c3891a123c22a869f0c7217943c252bf89ba15cc1e68479008e138c0b6817307de1cb42f782fe924715cc95f8b6b07ba248c0b68446a583179434f52bf96da2dc42ad8a8f0a46499c477862502aa190c29a892b10061e1c20785110e5a10f495ec3cd09c524ae29a89bf13861d8c3c2872d09c60f3421e850b07fe1d348e391df08aa154a0a1c1431255163629887fd0b194aee29887f70b194ae6083836d030d4ade8b485e70bd61efa88cd11909c54ad68d79266a5671aac9548b72a563) (q (ReplayFast.packedGroup 6 0x29de4478b6f16e2157c07d8155151e2db493388ed11de23c48d688c10c4a44e492f91ef14ee1cb48b08b65239a184c73091fd8a1212528e6c41b0832138490051618a6a190c7304a778abe139c93e810714ee060a868c9452545398620787850ec6200a53bc57302fe2d9c05c8671121711c42a087a2911f223c5b6856916e203ec547807f16ca22f4351807509ba03ec297858f09762da42c88b6f117a2d9c3388d0102aa1fbc3218b730d563e5c89086d50b4e0ffc2219169009a01440c0488f96e22a3c2af926711de189447691ad00fe2d9403a80fb02aa190c1838495a592064a183c5350a26145422192bd0f0903ee07d8495060d03ee5b880fb251d11e627e815281f7157c5478a7716ca149407d830702aa18fc0cf8b6d24ce11e4477840f0ae61894396920516cd11e618381550c7e157c5478a7716ca149403f80fb0dae11e40fc89c1137a499c47788f111f2103c3129139121648c439681070212042c27183cf16ce12e45b4888f10ed2bd62a8849294ef29dc07d916094ef0c1c23c84c515ea15bc5b58b7116da2a3c29184c116ce156493388f9246223bc89c862511e212f45b481550c8203ec36b81f9138226f429a890b257e1e1c084810b081e01d43b1872d10ee2dcc271878d14ee1e8a57acb71251e14d41838479098a2db4547852309822d9c2ac926711f248c4477913911e212f45b481550c8203ec36b81f9138226f495f890b00ea041c084810b081e21dc396888f817239821fcc047012503ee947830701f61fd45b840fb951e03ec5b2807f08f2162c5b685570a460b6447c923111e2497c4778625060e1bdc36b815503f227044de888f0a9215cc5b384c7079e139420d841509c6042408583f307f20fdc39884b321a21872447ca8f01f62d9403f84790b162db42ab852305b223c48f7925f11de189447691ad0aee0c1c36b815503f21fb45b9878d15ea4734272814d02960f4427f81310f8a0cf42fa929b111d473623c858b151e2db429182d911e2497c2bb80fb16ca0c1c47691ad00fe1fb45b9878d15ea155c477862511821b5c0aa81f9138226f4084810b239a2da425c8b67079e105427183f907ee1cc430e8905100a02ec2279100a39b2a3c0858109020e03ec5b2807f08f2162c5b685570a460b6447c923111e2497c4779139060e1b5c0aa81f9138226f41fa8877082a02e42708e61a4fa061a07dc3070fea03ea4e1c76f07121f9207dc0fb08f20c1c2c58b6d151e148c16c88ed235a1fb43b392c281f72dc423c830709822d9c25e8b690896162c5b6855709a62a3c29182d911f248c447791390c4a23b446585770e0e1b5c0aa81f9138226f429a87ed16e61e143c6872d1136139c27187a301f600f41e6846910ee01d42218513259a44bc4c8487781da03d406980d1057e204443b4307833e0c1a4dfc6430c720fb2485ca8f0a3e398493684e68c4f0184049406980d24732183c479151e2db42918627060e1334267845323fa26fc284852b16d6155c93388ed235a038c48549bf8aea05544df89c30e92103c3c1862f0c7214349308552a3fb11e418384cd151e2d9403f84cf08a6189c2ba8b6d0a461f9c16c8b7311da23c48d6925f0e92038c8fe85030a0a14242a984b303321e2c35483710f9147f691a91fb16a61d9c0a087850a2e184c8fe52358a1e242a183c3070c4e45860aa8643249d440e3969234860f2db4547852305b223b48d6862702aa1f9c3a4830716e5189e5b7847916e2189c2658b670d46133c338916124ea038c7358439086e2db454785230f0e14549299102a4eb14d403a8b6d0ab64afc947516196e22dbc3138b670ce211e42678b6d151e148c2ad926711de44e40aa91611005189e5b68a8f0a4611e45b8855b24ce23b48d685730c4e133422980e324ea4b1c28185050a12154c25981990f161aa41b887db0f922dca963d28f151e2d9403f8b6d0a46156c93388f123de497c4778625258e139c0a6872d09fa4b4c20752c796da156c5478b6500fe148c93388f124be23e491880e311de44e447691ad020e4b5c96c86130836106427083f309f649f425981870d524b1c5b9878d0f894b663c3850d25b14b5e547807f16da148c0aa89bf1386325496c86130c5e106c20c84e107e64b5c73652d9937e270c3c3840f0a221d9496bd11f238d49d623c8b710c4e133407184530ae6200c9468b6b24ea140c28485530fa2066293ac76316da156c5478b6500fe148c93388f123de497c477862524ea139c0a6872d09fa1e14969c613083149d654781070ec62db42ad8b6500fe15cc291926711f248c4478925f11de44e496992c7030e49f439684e124e94b1e5478b6500fe02e402080ed0126033c96352d3951e041c03f857316da148c2ad926711e2497c0aa89bf13864b4c309862f0c721de420d91df09c2324c2a952d38ec62db42ad8573151e148c93388f9246223bc89c8155137e270c3c2872d24fa061c05c80c3019203b407a80cf056a09040f4838b0d2a00a2313c62716d614a409483f0a5a34b14221462796e22dbc3138479096a2da45b68a8f0a46156c93388ed235a055429a86430f0e1d543b18b730f1a1aac3e252c58a221e1a95fd2bf151e148c93388ef0c4a0554321840f257a110a95fc4790a22108c3c346278ae62db4547852316e2156c93388ef2272189447688cb16de) (ReplayFast.packedGroup 6 0x4e7e9cf8e06a76737fc79281ff1e314ec60218096a75f0bfc9d6c10105c14eae10081c0a75308041038faca74f17a40ec53a5a282122a80bc34b202d4e8e91888f8a74306d40dc8fa8a73f08347cd539d8ac6149c2c8539b833a06129ccc55924cd037e06f80d900514e5e0748ec8a72b131c9c9c717094e1c3a9c8c1b7036a08f29c7c56f23a94cde99b88eea71b156c933538b8a8212629c4c0e91dc14e1e0f58610a70b116c014538389624e06289819887e314a41f8537f8cae11729bec52908894dee0828028a6f346e43f151cba3be1f863ef91cb0fc14dde30f937591ce21529b9c79126454dc679e8f4106963caa9b7c5090a26110a9b6c5cf21e64dae8a681e0a6d31d7419552718aae49c218bc75d062d4d8e0ce9362a6cf4b7c1eb53638aea4d8a9b2c13b03254d8e1b38182a6c315c434d87bca6bf207c486535d894e132a9adc44b09394d662a887e0a55f04fc957510f88960fd488753578fe629dc2c8850923c129de2a5838314ee0e0c3ef53558ce21e3c3d3535381c606529a8c45d0aa54d3e126829f269b1e6c3f2534ba282208a9a4c69104ed4d1e0289168a68b01fc87b5343910a25548fd53418aba139a99fc4350846145a302c6050c06145a99ec6d505594cee2ab84e6a673146c28f851d158d4cde4608470a66b12d424653338362070a1d5c1c106bb0eac1ae53318eba4c8e9919266a65f47cc87d532d8262053a995c3cf09c939be29785909bb739bc6ed80eb1d7d4ca620785110e9a1114987843ca64f246c33b5325a2de091a991d25911d913be3b187df09de1f8a990c01101254c7e03e80f2a63b02c4014531b8c260ad437353198d52114c03bc0e309650036481807700194c5e0718b8ea62b19c423853138c86133a8cdc65923351fee3fd83630e920ed4988c67b0dfe103a987c04722d14c361e58552a617239c0065309a3a24412983c08101e54c1647c9303a46203ca980c7ff23614bfe3179260a5fb0e0444952fb86b21e9297cc60123bd4bde28a8198a5eb07c401452f38c02177c2e252e586c24b9231dc1e7047518c6318863b0b894bc60f48238a5df1794976c6530b8948fe3f8923ea5d705040cc82a506614ba63218786a5cf067407d52e5858e0ed2971c07d12a14b8624592df916a215296ec07d0ab62542366c63f081d1b1e36686c70b894b6e2f383eca5b303640c852d78f1e226a96ac75d0a022552969c45709254b368e89266a59304dc04a52c7937a061a961c51108894afe0f3823ea57b0ff425552a38a8211c2950c94b253747442c24087810e04dc0e2528f8896226a945c04d07d549f628a8162a4eb0fd48d3526f8c7e1e1a936c5570a360f3c95852538332493e06b80dd005148d62b98182a40314e464451fd95ea1efa8b0c7ed225f1d8c3c34b698fce1e4c5a9c7630fb903ee5b480fb026a14e45a98162a22f1d7495646398c721712868c6d30965375e22984b296e717bc8b44b718266058a5b7c8cf11e52db609a816696d7048c0af44df826e137a5b4c19b01f52d9e1fe84ca8d9f1b3c364874496cb194c3504b53824603ea547c0650475055628884b2828f0e240c940fb828e055407d8a8f0a4621ec5b649c1919e255c3e5415581f6051c43d8154892b0f3c2ae911709c905569468b6b02aa14245b6855724ce23b48d680fb092905565b68a8f0aae499c47891ef24be23bc312814702aa2d9403f87491382139c0a691cd0262184c70f8b529383051c07d810715fd05565b6855724ce23b48d6814702aa1d24321840f23421f9c96149bd809a0fb2409c57b02621d7440989590f89051e5b880fb151e051c28c84f309ea147c292852316d62d945b6856f117a44d42c9859116ce12ec5b787ef16d22dcc22586ab0f1a24e624c8afd0f8921de06f8190908702ac0664147828e4a3a183c5690309051e42180fb128e2dc4421893916ca0c1c6eb86d70abe03ec0aa81f9151e27044de8b6d24ce23bc47c86252462138c27383d3079e041c0848b670ae6051c0c084b9017221dc5b44939860e375c2af80fb151e164c5b6926711de23e431291392462139c0838109021649f449c4dd78abe03ec0aa872d0c7e103c3fe8b6d24ce23b48d691fd081e1ff45b692d50f0a0dc453bc5150325251e2b4912892731b5c07d815503f227044de818302fe152405c887701da2da406788d9897a24e2183c0fb151e01d403f8b650b262db40aa86410abe499c477862501f60c1c8978192911f375c273484396e229dc07d85690a6216443f78b730f1a223c2af8a8f1086251c08384e711a223648d6880f029a04b427f819306e21f1a4a3c0fb0306060493e80b91282252c8d6883523f603b45a988bf819e211e0a081909087223c53b8569128e2d945b880fb0a6216443f78b730f1a15ec2c7855f151e1cb48688843025a13f427f813103262d4c1b887670f8e1e144aa861324be1062421c53109a605344208843108e189445f84e5079e2d9c25b8b6907ea236c9508418a1a303ec08384e10302434423f80c91bf6024c09f80610321251e5b880fb0a6216443f78b730f1a15ec2c78b6f0abe134c0aa81f90816190c45e84bb24de2d9c35192a3251619c421684251a023e447cb8f830b9a448436a85f30eca182c31087850a2e3c9c482872d025a05048be87a316a607844a3830d00be1402730d25f0829))) (q (ReplayFast.packedGroup 6 0x196434e55118b621a729cbce03272e3d42596c07f00fa2cb2a87c0610121543613886a2aa1717b41319446aa130c6c170550784ca1a8aa82c25129f50c7e2f5804d22d10c7618f831d0a2d540e3b787e2aa0309ac35154ff8bca179c27854fd8b5616e434e54fb815a0332a7cc6eb0555534e2b7915729a553de20284b2a9eb15bc2a954f381c200a2a78c70f0d8a131a547ca8f048553be34085c4951f2a3c04954ed8702398a97ac2b125ea0aba31dc1c90c750ee616583b8a94f12f4a53522986da48a2a75c36103054f960c9819501564f92a74c9f513ee00a25b3c44316ce1102a73c36901f553960d38b6aa9c314dca7054e38bce4d1aa70c04107660cc4a6fc22b29bb019404a5119879e446493354db895e12cc1fe84cea9b31794a6bd3d1269a1a72a6ac55322421b4c22e54d38d7213c2a68c1b505e948a62ba81290ea648a2a60d28b29820faa8f4d1e90739533e15b809aa997532c82e54cda0c23d3c2c59054a9973d2c2c59050a98f531c7b254c9a9923dca951c53d2545532685b858b2149531e846858b210d13b62b4852709d9531623490489ebf3d7c7ae83451e5d530e06383692983049c0bf533d8b6e06e42de933ca0d703040c25015839208e2803d007202a41ac1a59096a00f53048088343200d53061aa834520cd52fe1e484d70a2d4d4601084db26a1073e0e78242a97b0a3414487e4a93b4eec29692992939137e28484dea977420c84684691d3952e61418281066152de0998104a96b140c2878162a4fb141c93e54b383ea07daa58c45b016d52be0dd81b7065d40fe81b903f09c23bf2a56c5e122d152ae0308041012952a68119071069642aaa53c6c525792bf635587cb15fa4d6aa52c2ff05ea1c8c17054a381b64452a50c2b90135527e09b808902c15276092915485cb0db457f811d05ca0612a4dc1290305526629784bb0b1d51962b4852702524762995c55d26554f9609f80ff00514dde1099376a6ab15849aa534f81624d3a24ac51d09294eae32c946483eb06dc0fa4451842e4f921fdc5cf27550f161e2845087870f0c1fd548986c65222a2dc5eb28b5248e3c691aa81b3116c06c41c38ae6248a0a3c141028d06b60d681c291f700e447d52b18a36155c9585459835251629abc1a526ad4e2e355938b0f914e1625884af080a4e12a4bc19b030552562c088f3095324a437340b38aa602cc2544c8983363222a49c3c7292315bc276c12909d9523e26b83c90a7252363b18516a7871e449e1548b86b64d528ebd1d7071e0e4479f54898ff2521e3a4867aa90b148c28f8a58a90715d40c25481817205faa3fc52b271d51f62b980cb09254eee2b793baa8f71e742a954798a7248fa86dc12302fd436686c904f0db6436aa38c23103b1384e2ab932291ef384ca3888f71f46084470c547785a60ef29ddc52d277551d63c983cb09ae15d42a948c5918a23caa39c3c7079615c43478492a8e3384c7168fb303fe3f82a37c233246551b61199448a8d714ac27654698a72135c1e487670272145aa33c1410661519612986a0a8c7281c1e78a0ca8c3293451a83cf14c1517e0e482f68fbb4f4434e86550fb9517625e8e0ca8b713a41f746398c5e18e232dc6010cb61712a2cc5690a65515e8d791faa8ab1e443e35453801e00640664917809a179c48b54518d821af42e2544f8cca1712a26c03f21e523ae0d788eaa8974dd430e53a780964e9a8d2d1a5021951262f1944780960762a22d18327d120364068854a887178c11a804503b150be117942ea82f092c12481f5282e07daa20c249005150fe30581f6a87b112c3c693c2a45b056c916543b887202520fac5b503ea00a2a1cc065012150de30381f6a86b019403082aca5eb092497a543386360beaa18c8672306122a40bc5d3102d50be303942d80ca07daa15c64b048d50a608c8e34a64b193c99254278c9219daa12c0430129508e36e82bea8434534a01541f8376079c0f493ad0b7e00a2a0ec1eb04750d3e1a6834ea83714845f654198bb21c743995417803e1712a0ac05927f9504e184916ca823028c123540f80b2078aa06c7490f7d502e242935ca813193c12353778b9e1b742fa93770381501e36e94058bea187aa01c05b27f950060328028a7ff016c0f053fd8bf607829fdc6d727a14fe634385c4a7ef44cc8ac8866a7eb102c26353f380b617e40f053f18b0a0b6429d84f309354fbe27a82d8a7db1d7428d832aa7d7239c43053e9806e06fa9f3d183048d14ce2998590862b14e43c34313862a13fc18953e58426086471253e385ee13a417a53e1806243ca9efc5d527b6450c33b53dd8bea173c9bb93db806e43ca9ecc42d0d714f5e2ca859d0ced4f560508246a7a7069c0bf43bb831e06241dd53d18ca61a729d8c06302ae4ec29e7c52b0ada1d1c8ea40d981b202da9e6c4330bc2011c1f751758a6a45d29e5c5dd0bca1dfa9e4c52127194f1e29082d8a78b15cc0658186a7871aac9e087c509ea13ec9338b6f09314f064ab8959119e474424c84f324cd2706355910f0eba27029dfc0470bc210cc1f653bd8cb217a412c86a09f273e5c7a686df1f254eee09284eca7734ee47de8fa30412383a9dcd3b903fa085470c53b99c8607fc7f553b7925223ca9dac56d0ae245a29cfc5e70bd619ea709ce130426081c10f8e049c274e7c10c82011c25) (q (ReplayFast.packedGroup 6 0x599603881f700de145aa9ac85309c254d2a10d42121e5598e25984c8acc300640088094acbf0964a21565d9ea23b240738e7eacb700640088090acb31754245884b22de192c47e56578db6509ab2ac94f2a1d58e6b1c8112822303f408856538e3a06cab28c5d9007643cab27c01104920762a07c305281d59360fe90f2ac972184437964983c200141235647866e484a996c33726592bee2928afaac8b14dc49a8029011210fa9a9c37f26a5590e0a091f4ac83117c26e83cf298237eab1fc127018e061a964c1632592057ab1ec385129d58ee1369448ac7357141ed491389c21c74489563781fa0432b1ac1ff04223f8ab19d62d16ce133ab18ce5308224282b17c3ff088558b629a8531099d58ae42681ac88b3116425956298dba1b7c876562788d24f7ab0dc6ab09394cde2b0844b0ce24cdc2c253a3a74603c278cd61b1e31503e8be8821281e167c0d951e1834204d48f05625a0ae1b7486e53e582da4f92a75c5cd11d60f5c456885889ef13dc27e8418a8270674a094843826a4f4ca7283610246064402092351085504e2b7812929d52246101941286af23b44488356ac4713fc92c449d919646b424e56218a721e0ab0fc21327b558767d58fbd040e3e7278ccf111e26087478c561bac36084c1078f62ac373d2410b8f3eac331d7418c5617858a51443875211a422043a94ec36b290d383625a8e0c8933249449688cb23a2161416c853b09e61262947c5790ab24a3a24ec49f093a13ec94e5615833e064ab09c02d0b9211a4b08c41107ad583e1bb920f1245484e1b99212ac1b14c43f78590a4430af49108584ac171e4c3f386d316a5038607094f6ac1304e4b03c767295d58162b9869b06de1efaab7d1df2add580e31b862d23bd4c1e15b9306ac03156c2c2533b8a364ceaae1c51b2b854cae28e932aa93f14dca4f5417836e505a8e6c5252399507e080941e89df1fb427750ff8a3a43fa447c51f111d522e2b0948aa9db1d8c3f894ec82ab05543f155ff8132077aafec7e923a51d1e22a866489d71d1c27552c58c86110a862c5052589430686290c30db24302abbd57711f157ee290851b184157e636884b2a3e747cc16c5259a4b22272a4ac619292957de0f58240abeb0f2c1e38492abe71e343d34ed39ce203ac76948578e5a215aaf8c335073d4e2e3e584fb271557be3968900abdb47449c654f788a653daaf3c07d2bcd24868d88535124157ae29591daa5374a6c4ac55e981062542af3c33902a55796291938cabc71ffc1da51b5a36a0b62af0d0830822422aaeec08f0c825772aedc4db05c14ade02692b68c6b18d4aed55df8096554aaeec53726de0592aedc6290b89576602983eeabaf115c05b55d58d3609f2ae9c69b12d11a0e34187410b8a1d44341530d89ae4c32ae8c55b0f4d573e249848f08a61332a68c1bb29a15736044911cab97114c25755c98d361efaae3c78f0ab64e3446687a6ab8b20fc45855c38aae138aae0c4db09b20b82ab4c4532ad212caadfc2bd16bd56f61ac8186a37701fc8dd55bb8a2201caadcc107256156de45689069c6b047471a55b580fe03caad2c551092213042a895a5030d56ce1b6875302524b1c33d4e619cc2160272fce5f1f9607fc7fa55b183b61aa415655af86963cdaad6c5e722d156ae01895a98baa43caad1d5a31ed1569e2ea81c0ab4b124ca2dc05128b5568e7a883951ef156864748860ab3f0fd49e388ed1196469a966d2cd11491a0e95986830f7d56768da9104ab3721348795599837606dc19955978526270aacad3b70dc9564e1029414ab230e3c1c98f40ab1f3e3c3eb8f7aab1b475c7b5558b86de41aaac4c3f50829561e03581f6a3ab179c2f291d4ab0b1e3444d53d382460d849e951a980da46a2ac1c0610051560623f928aaaff1694497557da9422e92abdc04129f555e63388ba6aaef229c1ce5575857a0e72ab9c5db091555c687a845caadf46f44e1556d83ce1dbc1c38330aad70adc1d055698a16154aab3c55f237d47a61ad878f23d21e92ab2d1b52719558e25b858e9cc3398447855618ae6032c0c2555f91d22152aaec4a30a2d49d6362870e95932b7493a8ac8aab70ae41d055598392090a33ec7930cf9548e1b69522aaaf3a4c71880e51da9555615b8b46aaa7095ca7d52fba2724beaaa8c5e707d1493613b82750cce4932331c66308b9553e083818690cb033c43251eb8a4e47aa49ac3c91269242e46091391215553641780f2878707841e18860aa97072407d55498bce177421e5547857a30daaa2c2bd1699550e450839e9cc71dbc1c38e62aa8320cc079553f8182050aa9ec3692a4518ee160863aa38b0b048e2553b907e0432a9cc6eb055954de15e8b9e8cfb0db42ba867ca38b079c80a47e98a96061a33ec7e90cfa4712203c4070c2154d68af83d8aa671534259553184e607daa88c5a72a214cf60db933ca8f716fc2dd83cb28f554be25986f7095954b6118950aaa570a5411d552981022a0a0e7c42d0856073a5b9c05316e5549e1f583e90d72011c2f0824291bf140446f5525820e548e0e482feaa4307249d7d3af05ed547e2d485ab0f394b1e2b784f122ae53fc963551d86c20ef2a8dc659049911ce0da81b904e911be237853b08e554660e48274895312a44a4522588564892a8bc2c70765545601f85db07b2457c42990f2aa27) (ReplayFast.packedGroup 6 0x2b3ab70c12929a55716ae28114adbf102c04950f58d461a842ba879721e957c615b95f0adbb1d9c90e5223a4460e5ab6dd49d07d54b4629a92d0adb314d43b392e8adaf4b7c0d6407b8a520262006c07b00195a0e89f809300820602af5c07f01d956ce9578516aacb1e443e45359ad06441268fc35b2aca0e725f2cd511a9e0c1468f4be39aa61e846af4af9833604d407181908ea71e5495944f18aea1d4c09484f106da2be4ad9867b09121fa2097c057025e05320aad35902a92f763a795ea97b7190cb6b4bcf8ec6467a5e1c2b701e515b62b68552976b102c1e78e7d25163e025b4c6050c892ab69d1858493ef033c073819906e20e72367c6cf16d127d655687630f4b2ab428a87a517c627d44fb8bb517ba067c0c88aff024e04749274bb597ca2ab43aa87a517c615fc5da8bcf06ea1e443e3895923a244149e38bdb09d62f0a5e7cbcf0ab2161447691ad0afe2ed455687550f220dd43e3569f80fe03d2aacc19b1601549609a96cf051e253a97fc3cf20912ab65568b5f8336481a58ac121022e493a556d69f17ba1e945f1857f176a2ab41b6928d0e922f6cb6c88ed11e223e48d691ef114e556419d8b15233e2f0c03f92a917ca148c1ba879109f22d7ca92814ca3a71d241b6867b23a6563497f840eadb35a7c8828bdcaab35a7c5ee928d17b61e945f1857f176a2ab4b6c87e717ca441447691ad0aae0dd43c8839f09f22d7c15a82b725024d1458a80751786190caac56d98f4a2f8c3a4836d0afe2ed44fa89f70cf6474c3c987950f2e2f941ba839f16be0ad415b9107162a07acb48569f8f4a2f8c3a487a517c61fdc2988782aad704a48aa55438a62163c32184c88d971b2c264549f8bca1a7232ec65d08b945768f795428f4b15fc5da835b293e5b641ba8be52d0e067c5568bdd0ab6148c93388f9114e1e9458a833b2ad51e96a4f857f176a5b640cf8bdd0ab60d6c3c7837517ca5a1c556852324ce23bc89c87a70cce1e9439688f92462229c47891ef24be45741d08b5f056a5a7a8aec72d06e215fc5da8393251a1d8c5ed919f178601fcada91cd019e184c8ae8198adb3527c2bf8bb506b61e3c0cf819b17ba2ab42ad852324ce23bc47c9139114e1e943d3839b073a1cb4333833b056a56fc58a969f86d2072417f816d04fd527ea4f8bdd0ad227d44fb8b5f29860da40c1906b023a4abc9278190a93f4a345ed855f0afe2ed41ad879f13ea27dc2be851b24ce23e4453969f06e206549b2949f249d5a7e2bf8bb5073a56fc1b48f791ed60e2c40154c1906a22922bfc9f713ea0dfc0ce81930afe4abca4fd4c316bd15fe1bf8361033a064c28a812d032a527c2bf8aad01564e6c0bf8573298153a629a927aa9832f745e790fb11e247bc2918107029a01d403f807d17862c5429a919f0c861c6c5b3549f93ea27dc1b0837f2d3d15feb6c96db17b615fc5e7949f17860f3c2be84cf034e3e04b6e94c0a93f048c29b81a7293e5b740bf8b5f0182031c5b894e8adbb0d945af56db834e0d8489b457f834e0d84091923489bf04cc2bf416789be059ab6cc1ab17b947f62b8869b23f95b5e29a8444adab15cc0c256d3837606dc19456118b9a5842b24c5fb0c9e5922b68d17d22de44cc2ce88fc9cbf5b447d0820d1cbd5b460de82191cbd5b3e0cd8190ad9b07849f5861cad97177434e55698ae655a2ad2c38b01c61f942a893810965446e06595a4811f023c88d56c9826604642bf56c7a49e0a6c9b256c5a91e287292ed25d24cd5b0e3a486cca6370d8c3fc9489081e0ef4333931aa9c3069ca7056c1a69602fab5fc0372d7b192c05080bf2d771a9c123441388d61b64209542580ca5092b5cc2bb17f95adea6780fa9cef39dc0728df0ad5f1f3c87a96af0aa5452e8a580bead6b04dc49d56b3aae2154ab58c1b703720ab2a6ac7cf29a95abe89084a108b95ab6292932ca24f180c30291272d5714ac1f742678c8a1d9c13356a9a14e428c36c90a4a9c304e43db94e527a6141ca704151867201f40a85479a0fa3f1c0fe8ff286fb0df417052e1807e4b841eb50ff879e43fa18ac3150bbe51e2adbc02f0b96104427083d92b6e1882b53c5d527b55a96355878d25562494b51c8cb235a469c27d87c4ad4319c45cc569f834a15a4b4b569d8a460caab4dc1390659558e2b29562abdb57b44a543b986fe0ee29f2c12706fe4f92b4cc38306c2067453b969783064e6cb4ac12727c90ece1bf819d07654a7634887f525395a4e966839caaff55fc39a5691839218e411d568f84f60bbc13c568d8a621fdc8f2568b8f2259dab44c22f0129591e2ad8523259a591aa2cc7ef28b15a1e1c5894ead0b048c2bf5683893a23b292ac5310fee4952b21c3852c855a06290967f8dce24b4b3ed1d105b159ee3dd840f0f06180c930567986fe253ab3bc337232959d642d91faace71a6c94e5671828255b297bd2f70fc959be408886cab23143c28181648d171a2c2e24e618a420fd4730558d8e9a17742075529a7324a3c47651d7ab1a475cac88f5ca2cf459c47e47e38ec61f8aa7fd4ff09e2476424485291379513e26b84d90a9a153ca2751538bae454a596cb2d2a522b12a08c64b282159b621583e8aa6b175401d95350b0d454e270893322a61ce28c4c4e1231224cab35cf331ed60d0c1aa8f30acd30514b1b4f3386860d2c79956678c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x14d41ba835b237e288c19587c907360e74af987310e5e13ec3ad833b0c921b6c470930d120e15cc30e923d146d26960d58a0b175225ec528934d14ae3e5c527879106ea441447691ad0f8e1d548fd89ed262214d451184f911e247bc9ac833b13494d665d48afb12f54d365288763175225ec0d58a0b0a4651d452a938d2c8e23e44f6923102824c441c48535144606640679307134b5c644d24ba997520eb45284ba99752295c8c5c135291d2ea65d48a55231651a44f6518b878e4eec527851b0356282c1bb936897530f1c9dd8a4f0aae146c2ba947514ae253c986946906e21e2c99889ec835716fc01385c306c206ac52a87490aea22a417093af033a4e6c8c58263175106ae9468a4f035629442ab851b06c21e3c454819d13da379c52b875d268b0de4991531b8ece4c460a094bea6131ebc34e53038a9e145a922c5212489450e32485d50cea450c9f042d583ce0b5235bd3a324cd1ad635a859d0d6d4b4634694eea52323a4437528b8b961044499527181fa54ea937c24f28e1492e32593d4a48711fcb6d523381ce3b8290dc7492635462e3fc83630779457605c827a9ba3039c6e8514d9bde37cc1a58df69f6f4a2cb8281809f330fd41e7844b2b12492c24d4f97878e4f3a7bec7ff26213ce69c684f525593b1e92192329cdf06bc2fd89029cc706d40dd8fb7036a3f1c1a593a097531fe43a4948906c6103cac6946f07792e8635596a297371aac9ac4b93a61225625bfc13116fd2e0eb46831896ff01fc292833716c345740a94a9d857a0ddc4a3921a952306ac07d49d383fa40c23a9c7410ea515963b38a9086330c642b28ba086332dfc4e980fb17062a7418c957d13a22d8404d833b1726148c0a0838905b2066447c807d019e4c0a5bfc9d12e322d824e9c9d111522d824e8cb83153a04c44e989d10aca2e84291928d1736441447788f10c4a47bcb81809b16fe14d43218ba90e5a1d3439f92712b86041c1e68e6301f60cdc18c815300ea110cb1792d10a221714401838b237a4d32731c6430a6a2e849468b9b220a23e4918819d06c248d40bf80b907660ad416980f5171701d45b34b7f8aca2e849468b9b220a23c48f7855717062a740988b7f268a47fc03f8337020e03ec9738361246a05fc5c589452c812ea65d08b9b220a23b48d6919f0ec647ec5d44b83ac7a2d84b83856517424414b43945717510496092852d1911213e1bb95f0863315945d083190ec61fb4948884f220a5c1a427c8f9114e23c48f783190fda1d8c5c185651742148c1cf82b5174a2d8409881531cc6213c04d4e638aca5c0c5d0484f80ea18fc366884f048646c43a695d92bc22dfa5d2c7ed1cc50c665c185651742148c5d48b9316c204c43ae837705b223b447888f9110647bc453831902a60e7c0ed820500ea0ad404d863f04812e4e5d485651742148c16c88f9114e5c64a678375073d2e0e19b833b16c22df6b8c809a96ef0f3c8c54565833e1592548c5310ffa49ba423d14d282915960d580fb0ad244a45d2960d17520dd415e86d7033e47e42b48b612c1a2ea42b2889d073e0cdc9038a9c8acb2e948d689471726067c07188470ac9251e8d688cb0d564e2a45ec52b22a9164e1b094e08acb47ec5b044b7826a5b3a194d207065212dc4a38b7c896f0ca42c98b750aca58340d580fb06520af42c98b750aca2e04298887b0b1e2dfc25b8b770d561e341ad8375241d164e194887b16fe19c436b845f0d462a440d580fb1f123e642c4960d17021e348fc8b55066e5c6a194c1ab0b260ca445e8a9301f615a47379499152a0af443d8a9d2d4a1fbc54f43298b2606ac43d83288f970a4c148819486531b5c45e86a30ad2526473780fb057a2e0c19487cb0ce2532c7be82d505220a0c144828f03f2550c7cb8f391e4e3b1c7c885f527ed1f2e07d8b93298e0af42b48337073e22748d6960d17521aac3ae87ca865315a473780fb06525c743f78ba8ae3b0ddca63d1f916c10ca645e85691cde52645c180fb057a1b5c351867129960b54b068329298e0cdc7b254c796b25a945b1432986e2079c8d094c706520e3c17394c897072e0c3f78b8b01f60af45c6878d0d560d6c907837106ee064c0a08b56a41f483c3e4514da29a4f822c9c1ab0b262a6c8fc89f501f60cdc2b4887b2c1a2e945d3878d2e370d6c8ca571982821d9c95c53298a622c1c262863d2362158c99451ff8a4a47fab8bc3892a055c56067849aae2706dc0da823aae2310e426755ddabba2deab87d70f205e3fa40fd8fbaae1f5c3c7d882031f415c3e0fe820f1fbd5c3657d8b7aa903041ca40570b85965472a37d46f05ed4c463a49311077958460199610a447488c57d57099fd6084c7ec52f98ec61f8c97c87deae0f4a345cd48bb879e22eab82c05107d55c0e29195e78262579a87fc55d21fd47c68f8932cae03194c37786a0adff11fc91256fd8aa61e4c89256fb8bc226f2b7cc149005e02129f5c5f927d55bde2fc820d27d7187c9f59132900b06c4051805710095bd647286b2ade70c148b656f180825952499c03d1265503e07e940eaddf45f44975655851e5952b76c30105c15bae21696db0125479e11691e6add317848abc04d07da455c8b4425b8dfe096ab66c5f92d9923ee270918d11f551c60229470adcf011c96d56e58a221dfa9afc62126be0212b71c46909c2) (q (ReplayFast.packedGroup 6 0x3d5a3d2d28d14b10b3650e898d14d64a34530855706c2276c45489fd25c626cc16683b28d2315cc986449d826a12740d39684893b12742a18313078e284409a96c50f221d741bc93bb141a146c709468fa53647ea24ec313093a51a44f1449d86fe1a3c0d58543093a1a442dd85b513ea47840d0813513fa1b5404786ab099a3e2a348c1392db9127624e868f8ffe0684b854673a63627ca24ec53903560dfca3489f513320aec8f081a1026a2db40cb89fd00ea033c355849d2a9915e614887de877f1a9ca154397866a0adc1cb4313877e0c4c5af89810a8714c426b856923ca5a343f7947a87330cd415c839887a30dd450543bf86260efc8c583d1255226221e8c55b06b61e3c8c58763251a25f488288ef22721e9c33383d1134a26121e8c3c70796522c4b4947d12f10efe18981ab0b7616fc1df879f0f1e156c3ce8b5f131a0dd4986856f0ae625f44bc851b08964e64998932311da25b427d83851196203a1dfc3130b7616fc1df8a7513121e74a3489fb23f625648e885850aaa4c321dfc31303560f1c1df93cf16be25744c6897d0f220dd428d8557220a4cc499188ed12da1d6c3ab91ad2636282c3e48535130a1ab44ba87f5070a42fc1e783d112f2169434789110ce64332261d28d14b50d5e29887fd09850c4e2df83130b7615e43cf879d06b606ac98685550ad215bc2b9948506ae29ac5308a4d2c8e4e344fe88f9263648c429a8a23146a51848db926d029239821abc1ab062616fc2dd85790f3e1e74986856f0ad215cc1ad878f078e0dd41ab8a59148659dc4f9931b0a6a28b41e7838523f205dc849435786ea16fc2dd879f0f3a4c342b78569290a15cc2aa835b0f1e0e341df938d2c8e0cac47688ef11e223e43aa84ff09f61d6c3ab88cb235a44e492f91ef114e1f24505839d0d5a0d5c4af87a513d6248422589e7093603a45274357828223b4465838506ae06642a197148af306ac18985bb0b7e1a443c883750af21e7498685550ad215bc2b9948514d229745249105089623b49989323119627ec27d8887870a203e24d8141132115e61e393cf0d220dd4b4694850af2256c47c91fb101e0b644f98a2d110714d498d480f878e4f3cb46948505b2102cb46888313e515e640781ab2d1a0f1c9e7869106ea221c2bc8a531452441447691ad23f6282c4f38a2f070a1fd486484c728e6032c4e24a5383560dd44418a52949f0fd45274a5386ea1e441e393cf2d1a521416c88ed235a1f1c3ab87c90d5a1abc27c8a0b23f623c492f83f5077e257c03f8a4fa48a054c20a85cd06764b3a441d68d028a005c00f8385012601fc52945798d22221c1e393cf03565a34a428375028a15e400b801f110628b426983f513da27cc52783850126294e72b8e5514a31fd42664a4fad1a020cb8c89aa93db04c496a91fa910f221c40788a7078e4f3cb46948506ea16fc013853526360b844f689f302620cdc996839b073e054cb0c810706b208143a482fd139e07244d549ed86ea1e440d5831313da1e9451bd67d12b11e968fd8a0b0f4927b63fa82d911da46b43e3875523611a4618983c7079229d44f6851f2d1a29ac88288f111f247bc4539231146e29c43fa86910c7a14d4221931b00ea27f4098833702a51a462ba83cb09ae154c51a8575028a005c00f807f0126276c733836f0d22131c88d867a94470dc41b989fd02824c6c0cc8535019e28d49838a22946f0c4c51b837106e627f40a0931b033214d415e80cf2b6a28d251bc313057a0e7c19b833b13fa288eb8c89b294171e4435587c893db0f1c53093cf14e9220e1e38a69279e2962189c763028a005c00f89610626220ca3a89fb262214d404989c71462274603f89a7899a077a470c3891125220e0d588e10f1e157c1ad831312c2220c88288ef11f244e491895670f4e1cb433389d10676269c04d9719137527461ad81ab11c2157c18989610ec6051400b801f138e27449888535012613340ef922100fe28ba4e8d22113e9271e3b189a4934f0cec3b1838b0b7e0da44d397192a41269e4cc8141262206641988535019e0a5c145899f22ba57aa441c763028a005c00f89f3139e4c441b48535012628b4b8c807f13560cec71d43138356238419b89610626591c1ad851f2426227c450913923de559c99684e1020e220c4e749a58fda473a441c3c706d24f148508a430fda4d54532431386e60cdc09889610356238428f84d30af251d453492810aae44148db807511da23c447c8359110647bc45389d1265a0e7c08382b5278a2924225834f0626076c1029015136123864d29203134a23844d3947514b9269e52c94850ec6591c9c689ef11da05049888389119614d4a818a2903321aa494b49a591c21f9c3f687ef14ba296c52c948506b6591c9c689ef11f2229cb8c89a712f70cecaad48e18a56524a0d5c1ab14ae23844b0c7ef240513b63969566835723840d5968d14a906ae47081ab141613b44a091ad124627b43b38531262113b60d58a0b06b613b4527855f2be623842988ba912f60f1c00b801f0ad2258452987fd160e130c5118093146e01fc1e78e5c92c323842b486670ce2271c51b80cb2be913b61e384ed11c32ea44bd81ab141625841df85bb0b7e2944291934d14ae269452a855b271a1e3447688ef11e223e48d6913924be229c49189ed251a293c3b393110f3a) (ReplayFast.packedGroup 6 0x2084425917d03b607f48b681dd0bf6016c6a482a719690bb62a382ed030d3df605c85472a9d3d5e3d083189bc703940758cb5051e34da410c82103fa13547ab41db83fa13540ed8859109a378c7abc5db0baa35046a3891727d232626f1c1db10b22134410d64d007600dc66a8c990b2b05b467841db9a7e0c240fe84d503b620844258f571bc6078c6a285952c9a00fc0188d41279a31da7abc1fd09aa000402c964d24f231dc2ed8d45279a35020edcd3f061207f48b68d3f061207f42cf81db1a7206cc00381dc83b7143428781db06625702799c04109ae136c05595829e5331d40a48cd29d8f335c0a48c789c3317eca0195a10d65384ea07881c9c1b1c342674e0788d236a26fdc1d504f9377e26a94f4978714749024ba9a1a643842348eb296db0e7c42d87c8960f162c2674afd8c924f7a54ec64f282a45641234a7590061de43df4a5783560f1c29a86431c190d761ae848a94ab5bb419e4a538b9217d441292170c3d294637c935c949f00f48a94a4d806653aa524c5252375261601f8984946b15649714a238ffa4ca218ac763062928663ff947693fb175449b48438342210a4fdc92b24511fee2ac87fa9357176c4d549eb84b2466a499c5d71265279e131946c93a709c49d340b5816a198a490d30112411a0e2b8868293a35ac497a42e58aea0b924e2c523265d073e0e795269367135ca3d49ab807e0f6a4d3cf511ed2080c79449a583e60cc24cfc149010926662b9856f22d126162ed9367035925e6026891709124df496d49759f7a08347ce49658bae46220b4c96512ea05a410e821b1c3125d64b28e151fb2087c7f5496592ca25d410282071c8525d64b28e25041a40c24b2c20304160824716495f92ca257cb0e820304163eca4b2c9652e12083c10b8fe092cb3e747cd821d1f45257e0fd820113a52576287855292a33e4c4a886db0dba3e424a8cf4b0db23d22469c491099a0f842494883857e458c8b647cd8da656920aac38b0da6038c0aa95a50f9a4bda3f1d0dd21c21b6487147df866e2a72348c21d042e381a2dac55908964f04b5187c511da13d4933459391f248c4076457f8a6a110a168c2d12bc5150e2ac943c893b01f45e1449989a6146ca9444138f224d121ddc07f1bf50dee1bd8592877306741dc43b786c2545a1d8c98928ea26321c0c79106ea1aac907437da20a23c492f88ef1182155c29083f508960f3c209959e86c70cdc57d4313819e0642181cddf2be50b4e04081de859b53041cf41ab859a271c18982cd03560df424e897105a628642ad854306065c6400b801f01f60d8c29a809313a228021b1c55b21f223c48f7852306c60f1c1e4807500fe4b14500436393c604c4013814d020e07241b494a4860725c400b801f0122267403e895113c6077c5d28883099906ae166849d0a86005c00f83b1012606ac4ba83bb059a1fc41c092e4835706ac24e8017003e0ec404982cd0fe2150c2df8027076e53b41c0956d06c61334170807f13ce4324844830320e10ede00b801f01260b1c1b141ab87620b343f887630b6a16b4284878703561262163c07f00fa267a0d5c543093a0b34169837d07621d8c3f891c30a121e1c0d5921f0e5a005c00f80930c7e13340ef8381058e43f41db83b511de1e3c2ad92fa83571aa400b801f01261fc40d5898912ea15fc31f84cd03be0b1c82b93c901d223b446592948aff16d42d68499a9da19121ddc96501020d8a1d8c2cd0fe21d8c8e182cd0ec614d4a5f87f12602150c1e483c7093a007c00b857f012210fc26584430c2606ac1be82d30d520e043ef854b076226144b282bb09321b921d8c3c7079616ec2da801f263607dc1d88a6f135a4b744fa43b189321b9437082b50cce0ed41dd849307620aa22bfc53525d10df61668763093a150c18980170b7e009c00f8a1113021fc41c187e325d60b841be85350afe4ba4048457f8a6a27cc1e383c90b6a007c2218643135607dc03e8e1b1cae0c3c71c437d8a860b341898a11093a260400b801f012628b403f8363a9da269a169d2a9059b257446982d3093a0b344c489792ba65222166c95d11a60b4c1be83130a861274166852305b223b447991ad125247ec1b185bb0b7e1e743488a4886c70d8c454857f033a486a4aec543093a0c4c166837d0ab6234c169895d11521a3c4f5495d8b7e16ec3cf895c91a70b4c18985bb0b7e281c469895d8f3a1a42469c37d093a0c4c4b881ab0a860b341e38017003e4f3c3a48a0d220a23b447891ad24be47ec4f1931b0a6a024c500807f248a184c1b6840f14a205e2169c37d0ab2127418982d312e243e447691ad0a860b3422f8017003e47ec4f18767263605041c2832d2e3214d416b8091133a131c03e88d285a70df40d583130a861274166855908964f0c169898521f223b48d691fb115215fa169c7ff08be150c16984c7033a3e3a3fdc51b22310b4e24e87ff078e005c1e4801f0a6a18f4221809105a60674a8e43b7931201fc518436386c64a749738f7c86fb0c4c2a1849d059a16fc01385ad14220edc53494890e920d8c3fc895d12be29943fd929d0d9a0df4763495f835616ec2da86d70d561b5426590e292bb1a6c4e743b78a8616fc2dd879f0f3a0c4c508849d03560b341b0930d115206742b989f314861d741bc837f032a0edc06787ff15fa2992407cf6b1e66))) (q (ReplayFast.packedGroup 6 0xbbc11482e319aa059468e832f1a720ea60a48305151906860d085951a7d068669e83a906b606840ed8d052a96267a526c6d72a19267e1d481a103b6341469f804b1a7a00bc69b81b50a9a135c26d850b13a6351c3d080fb1a9635341758d3b1bc61de46a2821d0dbe2c943fe80c1019600a4032806b1a86267ca9784c68753068469f8d3d005e34dc0ed8d050a9e151c1d48d471a760e5407d81c9196a1efc3de82eb1bc61de46a2821d0dbe2c94529899f18ee293458d4a53805e34dc6a286df03b6341402581b509ae135426d850b0a0601940148095018a102c18f843d14a61bdc6a44cb5805e34dc0ed8d05036a2c9c10e82030436351468e8c771e66405465a494588be2dca1d4cd3f03b634144e981a11a7a00bc69b850d0a1e34ec1ca83a905d634e467882271a3a0cbc1828945176d33c666a83a9034234f40178d371a760e54287850318ee05940a48abf128b1ebc6a643a99a7a00bc69b8d3b072a34fc26a89171a82076c68289d304e2068466a850f0a06352c4a284e10bae2ae47f58164834333540ed8d051a7e1354287850307520bac6a58cf1128a3e6c6a084e10bae068413889d31fd6059454b4feb83f234fc0ed8d05036a3ccca218227196a351468e93f32dde1ce20d0ccd503b634141d482eb1a9633c44a28f9b1a8213842a784d50a8e1efc57281a129693e6e0ed8d051a7e13545b9847f1a85251669d81db1a0a13540a48c77128a35047f58894928b34fc0a48c77028a352c0ed8d05009600bc69b854f09aa151c27089450f7e0c640e48091168a01941018d1c928b076c6828d3f029231dc6a1814504e212144a2840b149d33c66a5838d1a7e34f40ed8d050f42351c13892e719e10ea669e8d3906860ea27abd50f28720ab269fcf5703b6341469f8045193200bc69b834119e2056ca8780e719693d5e69f81db1a0a151c11a818703b6341428685031c270bcc3c24d3f805e3e6a1d4ccf1075234fa6f1cd3b1a7200bc69b850d0a1e34741978ad984060c14584499f89aa142c2818443088a11fc5b9481d81720d02017c1db1a0a00bc1308d3d04c632648cd8c77103a0ba469c83431bc634fa40ec1db1a0a46ec01741e3851a513a017c1db1a0a151c56c82f3005e0bc4a858186805f466c63b81db1a0a2b641798cd5005e07e411282331a3a34ec6a280590bf2384c6a08411133e20748be81e3060a0bac69c4e1380b2076c68282f319aa00bc26a889508160bac4cf8e131a712b668cd81db1a0a153c26a850b0a8e140c6a58ad9236e07e411282331a3a34ec6a285cb239e2dcc44a844505de11f47ab51cf9a8a17e463b805903b634146a084110c4224148be81e3060a0ba469c51b783b63414027850d0a0607642f1878495b334ec8cd8c7719aa00bc0ed8d0509aa143c281814902ca2b640fc8225046634746a280590bf2172cadb8d41112a102c9af4ad9a33631dc0a481db1a0a06d42a7854d09aa142c28691471a8213845418209044234746a285e30516181c14694bd223235242598ae715c61aac56c519b83b634142868503239e466c0ed8d05236e06d479991b18a8e46c28dbc1db1a0a466c0308231245a33c28cdc1db1a0a153c2a391b705e6352c8cd947105de17a47abcd3d0f7e3d5c6a3519b83b634148db82f31a9601140da854f0a9a135c26a84db0a8e098c1308265016e34f43df8d4700521e84032919b1a3a351c64c8d3b03b634142a6850d0a1e151c6a0849308d20ba41978d39060a2f428dbc1db1a0a151c8db81db1a0a143428191cfa8e2510c8e1c5ed0f0946ee2a391b784c646c61308186a3372dcc44a842d0921076e0ed8d3aa3171c0434e5189840217e402d936b037d458e02395aca2bb173c10085f90c3d454e2058098a237102ca9a51198dfe1bd4a2750bf8bea1882849c6f326b941c62ee86fd0c893f8630090709f2721644269278949b13547f0482189c211a45c2478183fe50822c1c41114990d062a3818683b706f40ed8d1d1f26160c69b820f0f022084428888d068141c626c84d70bba4bb21d4c3a91a990d066788d37202a0d0465a501581ce03a464c8c771a863e8e0208f9780ca08bca1d4341836e34f469b839525ce09d4799816d18ee33540a483409043160c69b820f037e07047cb85d51a8d1e062c18d37041e3e4c69e83951a8a173c0e0884d10e620843c08d46904320846784f9789aa00fc01b8d41122e3262410cf9718ee160c69b820f1a8a173c0e0885511ce246c4108fa31fd710b46a148219f2e31dc2c18d371f2634f46a28395037a3504410827525cd20860ed8d1d036e3ccc0b68cd51fd6102c6a18485104235327f5c5831a6e083c2e781c110a6457c0ed8d1d036e136426b9377126635246a5860b25dd3e5e6a285831a6e083c7c981bd09aa01d4121809b1f2e09d420889171a813e4e7c9858383b63474287828b0b053e4e67881731f253f8620584111a8256046a14f9783b634749bb80e91a920a9465a4f939a6e083c0ed8d1d19323e4c7cb8607036e06f426c84d7045e026c13c85dd25a2191421c8d429fb31c042674fa3808e135496583ef08be179c6a386df1f3b4f5c30e4f9b9a6e32647cbc0eb18ed3e4e6a28d371932173c01b820f037e215447381db1a3a039c65a82a522e63522410c54d0a16162c263952f099d076e0ed83051a72136418095da83b7) (q (ReplayFast.packedGroup 6 0x21ac4409653000e03f40ee8ce510b24544925486b90ba21ac648c90f0b3a4f524a2c8170172151c4a282f1030d25161828ce91b8e03f4925886910fe45e40d9859f121d205e18281b505ae136426b85e9102e251432985c50be6243c42c916522a24f542d081b301fa33741788ce8928b36541788dca902f06d439682f904de205c7f0944319ce564464881491519205e39688fe8e3b06d428685031a620984396871d19be34ba38ec24509aa174438e86df1a5634b403c8d290856225238ec0a1285621bc48d864b09aa205a1d1cccf06aa028426a864f281221a4437886b10fe45e448d871d196a334c1308d251a4e00d407e965319de0e8c68e8d2f0ba21b6c40bc8170cee25146944d1d84de03ec19b9270996b080c182899f8bf645b2487c2032de51c76050940910da1aa41aa82d70e3a07540e9890f0c0e267c050940922de21c412282b501720be46c8827b03c6347467c838d0f86366c6c787af0b161c04401490f836a028412281b10172153426c84d709aa136c2e2944f0d0e09bcad68cdd1b16363401a80fd0782204402a8cb500511c7648780a1281221b4434864f048a026c8a3821d04361c74a218c83190a0bc40ed8c928e3b02840d88ce31b2236ac01a80fd05e21c746e1490f8452089c47f82f101d6320a47fc50d0a061e1238ec71d10fe0f042eb881111fe17cc4874d0586aa341268ec64f28121b742fa886f11d21ac2682cd0d054233c60738cb0999f0d546678d7699bf3f843c24ccf99ee06345f2c0e719750bbe01b820f037d09866928d3305e2340a0f1c21d2845076e01781db00f2078c119822904c20bbc1748a539932354a130cd5109aa1434287850302ca207466b8ec705c613845f2832f1551078e03c81db005e178c286850f03c609840ec809b001e013c5298cf109c231bc66d820919a650dc144832d19be0b8c66e838f25ce333a678c5030a1e059426a8a9719e201f463f4cf18a06143c0b284d5152e0ce419d8b5b195f03ec9738e6494a7140c287816509aa354466b8ec72289098613782651aa632bc40e41e383b601e40f180b90a8e0f342a68493005e1354287850314a605941308cf11aa2357476396e299e302e48d84a5383b601e40f180b9005e0bbcb4782e914a61af635e8d9298e3082454e4a538bae00e401780a108d2192c5298d650e3a31c4434942a98e30f042f181b5005e06c445788ff07ae17cc20591190c8909866728cd704c2294c66e41e38bc606d4287850303b2026c0278165034223ec66d8cd70412334c30381e291f702e42a383cd0a9a124c26a84e1152e2e140a484691afd068605c8547079a153424984d5191e2084637407983b60f3405c85e30a9a13542a382b500f2124c47d80eb191e11a40d081d9170a013c2708c6e8343323c23480b904f65a3c1718c6f18f613840d048fb80f200bc0ed81c901d602e42a383cd0a9a124c2eb84d5191e11a4325924b170a21bc270891b18de19e4177826d8f42320a03cc02f03b6175c1e080a1036a135428785031fc201e40fc8229039209b447d810709c2059454b81491e52324463885fb28124b9c434833722f245b247dc22903f200bc05088fb05de339c6378a9d19a523ee114802f014223ec327940910de03ac6378c7505d239bc38e8c7a84db31fc6c08a9d1a4501e60ed802f036a3f8403c826d01d600bc6378c8305d233561a58c7a84db0bbc1378cdb18de086c04d407980720f0405084d50a1e140c08384e102ca3df4171826f152e026c03c821b06764b9c6384079836231fc6b18d8100f203f4b37940883b7076c7be826c94ab452c44c426d84da510c13281db0bae0f040178a551aa6335c657c2e919330d2c6a74a55846a00bc05081b11932193ca04886914aa33746c782e908723594838871d0be623fa52ac02f01425024434888b046a01140da84d909b632bc1748cdb19c20e5421c90710c0e334c1018a54995f00bc05080b90a9a135c26d850d0a1e32bc032942f00520cb465ac2a1016d32bea04886922f221bc32781b1195e167c38e8d631a4235a4101843903c2015404a4caf91fe39bc2f98d2b087241c264cc1b51fc223ee0178ce71b2a0ba41a58d6e874f039c657426d83b6510c11a83cd017200bc2a6850d0a1e151c13d84931efa23ec2348a531aea33741748d6504da0cbc6928305161a0d546cd8d8b074e2eb419d8aa502b633e2529c64b08d2175c01c80a10f42456a47dc02f1b26339417486bd869635b215cd16f2855076e11a9443079a02e42a684d50a8e098417782e304de0d7c249826d03b6358c6b68cd91a42353c23484e104062cda0edc50d0a1e09b419780b90a8e0f342a68493046a076c2708cdb19ae33942348cd304060c14586426d8bc606d4286850f0c0e50bca2782a30659076e05c8547079a15342498235005e13540ed8b3717f2068466b8ce50572205a0edc23509aa143428784691aba36d46bf843903b60cbc6978203060a2c420edc2350bc606d426c84d70c0e171432286bd289d06862eb918d113100be26a81db1a0a06840178a5328864f34136826f05e20bbc1718d411932351c6a58cd51a72175c47d402f805e34ea63bd15f123224349eb861e805f00bc529c1db1a0a06844cfc5030b2b14341788784805f31dc2ca8c99005e03ac69b459583b6341463b81a10a1a143c281826d2c76) (ReplayFast.packedGroup 6 0x1c01789eb0f6620720d0c1a103f6080c68480b90a8e56f40d08207040a080c003802f18fe35d412a94431af906862ce81a10172153426a8547049a09845b988950e3a1244696842d043e31d2130c1a1049a34bc2ce81bd19a601e469880b90a8e34a42e9846904de245445788992b7a0982126c59d03f2001c017865904b217a40ec8011049916760d08d03041e348a137c6db0c9211a433b41a180f2001c017826f0342167414b860705722084107821110fe35fc3da84d5279a17542c386db0c92215448d867708d235e2440c439013121fe0738c6c857306e426c84d7057116760d08007005e1674410c29719e1167610980e7052e33120d0c26f03f2001c01781b90172153426a85470b3a1b2c2cc81a100ca21fc14a81f70492593c8a385ed092622046c98d9710423632440c50d0a1e0b8c19641a18b32001c017859d0d9607e4440888b1906324c12a914703423212445c5991102001c017859d0d9609bc0fc850f0a06086c6ba8255228e360c0b288fb1af122061788c83043635d243fc4d709b60114a00486b8f42370a38ec54d09aa151c5b9889508561242365c1b909b2135c32c85e90b891676303859d0436087c6be459d8c0e1674646821d18fd16762d381f9000e00bc0dc84d709b60114032944103b109be003802f052e09ba15cc659247501e6003802f053e01e213cc2951a19074610393f280f32f9403c8007005e207412a8299053a074469a8d27072603ec1d78cee83a3001c017865f00f2207412a84d905e206e426b8203013607442e2860111fd09be0738cac80f320741b48007005e197c0dc807905f60a6413782b50b3d09be26c84d725e501e626c84db0a1a143c1708299053a0cc2003c0b90a8e061c137859d00f206ec00382b50172136426d82e305720bbc13c859f1fc21b2c1c282e08b3f08ec4af809a84f30b9c17181bb048a0ad4286850319be09e2177c4d909b61434287837106620b8215cc2b90726039c2cf82ef041e24222cfc2a519610ae6073859e84df01e4003881d057209ba2cfc2a50e3a32fa15cc50305ce14340dd8cde84df001c03c859d103a0b8c13780a1048a0ad405c82790b3e1b2c1c980fb10d6205c1d782ef05723722435c86b05de33b2435c0a1109645bca158d008d9702846868da305720bba2cfc245056a02e413c86d70376153426c84d709aa151c38e859f074a03eca50823b04724f3421c863909261b2a2cfcd1b1b920bbc8c1924a8b3b01e405c85470b3a061c1718d088b3b01e40dd80070a1a140c2ce881d05ce337c6bf459d806e02842ea82b9091509be03c881d05c609bc6888d7b05de212c8b7924b1b69166e01b803519a109be03c881d05ce06ec003850d0a06337a0edc4d50a16140cad69551008e11120d9cdb50f4236da03cc007036602e42a38cd9030e00d4050824500f2341c2cd8853104e039c05f8cf51972117c6b481db04de4d722cdc2ef1ac50ae615c884a84df162c6b941db8dee35ca089c6ed27a101e6286850305e235c403c8d6703b61e1203cc4d5112a03ac6b4842d18f5001e0d980a100f209bc40e82e305e235bc66c8d211ac635c4a04820310d221b48bc883d104e4ff4003803509aa02fc089845f09c22dcc6b3433d9b0613846bc426f80f206cc13780a11ade3484683940903f65112137c0a109b2136c19e8d171a12340ca0482030bf621a48bc826e867b00dc19e884b05de06fc0fd8d22867b028426c84db22fa45bca048d811a62083c9ea859d04df5bb48b64079836602842cc807919ba33646738cdb05c650242cd8cd080f306cc2cc826f014201e419e886b05ce372c6c1859f1a3121ae0508d951aea342c2cfd4090b37460c177433d85d60b8c6cb40798366166413781b7048a136426b84d50b360cf41718d910c0e08a42f18079289e17146c68b730d0e451a19ec1b30b32166c396803504de028417f859f281221a48a0888b115e0cf41d18d08867b1c740db8245056a02e426c84db05de33b468986071a1a0e4c40b82792dda0cf240bc0fb075e346a19ec5dd09b2135c26a833d03f2086c63992e7279a4b446878645081624ca38ec4d909b654222cfc1b70142136426b8d811a2e37041778607109645bc12386470c9617142ee8dc48b371cb42868503253d09be05082451ade3594a048869228220b46b182ef1a0e0bc46b8826f1ad617d42e5859a84df0bc46b881b70c0e08a42f18079289e359c13791468b3708748a745998172151cade43a38bb2122a0d9c0b90a8e56f40d983a3037a0b5c0508cdb05f60bbc425917d22de50246738c9119a606dc305871d285633920d9c3a3006e02840d880fd0b3e205ca04886910da450443f81bf091607e410981fb0b32166c0d988110602015469194371af9205e2cf8d8106aa039c6bb82a719751ed60738cc88b3f0e8c0de835505ae028426c84d7041e0bbc17a82fb109621548be916f11ce50242cf81b72856091c32385970b3a205c1518dc50bca1ed42e286071b82187436b83692581205e0db8da51b46182c38ec4d909ae4bba2cfc0a12812091c2ce890f1a62349c07382a719650e8e66783a319a203f438e8d03060a21ac44081b30b42167c9ea9159121d1c7668283a381ce0e8c38e8355102e0a941508da4902f0d5466482a3197d1c7666782d70a1a143c19783a30e3a080c1828817128a)))) (q (q (ReplayFast.packedGroup 6 0x474448e4c3d8dbe3e1a3eec76327961f725fcd4db09952f2e8f795e6970b15242a887ba960b0cec1d04acf86ea0d6c6394a618ece588252fc24b0e8d23d647a8584947f298452f8028947b03ac79f468b8f221e3c62f467f8cfe1a2a51dc5e323850d7e25981aa85a30d7c16848018d0e092c13d47f38ec61f922b2c0cf101d14f623f827e86cf0ddc291839b0a7a59da0d2ca3b147e069461f87f3188a1e441b38bf91002066c2b28acf06b20d6c6218b850aea58fc46b8bcb1c6a166246bc523146e46aa400d1f906ce2fe446b836717f2069461f8bcb0fe631143c891ab235a0dd42ba880116022b3a400c523066e2c121b3c19d06ce59e456743678fe631144548bcb06f21d740d28c3f06ce5a746214367947e28ec9b1836727ca520a29ec53d25991fce3f98bf90fe228fc51d96988fe715941ac835b18861e4c3f38575245d06960cf8801034a1fcc51e4801834a2004b468c43188a2d7c5678c75191d2c160988b04834b069451ecbf92d1a235e621835b0ac906969ab8c45034a0dfc46b8bcb06f23dfa400c80117f123d615e95768acb159462288f52552310a47aca3d187e15946229687159e156c4e38c4124420cdc19d88f5179528f62b28c450716067c57b8bcb06e63dac1b48b849473066c7bc4565947e28e451e8a3b06ea1e446588c3d19222f2c2b28c3f191a066c567852318e60b6462188ed0c66251c6204c8d8f2232446464cb18f223244b218bca992359dc5af8ace966f04e4a5c4565a4aa310c1ba835b0aca30fc2ce82b711eb5c6459b45658aca23d4567456586b628e451e8c73187e324415e82b71882159459b4c9186ea1e346368bcb06b6167457b8c3e991f1e341ba8c6d191b47e45e54c758ad244a415e8c4098e71e342ad8523231e4e3419588ed11de1d5c3ad91ad22721f24af985d10c9255fa636d1ab066e498a5f2c2b7067601f41ce9197114213fc27a92648f671ecc53e48138402385229fc9390a7e204a4d5d6d713552f0e7298fc7043242c257ec52324b92a0e73a8dd302923a2a4f5c549016d251611486072b0d244e46682aa89570f241e584ab0355243e28296e491f715745e148cd8d8a06aca28456d89aa15b2445d24f032920361e7846e85e3129c1784739901a1ce243fc767066121de287850d0659208615a80e91da520766f582011bd9205e0b181332949203e98290fc90174e8c87e47b58ae2572215cc80f2cd60ae41a28f2c8f6729fc1e78a828f331c04984473b826e5732395c69b0ae2573a36ac6d5042a086c7d946d5a06208447de46cb8a62163a344c55b2542522a318c7930fce1ef2315c3772661058609a819b02c1164e2c991048b3f13843d1459d873a227445291ad23a23ce22cdc5350ec61fb4344459982820e1492942e5a55e21dc17244798a4a497c8f784790829165636c94268a67174c01c83d689af1b6491344a99e8e37f40758e7c875f17a4132947108fa099444a9147046611121d4c5cf043243ca1d3c0a103fe2a721d2cc31079e31521aac73b0e550cf6295851685f7178c119864485e306ac8e586d485df1e643cd91bd26f10b8e2fc9166857359ac7aa4261a13209848344279836e06e4155426186aa404a12ec8cd0f45093600980948347068c29941cf850e404a0d0c2a51fe502c633884a9291501e67038db480232e645c786ab1739001e003802f00f206841268261103a02c40e783a504f203ec14d8011057a039c6638afd1991004615c8007005e073c14d82610022162c12e401188be142c2a68079000e00bc0e7829b096602c40d080110b3609340df8855123613540738cc7199217541378cc1198609542638cc508164dda15cc0b90a8e060213cc369103909760738cc2839f20741b480790162207413081a10022166c12681bf10aa246c003802f013609e40e7839301f60ebc12e8297074d097615a82ef04b9073e15a84d51afe36042ea864904de1b6c9ef8d7908be073c6bd42798342026c03c80b10022166c12681bf10aa246c15a84d51b46369413c86490db64f7c22f81cf1b4109e66d18da51b3e1754137425d8b3e1de417d40b1800e00bc008859b034209340df8853104e098440e825d0f66546c04e80b1017e039c22f8cc30e021a8a130c079034200442cd824d000e00bc0df884b22fa37340738ccd052e0a6c69a8da71016361a12ac5e12cd90936008824d000e00bc15a80b90a8e061c0c08369102e167c684839304f1093600880791a2e33440d082b50172136426a84db0a8e093468a86db103a06041b4809b102e346c3bc82551a322e642708d0f1a120bec9e6839305c208e4a198d0c84ab1c1c688424d80220684003802f0172151c0c382b90bba196412e809b0c561a7c3d98d1a802302e42a38011030d04466728dc709c236b2008c5030b2a0684003802f0172153428785470a06004438e8493103a095417182f128860594088809b045209340758c6e849b1434287832f049a32146b38d79075234a2126c4d508d22e1454984e1067a052464941118a06143c0b280b90e3a13546728c8f1b5a35b46e38d7f006a13840a48111150620e4114940f1a5d00460d08007005e1b2c12c80110c56026a008c599049a001c01793bd08be27ac3cf82590cb2178c0dc84d909ae13546cd82e305e2546c00881d90c62225467580351b62373c4898d72849b) (q (ReplayFast.packedGroup 6 0xf04290840d079e236c02e80f924213ef605f80052d993ece73286d704de3a8c35c90411f8e176c5ba885511ce42ac37e86ed216242e4109913a96eb3f1c2ed8039091509be7518f7d0d7242ac732826f20820b242be84c724660fde0228061272608d404a426f9cca3a8c35c8f7d00ea0b2413f90b708d241045ba85210dae42ac2e9857d098e039c9e384971dc223c4253939324be42e4309864904de106448883f72de93e6e300823524d53e6607590409efb1ae48208e611d45243614b8ee08d73399448686b89e5b452c1eb46b99cca1b5c35c82c90afa42dc855870b0df2131c85890b90c923df47e38f2d2142011cb6d92990d9a02627bec231008a026404a806700c212cc2a4818502b6061a796cea32c4e3ca610b907c9d8f0a4c77046b99d46399435c90b7121b1c1485546b98dae0b242be90ab0e161be485c86b9092e131a35cc649216217d4729890d21421ae47e38bc32b565bd4425490d8bea1724208961322be243430d4e198142027c70c4e65859215f473249bd8bce26f2662c69d2d96331270cccf51dc134d623490ab192310b48504c8d85163fca5ecc28b21720e9c7f94bd5853e3b82570c149022928e61748f068343068485c49f19e0e05b47bc49319ca60334074888381563b8242bd0b91fe6192470c46418b9e3242278c5ff00be07821dcc041030d0e6669a8c1305762c8a164c4f107323cb416483852132253c1dc96430282066406e864110ae331c8204857858a0dd45d1464186021b5c85584c710ae410449881f903ce19047f990b10bf2220a498cabb164601f47298439012242c40228ec690af0b1407d42c99e5a0e6451c88571ed642647be8ee110ae0b2482086d7056e03a407390ab1ca63a8c0208c8d1262024c26381e9092e1b147f990b9055a386441b8649216d24c616490411ef2039c751816d1e0e03a472988571ed642640c590ab056e1b5c6cd840b126210b421c8437084a06ac85084472162145c1e0803d15c23ca43c8967713e22f645ea86230212034c068930a9e532f8462c8131066e147c7944ae192fe2b8454c84e10ec2345c85d874d2c2d32365a58b132d162a1242bcf79033a305c5fd8a0f14222ecc55d91fb12a6255489c91ef251a302c28f855d2bce2c8c8e986cd10ae3052164c2cb058a0b2414790991ed603ea164c2c505920b2c25b80fb191a41f273bc07d1ced3df60c68f789eab0104a874f2d938e0e62794d25b02a5216eb1890b087330e64278c19f1ef10e667968f2902aa0e646098c6306ea42641c28c630f22304c4fa8f5523290e6685581551e52366c26780e3096e590c278962d1ef20e647b59099031649ec3aa8f7d0f22216c3e34f7d97c20cdc83e4f6b86ea3daa1ccc98112fe2aac576837307320af4b078a8523a62baa7b5c37317c113c607184b72c862fec5078a1117662aec60b91fb12a6255489c91ef26aa30542788c0b0a3e474caf38b229eab0cdc79ccb5f15d13cb626590aa9e5306747bc4ee59566020453d4ec784263f1a73bc07f165d216e42d95749ceb31d414884729cdf0a347f94e65899e42aa730c0eb1ca5397eb5c8b1c9a7734ec1e783289c0f0a34a3c4de19bc20c626f1c29b21311a9e35394089bc32e7c3388b868cc319843ce4dd180fe149492f91ef1ba1376e0208a8e934b08147d247718ee226926e9c07f00fa2c6a6e8d00b23fd14fe292875d0d560fd429f4a5f94be1d126e7c64f00b217ec0f095a10d61373655183cf1549372e73788609b8b17941774dc180fe02045454da7809a490a359c5fb0d65259601e89649b4b12ac9c24b378ece2cda6d1c3692c7d16562e485949b3f0a6c9a747e187921f821d4c031075114ce234853286ab1d841aa4a2386ae288a18ac7f10629361e2e7961e9b030134b7f4d7d818243d25dac4dd176935de2d391269ae70824a074d6f83725b1a26bc5f509ad35366ed8e7701d237426a5c0e71bc13526067928285df0e2c1774d479cbe077a6a2c76f0f99350e82380e71dc9350625285169a2b112c7f247e18b5a16fc68a435f87920f2c1af42ef85de1f8269fc37320e9348e210809480e301c447b4c8d9a46323269ec38713865b4c63a4d3bad420c62636c37718d934e647a89f48feb1fd4b614d3780fa0cec0a94d35857a5552698d719167934ae695935a93830ddc4e04d2d89aa47548bb4d2b96de1612693c4ad0355348e19b833b16250aa60db81b9055134761b98c5e9a3314747cc4d079a0e0bda68bc7650ec24b4268ac8cd079601dc0d54d1389c2398219ac337066a2a2a687c7672d35343630491249a135c64b5b432d870a0cb416d925286d70daca2f4367866e0d9a683d10305e9341616095189a074a7c3734d018676026a67ac285202533c61b988f499df0cec9104399acea0e62676c373073133aea2b910499cf178432241ef83de08ea66fc3f519b7232c9414cd986d64d82668c6190835333eaa088a299931a649fc4cc7a1320e4c83e4cc58bce1102661c76f0712519a65fc38b197e4d940d5888a997f0e2c3e680e30a2a065a65dcef71eda13847bb4cb587160ac2659c38b055d32c623b84830aa53246a2581c0991b32345554c8fa2fe4e32646c335150931d636981ab237931ce08395ee98bf0cdc92d932c988b4b64a794c4386ee2dfa620c7110b161c3a46ec8dd11491dae3b5832c987f) (ReplayFast.packedGroup 6 0x1bcc24b8ee11fe642e4a0892910d650fde2be90ab2082010485b93d92142174caa9901307ee102c21c861f21623b8436f941127d621a48b78ff3105a21c4a0382bf21720a8c66343f7a16e133c263849707ee3b8493a86d7046a0684379806510ad043e8208fc7021e0b8e107907c83430104a1d410fa16e41047e3808500ba0b2408790ab081610b421c90a1216206b436f885511ce188a087d0ab216e3f1c020857d099e131c24b92750dae4efc37990a1217206b4324884b11ca1acc7f980652d11021602e8e53021e02144f390b10342088483e41a1a16e279c85882630096541406690130156192c770809b044a0b8c7f9408580ba043c72982c92082021410d907c810b15f404290ab2082394c0d0840b2712187e85b90b10b92410436f804b0156033412b90130c9610347f982a521721c3ca0385f50996241424b96f4881b17e430f88e72c9506868208e5327124e542674085a16e42ac8208e53271215f472981a10816360485080330ba60f0402580ab2126033485c82570db6404c0428ff3045210341e581ab294e26b2042c1b10c921b6c02c95930bf6373c42c885f10c245f448188c7103e21c43ab8675010a0afc1ba969c881b06d4035894505a338d401441a1a712012c0da80ab099e131c84980cd0dae125c85c864903423fcc114806b128a0a8471a82d10052331c4ce41a1ab265684359410f9ca642dc02e82c91f8e17542069041042256ac42a88e7021e102c0748ee10d6a42c436f940722ba068235ad0ab042256ac20580e91dc2212c8b7857d1b3236746c090a1130a54542ac8461220a23b484990b90db6450c35a90132812029c96b46b5842256ac0748ee1109645f4ac986a5852e3fca087ce5305920174206857d2156043ca7884ce821f0b2402e8fc72082084485b95ab2156212c472916f22fa15f46cc8d9d2df6428408789852a2a1564230910511da133c26386d70de6125c85c959322863fcc35290132812029cac286b4821f0174b7d90a105923f1c0189041042242dcad590ab10aa246c428883f109645bc2ea857d100a404c13b864b28223b8405580cd099e012436b86f31e0e19dc85c83cf2812002403f810e900b410410895ab109645f4164857d099e1bcc85c95931fe61a96074890c881b42dc7e385d51ca615f4855864d2b56103442588551b02013447288e72162541480986a5081620e485c8a511dc25b4473746a5a15615f426784c70dae1be424b9109217119367e38e53042a41f2206d0a1078242ac2ea8e53006215f40d6884b10a6215440f88e7081a133c20595150c9a031c024809b1e0e20148588839217229441438ee10d4a404a41cc6d9280920161168ff320fa0164b7c464da14242ac2be8e530baa06b442a88e7081a133c20580b92a0a193480946a580ae2014042810913e11936a8a910511f248c40d6884b22de0ad43268ff305165044770464dada203c2206c6d70e161be485890b90822501202ec05d081a428445a8ea31ca63e6420690a10c9a2dcc0298ea31ca600b435285e704ca0764b708225107119367518e530d4a3e647e38ea30c9a394a352c40d2142017435288b5885a42aa352c6a5216d20e609488b51fe641f41758f07107235cc83446a5881a4284751805d0d4a17bc029899916e604a40c348b589ba04a483e8ae11e0d1a967298f991f8e394c20582c90afa42ac21590b1178603947708a5121721b649ee440d80ba103420588b5191a3a8c8208533216e42ac21c90b10b9a0b242be86a5202602840738ee11efa42e436e85f50d735024434882d0c351a962f480450cb24ef412c86a50fea0762299c40b1a6a174c299915f17b2039c48c90ab01423b8435c9012991b22d42068c8d216e361e2f4826528e13236206805d08163a8c69a90ab087242c4299915f1232174c164857d17b2165404f90b914a23b825ead0b917aa404a45ac40d1d46017420582c90afa3f1c2ed88b5216e323482090ab087242c46c3821310aa239c0738fbda80e3b8485c8f7d8dda4d72646cea300ba103445a90b71c323f1c164857d21561c142128439099642c467a90131cca42e47be8fbd040232327dec64f1f674f9c0d64f7da172176c75180391e5b50c47704e6594a20a347708ff304023986b68884b035933d612982872946546a5ecc0391e5922d601c840b1a6a14cc8af88b5123220a405f80a1013e404c77090ab0d7310e414f90b10b2a42e2206cea3081a3984820440d9b36103435c82650bd242ac38295070d4215d48b846b99ca63a8c01c805d081642dc2348533116a20a407280bf1dc2028467a440d9ca63a8c02e840b1f8e103485b864da1563864164857d0c9a42c41d4884b22de03947708a51050a42e4a0490128c9b1c14164857d0bba4eac80980e509963b842538bd8881b3f1c7298469130a07fc7f9826f81ca078e1458ee080bb3a8c35c90411efa017485092cb008e527407386271dc101767be86b920823a8c1378e651f661b5c85586fd0dda42c485c85cd00ba208c41690b10bea01140738ee100c202540fc861c81f30bac834405d808a0b242be80e71dc201843138095098e07e41138497094a3fcc83e8145007217341648d9b1b3236747bc815b02ba056478385170eaa3ef405d891d11da46b402e9407120a239c8be88e510f2267c35986b503c619348d5405d835e))) (q (q (ReplayFast.packedGroup 6 0x3a8c1ed90408153029c002805d090a3a8c23e90a10072410422f80a920260964062829b246502a605086a7017d0016053805d090a3a8c23e90a1000a208c8a08b74800b001485c80a700ba1214751847d214200e4820845f01ce02fc77080a101510016053805d090a3f1c751847d214200e4820845f16ea212c429917d104e039c05f8ee1000a028480982971fe607ec9fe40a7814e42aa054c29f2025029e85b82e32162172482086df014e00cc02e845f01523a8c18683b521720c447f982070bf208e480983db853e48ca1dad0b700ba00cc05382e301523a8c186904121621b7c22f86490bea1654488891b22fa45bc472887906223fcc10381d12c92267c35882bf1dc2404c1bb8de286230114032822701290c3601990410a663242054d0b72162117c05485c920821b7c22f830d1fe6081c2fc82392026095c14e80c4861b01140328227287e0a94048813905460662054d0b72162410485c830d1fe6081c2fa85c90dbe02a42ca430d808a42dc8208065044e0254205862309ad0b8e05381b5006601742f1944305c609ec1868601010a197c24783c7279a171439e852b23da1e0a186c2e3014e00cc11a85e3008a01746cd830d0e26123c9e684330c8a35dc9d88bdc861b41041718ea30066029c11a8045087248cc185c06101290b8e01980a70d4a510a042c439010908e632593272c9502a648a882d0c39029e85590b720823f1c02e845f014e3a8c13f80a91fe608e485886df04264f7c324864b21720a6480940a9806e41042ea805d08be07ecad4884b10aa45bc48d924b015108e60198fc7208208bc171809a8153039cb2b8bd4814f42dc8208fc70baa00cc02e845f08fe428401f80a721621b7c10995a910aa246c4738f9c814f3f1c01f90b7208217546cc8d9d0c263e8c7f981fb2b5226144d5884b10aa14748be916f1236595c85c80a9202650ac2788005014e41f2054c0751b32367414f8ee100b64ffc27881dd0bfa106445c88db06220a7484c40338066394c82090ab00ba121435940339ca6410435990ab216e08e4729904100ba117c23f90a10ba600cc85886df043e58c463b96108067410485b8033217206d42f186f30c0202a2062d041198e0ed407d40a988ee120c6cd80e91dc2129c0d5855323be4492053c64b0ba6212c429885522fa45bc8af891b03ba50ac1ed8679061a0c2c05380a90abe1e3c46f403388fe428401985d3009606d422f9657122224548be916f115e564c1eb96111fe6102c85886070452178ca248645018a095c25c901303565044770806b128a0a8401482db04c108e6729904100ba08e43598705890a42aa11cce53208208e4359c0eb1d4508e602e845f208242dc7e385d51ca600c410895a910aa246cb2b90b90d4a4e247e390411ca6084404d82a504711a96065805c8c9b1e7c11982fb03b2451c2058749009e428485d8a4f1e0d187e04a806505933fcc087c20b20f902163798f9a80bb0b2402e8085021e193430f8fc70462274a30fd0ab0c9a09ac0878041019a02ac77080af2a0a404c2be8d9b0e0a0fdc359861f2a02132c858939f29b64284146803f1fe617e47c991328c9b043c3268271288642c44e982271fe607e42f49041008215f46cd9553019a404c0558d7d1dc21b5c0e8886111d242aca2190b10bd24f6435290a12172173488493eb0df3125c9fa464d821e193485546b5842619462e785f922ba2414483917d109a078400090f28c9b3f1c82080410cce02e42be825b2162084c35a94fb019a404c04e864d21721bb45b284cf0d464e7c20586508d6b15f412d90b10426199c05c825f2026193485c86ed26ba133c770840b085a028c328d0a1266654544c2884b0aae44148b788ef048e230432884708c9b096c85885cf04261934205842d280e4284483884d2665193612d90b10dba084c26396e7092e4284884955f2665096e37e9710821f366c087825b009617a4855861f84d61c146be80cc84b742ac7298fc7021e09ac15a86670afa1c1432684cf0996540420583fd19ea15d4809825b2162173c30f86a914a25c04770939f2142110c28c828d1fe65bdc2c186e30d434edc9cc461f9ca654042ba825b216209ac30f85e5273e42ec3dd90a10aa2536c05580cd00923c1cb2892df2515187ea80857504d6366c8b886a084b709ac6cd917104b5043e30f810e8d4b1bb45b2461f809609c44989040821f42ac72990411f8e0844018857d021e42c42e7861f081643cc2e7821110aa239c0748fbc8c3f3f1c2e78e532082084426786ed217226f48509631280e58ac483410f9f8e41046c090a10bb615f437e84cf0816084433380b927c254544c2884b0aae44148be916f11de03a44608ee108e23df422790b92812564c3529012810b017416480850082043c30f823104c654b4066914721765984b2d90a1081605140918f0709c224cc01e95c48c3f3f1c30f857d1f8e42ac359c3f71e5242c230fd0b70afa42ac02095052026175432583f72162187c205842d214239940d690b910aa239c41c461f87ee42c402095052026133c37c90b90bea187ca5580951dc201948b38ff28c3f0104a82901304560b3c7f980cd22ce220a1fbc70b2e21043e02e8085216e0b242be9041021e0fdc85581f90082554c809861f2162188e10e907c8c3f192c21c81a1099e131ca5580650dae) (ReplayFast.packedGroup 6 0x14242c748798ad2067c953858e90af3bb40728eb0908f3a1c0728ece90731564af44815818205b49bd4809890a133a12fc25f2af52016a6891c68e27428c727841121351c1604c927f0a6a019c21e46f582760642377c3c90796349a359c01926411ac62b981868d4f15d40c3426f84de354a352c19d02fd1a7e06191932469193602e9038845308a421c804529b9189e28a95ba8c4701fc6fb41cf839e3d0230fc40b099d1876031893a8af31d8c2bc8b528c07152c57a45fd899a53dc26745958bc646622b5cd251aea0c146b24533965601fc53f44f181422f6226bc5f90b9e18749ba93da867b135419e44b9a2420f02241c15d02b2145a164c5ef059110669468b7287f34abc0c843dba55e06621e0c1752ae200ca02ec05d1c9d073e0e78ec2877f1ca417043b59bb6090a186c04528710b8e0a1832e85a304dcb5a81c48593014c94683ee84df001c6504239812a026429c96b4845b365c6c684e119b9078e8b7964883b345acac941cf81d237da0d8c1f105a1068e24b810f8816132207ec5f50bf63fba07cc40b07d902a69ba940680bb03a476e403382ea154a002c0a900ba08e402e845f000a00cc05480f904ca361c72986ef0bd2194c34f80fd21620a340d18ff281fb180432640f9806600147038fc7015200cc002805d08be03e472981b120261c147518037018a208c8a090f3035a173c85090b1046e10cc40a40f9a1563f1c054805d08be11f424290a11d46176c0d89013018a4d2c9f040a9a15600cc00281cf1ca603f402280f903f2017485b80a92162043c751845f05260a1c7709013013e50ac4368827229200e4648861e81f3001401990b7015203e485841cf815242c402e8005006642dc0878ea3039e039477041cf800a0a4c01940fd815242c401980051f8e03f41008e6e81fb01740028033216e02a4858810f01fa3a8a087c10f051a0b22087c10f1f8e117c0e78e53051a3fcc2fc82630462451c850952d21760a347f9828720265bc41488ee1226621644568899147209820e7c28d1fe642ac22f847f0347160c850410f851a3fcc10080f9851a3fcc2fc82872026192c8b38ec6815342dc019800500ba1bd430080a91fe603e475181cf05f6043c0028033050e404c050805d08be00b40d141cf80ba001401980a91fe603e475190b708be3f1c0d896bf202506c600282870065043e72980850866123a07ec45f2d4e214c41380c5039d03e630086f5216e279c7e382872026192c07e81f903fe394c1498ee111fa21a408780f92141043e01f81e281fb279c7e382872026180437a82931dc25b4442595ab035a394c850823701f310cc67340a980660a340024033800a017422f8033021e361c72980a9216203e47f9858305c503e60028033021e361c729822513a609bc75140a9800a00cc0878d871ca617a413290b900ba117c4f382331d4607648a38e19005a013c8508f07061a404c1168ff300b203e442c80a9282903e60d883c1115a202444c80fd01f242ea116c10f006600144f38ea3051608b2186c10f006600144f38ea3050a08b67708d9b01ca394c8558f79046e10e4838809902ba05643019240821f3f1c019805d08be08b485885cf061a404c0878ff304021c147518311818a4d2c9ed410f80660c44729810f000a08ac794809a8623017422f83a910a6209c8af80c52c2242842448ea2845b3f1c0878033000a01741869013045a51e401985dd000a1bfc85c805d08be0a2c8f38ee10816219c434886d115e209c0628ea30912428401f85db07ad08b680990b9013608dc1168e531fe60e9ca0a8ea310b2122442681ad21410c3600280331f8e017422f88371d46386401b80bf1046078c171d0a1047311f485541e3a28255ca087c0332172001402e845f04d6094c75190131c32029e32796bb018900ce85c90b7000a017422f80a721621654488916f006608e47298231008a078c7f9810f2026219cb2a8ee0821f08c4127810f0135078e140901310ce078a11cc0332172017422f85951232209c48a88af122245f4b0890a1047223ac7f94239800a017422f82250502451c80982631d46028401680be806742e402e845f0b2a24448b7917d000a3f1c019901310ce3b841458ff304025922062c037229100ce02e845f0b2a24548a08fc70752394c416891122fa1b640dc80331fe608048ae96a72b52500c0d6840b1d4600ec77090a1015a3c1c03083c723260fe2053d0b72172001402e845f014e279c2f182331d460314729926f20260284a04886d104e02fc01a80391e0e428417993cd086615ac8d18098818b00144f38ea300ba117c016823904660a041278ff3013602a6104907c814f42dc85c800500ba117c7e380a71ca602a47518037018a08e6b5e901283470efc05f40c59f8e017400290b9216e029c72980a91d4600dc22f8281050a3b8404f80bf10464504a3c96a6815308dc32480a9202603147f985fb03463b84a3c9166834701840d090aa818b3e8c85540a9846e094404d828128f1029e7e385d5217200140549013014e00c42ea828b1e5902a62ea8033014f3fcc0ff884680670a04002d0ab014e0014019804500ba1214751847d214200e4240904108be02a485c86ed010a42c42e680c52026028405f8bd91046102c8bc83111fe6074477084a70c4e068c26640c5815242e4053805d090a)) (q (ReplayFast.packedGroup 6 0x155c0d24a778fe229da66fc12902fd336663a87e49923405c8364bcb979647ea647c3cf1c512f2e5e58954934b32446479635134933468238e5701d63aa2663ce6d1cba13846f44c91991e38440fd8e1a991f38c4b1a8fb48a7b11f429e4c8d80fa03b20b2c13302c92f763968bdc98ef1dc4ab7426984fe09ec0ea8268849b006c1264c45ab2a499a489d2d101a207540e988cd0b8a11e4125891304f607c48e44bdd808a297e02182fe8fa70204668476da1920d1481147698eda1da4883879301a233643da87d314bd2f560dd81b505ed2f0e3bb927286270dfc1894bb58db2414a5d3c76525112e2603e82bb101d2df603a880e8ed70b743b54b578e5a0bfa530c72d1447041c17f44d78402135a0ecc20503b11946100865093a3011cb7549bd81a24eba4d5c0d12949255e05894c882f303440bc492181a23412481c0d11bf523a606895e2919f03449f1430d844e0c3217ec0d105f90be606882f885ff034417f42f781a20bda17ac0d105e922ce24489bc8fc3170c3f043558f2a0d5240bc0d129a11f365118920865b52bc19646839166205a24fc0d10d0511e61af89d08777034468343af88be2ed21c0c0d1256d0db62ac8d2a86d30ebc5b94361845650e2173c0e30356493a068c36d01a105de23c88f082e74ad48fd40d181a20b9c0b980b102ee1f32173cb5f06c21e340bb80b106b2127c1b4838105cd0d8624f81770f1a0b9c1ba836906b25c645f2809a85cf0da40588a9882ef2d7c1b4836101f605cc0bb8a9f0a46591c9c68b6311f2229c1ac9719135505de1b080fb06ea1e3c0bb8359251a463c2ce872d05ce233c29196772d3a4e345ad875509fe13ec478861724be47bc5aa91ff00fe0eea467ca9727da2a32173d719299d05de0688173016205dc17387cd86d22e8a173cb5f02ee0b9c0588369173d0b9e05883690f1a05dc1ac849f05ce2a641c0d67716b90b9e1b480b106b2590c15e8381172105de0688173016205dc3e6836110060b9c058817306c2200c0bb88cf0f9a4a341b0836906b223a41ba8d090b3923a63b3878d157a3034291910516ca23c4396925f23de1e0c20785350c262fc4469c07f2399233e46787cc85cf0d64530872d05ce463c1b88d0e919f0d841b4855b06b203ec1ba88f48f9b05cc467817702e60d641b4836101f64a345af8a9f173a441447c88a712f62df20bbc173093e05dc3e689f52c8e47ec4ac91d1251a2d7c8828ae28f9b127c0b9817706ea0d642ad88f482ef0da45af8b632c8e2a7a0b9c0d1138e05cc058817706d21ace5af8a9882ef0da40b980b1173e05dc1b4849f29424a340b9835907161acc0a081990136033c03e8ccf13551ace1b480b106b22d745cb809b12ae33b20bbd67106d205cc24f80b102ee2d741b4817301622e7c24f8359066e0e6c44f9139251a0da40b982bd01620d645cb89032ace2dec3968bce82ef0dcc5ae4173938e0da418c849f16be4a341b486b302e659c45af928d06d2127c1ac8a9b173256744d54173893e0da49468b5f0d66330c1c48141033201ac0a3817302ee5b4c71a855b0ec602c41ac87cd2ce20a9406b81ab0fca00a404d878b0aa22d5c88288ef11f244e445387a712f6199c46988e896af33bc54b46b38d6627d4b238a9a8d671d8c1ac87cd07160af45c48b5b06b2441447c88a7246223bc89c81ab0ab602c43c786892ace1e9c5ab872d151a26dc33389ab233e13345aa920d2b6a1acc95d80cf07b52e262ad8cf096eb146ca0d4b6b8e9a1de497c4b658ab6323a582c55b16092d4e29a8e1f070e5b4c31b960316a5020e041861923992d4e69e8b2b8e7e4aca582d5ed112d2bd61c4894e95c301fc68991fe916f134c2af88b6952708741018f24933f3a4c4cf905c91935c5c1528788916b337c4614471919211c228ec51d116928f66d88dc908d232aa51cc2b7249127c66a58dd893db39746ec84691cd526aea678b050135267e234904c92af228428f8bca9277080470d49318a4a2dda058c0b1240524560738eee921b050495c4903866e04c41b99222915b157c45642e3a95e500417148cf86d22e9a058c3ad016122ee12494b0816302c42b4819f1132102c1b483288da31b449c348999132007cb414899ad061acc007801d00c20fe2181c3031245222e5d6833916391fbe2bd89ec8d4747ec550449f86c2539a20ac0eb1d490fd66fa8a3d1cf102c61b080b129cd0c4e9b2888a816322643f780b1082a067c298836906b2558c45d8b6b251a0da454f857b06522a5c54a851d07ea134c35583d112aa255c35188cf0eba127c189850091772bdc45d832916c60cdc48148bb857a1e34b3b8375241e1aac5ac44158fde22643fe819f06d20d645b58a9b0f1e2bdc4fa9677174d0eee2708414816322643fe83bb033e0da49468b6b117602c2351caf7151902c63cf86a3152619c4700879f0d462a4c2b482bd065219c42058fb71f06104405848bb91760da41948903066e2bdc5ab48bb8ce20da4194879f0d4622ea481c07f1be90eee44c87fd033e0da45b58a9b06d24a341dd840b06510eee3cf83690d4615a47db8b89065222ec3cf8d3b077523f60a094af188a0642474c6711525237e599971917890c4e0968312917701fc70040d186d20c62006c0d1001922e68fc89f4916b157445d48ad8ac2069244cc3691705220e2b4819f2c2a) (ReplayFast.packedGroup 6 0x1d243c291750a2211fc5ed41a7833a0b2c0d38b63137626dc1c18a772d2d069e0d3819d1bcd069e098819d0026148c16594130022155c88288ef11e22304312913923de0e6c19c809b034e0e342728901029a0f34396807506fd0e36165810702fe2bfc1c6439b8026441447891ef11de44e446085230596053c7b481070ff21ffc0bf838da46a0c6405c8b8d0026156c165957908de4a8c2cf437fa54a01fc5c0437b918a440218ac56f01a2526a165c2cb06290cc60688cde85972d7c16543298f3e0d6c4018f7885ab0344a4142cb8652004c28d855724ce23e445388ed235a0b2c07d837523f62a3419880130a36155c93388ed235a47ec16580fb151a03443c883750f8e1d5427c88f92462229c47891ef06f627d4adf957506b60c643a4919f05aa2d521bdc8ed235a47ec16580fb03f21e441ba87c70eae1d6c27d8755137626d44dc89b70f9223c492f88ef2272004c28d85570dae18cc18c835b2ace1e9c3e687310c922d5496792088663026ca67853a86535c6416580130a36155c93388f9114e026c0a08767295e23b48d680fb070a590c0cc833105160adc0d5837501a240d41cf835b06760c6454a863314162a6a16ad1ff2d3e041c05c86a685970e3497382ca84bb146c2ab825c859722a419482d513ea0b2c1bf88e885ab004c194837f05a90ca63ae80130a36155c20942d5832a4d4c0678b9b16b1069e3ff970a8027004c5488013033e004c5c1835b002615a40588183034e0b52189d36505ce065216ac013016215a40c28049023a14c4894858f016215a40c2832908162264311896912ce493c0c883f9039e144c06180af0f96598a0d3c3ad002503360cf960c810f03440bf40138026021c07d837106e6253c1de401381a203340cd84b70246004c055817e819b021c07d89cd019a273c0d3867d06320d6c54c82d516ba0cdc098839b113e228489c91ef15f62dec946859b09da00420d3c0d1010e03ec5cf82bd06260dec0d383bd85aa2d721bdc19b096e250c1478f40834f021c07d82bd06260e7445091ef1532069c04d95e70a3e0c520d3c37b034e0c621bdc08701f615040664313810e03ec066835b0779069e95480cd9746069c5ae91fb12b6229c04380fb06ea1e44af8809b019a0d6c18c9559153231b415e87f5173d033604380fb1746069c5ae87912cee1aca009c0d1246a05fc00980cc834f47e40cd82d4810f021c1c692e6810f021c54c89cd139e0f0c0938312810f021c0d38ba2810f53949e9808706f62d72043d1fb12a644e43128013024649f406885392d921a0c51d9443288e021c3c243c3833a03440c183c314ee2e8a1e1c19d15fe0c643c780d10d4a48d4a298b8703061554a0980110a3e134c4548b5d028a47ec3f7895307e6189489c83c30e5a0c7c47d87a316f6378429a863d143249fc22143c3833a034435289cd139e0bfc025831280bf579c02f85ff07850b564548a9901f65c6468087670fe20c641ad838d01a24a345af801120fa2a642af89ab1746330c3f682d52a6e40b24d5c38d01a20c641ad907d0f1e1f0c1ba919710060e6c27f889f114244e48f787cd2e191fc64e689cf11c22e8c3c883750c662e7ca9b8b6d0d56590c5c843bda5520c6218ad28d0021069e3f880d10246069ca728539062a0ef4a3886828a832d7c54c80d12ce20e2c5ae833706b634fa009c0130096010409189ab02720712043c72d139a273c9468749010e004418c80290f1a157c06187a3170e45a46f088fb2bb914ee19d839e876f1cb43d08d0282ef13ac18c408f80fe05dc9e3401180222e5c1d68011172e0edc0cf856922522e6404782bd06522e7454b8c4323f22d6a1dbc01115222e5a047c011172e2a440088b97170602c42b49459152e0d6c0cf83290306051c29281071a3a2d6a008c08f152e148c00880fb11522d6c1db8b9d146e47ea1dbc01101f622a45ad808f25ce2a5c29192fd06324e3447891ef2bce026c1c183b68023023c54b852300220dc41b9837516b62e740a0876f0332033c16c88f9246248741acc09b299e4c7a008c08f152e148c8da808f152e14ec1ac835b063200449548b9c8023023c54b89cb13921f0c3c888d716b605041c28e350b32590c0cc8127171e033c35380c9034a0db431980108a770e6c1ce8337299e5c645ad408f896e253c09a819b019e0dc4b3c80fb0a762de457c8b8f0a822c041ce808f299d2c06b3c80fb03360d6c58083188a83227445288cb23a24fc229dc4b7262e59e407d93c711da232c29084b7019e253c7f285410a765a1c5ce862b070a2d6a6e7c2b51b9e43626fdc4210862145a6f4c0cb2ba9378e73481ff1ff9376eb1290e2976b413c5da90509b9f1b7486f4d9d88aa12426cccf3f043e37d26c3c54903092da63be8b689afb491c2594d738c5e57da6a5c67b04e257f269dc54f0c0a498269ad41f047534ae0a281f900fa57fa31dc6430c75349eb6980c70182344c0d883309a27031ca9f48bb818222ea511ca2323fd203640694812655343e321823a94c3147c5e54151826205424f8c8fb14c249b21d9d55706cb27c407480eb1ce50b0e1b282c3076534267e8908903fa3fea12ec67104ba4e62683c2ff02020bda35bc0b90d6d34169c0911507b52e9e29a8ba699eb3f4c84582151cd133c65e18b6899df082c78e4ceda0560d2c8024ce78ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a4b4689b2802f005c261801714ca020c2ab802514de4c6ca3a89f50d1e29c2012c01714ca09f450a839b003f591c4fa4017801a02cc00b80250a3e0b2c16c88f31252032c333801f06de1b9c37181790c261aa41af80cf101e0e0c163401f81960b2c2df85ad0b76009428f82d911de18942ab84dd001a09f40598017004e007c15e82bb060e267434e8a57012647140e482e10775032e16585bf004a147c16c88ef0c4a155c006827d004e032c1b782bd0576281c4ce81c913e20eec500863b05c10c1e13e81ab2c160c1a1b7c2cb004a147c16c88f9246223bc3128557001a02cc1e38017003e0e341de86a9188a184c2e4836f01ea03cc067809f0dde133cb19840b01220f245ec83c2879311a41e1d5c325621cb4083953c86df0b2c012851f0aae0ef43548c450c260e3416c88f92462020c00683c700ea01fc5b39633143e1bbc33880cf146203c42ba836f017211a4adc8186877b0e3416580250a3e0b6447c9231010600341e384ab06be133c067880f171203c403a80b916ce190c4d1867108d226c4958836f020e1a9a1c6c2cb004a147c16c88f312520f1c37386e30c261aa4255835f2c66033c5be42cb801a09f41e38a11057a0e341de80cb0596252c4a4883512521b9c37186130d5212ac1af88652c650ef613e8a11057a00341cd89f3066e16ec2d6837316fe0e7c516889d02f246b434e91fb28ea29aa1cdc08326350b2e13e8a11001a032c52182cb291629a2165c27d14220af404182cb00190e3613e8a11057a020c00686670196290c3388a69059715d41b7863114d61e4463686728197032c16540258f4a003413e802502f24a3450682bd0719009613e80830a460b64476802507364a340d24025a35a0f1c00b8027004a007c9e78575141a4c6c986947513de1e2c8d58a3e87370e6c9468a5c8737148c16c88f3125223e4918808304fa0f1c338928d141a0af437386e30c261aa41af80cf01e62e2c1c6417983560f1c1e5857301964cd2041c0b3002e007c29a80930a561464006827d02f228545088a0d1402155c2c0807f11e2497c8f7839b0ae6032c0688187020e24040a691cd010604c4309899d13c6072495f439b8a6a09f450080b3002e007c049852b078e58b4a318e5882f302cc00b801f0a6a024c29583c702f2296c517807f073658b48988a44873714d40bc8a2f0a56296c53285570b0223c48f7807f001a15cc06580d1030e041c57e96ad067627d4b8c89ac82f314d4295800d03560f2415e838d02f228b488288f312520e6c06582cb0cce4c64371439b802e009c2e1962d05ce1bba0bcc5350166005c00f80930a12003403f839b2c5a399c3bd81788737170c1e38017004e15cc065872b261a0b9c0d583cb0b7616fc1e484b303321f6c3ce438d83560f2c1e48a2914b201fc87e880f11f223cc0679231125212cc377969f0d52133c05c86e30cce0b2a1c1c1c905822a3a1acc78d18d90c663d58032860f06ac5068a11143a155c347964313c50b2e2b995f4858703440ce427d8586003213dc0d121b5075e0588306834f0dbc006419d84f6003207dc0cb001902ce00b80270b860b9c25b401399ce1612008c27d001b034400682cb00222d7c54f4011ad0e004c0ce83190ab602cc07d81a700221cb48e096010025069e00680b301f60af44e38a9a8023004c94680110a3600340ce8319016603ec0d38a8d06b6004c0ce83190ab602cc07d83732d25069e006896712d205041c48e3524a61dac63b812703ae0bfa0cec1a7033a55642ba800d0c62259ca3a87af1b89069e0ce87930aea1f9c3dd419d8aea003416589db13ae2a7c25b8b15292d02ce00682cb0166210c54f40b3833a22a48f183830a12145409d81951b3e0ae41708723247d026e3a68a3b05fd00360068caf06b202cc0d382cb0026026ca67833b00fa0e7c45088a523de47440a59105123a4f1c0838011171a0fc45c040b3801a0e34006876f06b205041c481992b320ef418c85750f26270c149839b1aaa4484059849f0c16330a1dec76f0026148c2ad835b2d260e6e48694ce871b35140d5437f96064e321acc371002600340a08199019e148c16c88f924625c641ac41a7ae32003600681a701f60dfc00992a907190dfe00681a701f6004c291837f0632156c9c6835b11e223e458291ef114e48c40aa8b590e5a004c4e389f52b7e25ec04d8bcf251a2d540088ae12d3e56d409689f686ff4aa40064177809232fa006c1a705962d8c16580fb066e04c40098a49170205dc5c68559138a43dc1bf801305962e3451a809b0c8643ec477862511da232c03a81070ab214d409889d913aa276c2918577251a004426981090736110cb17917507e60ff4402872d11b62e5432384e30eb21d7c94183d500190e6e5b9831f05fd0dfe16580fb066e004c0988a49170205dc5c68a350136190c87d88ef0c4a23b4465855921ee01d44e281070a6a148c0c3856f00220dfc1cd8443079a2dcc5ab84e28737004c1658b8d21f623b446580750afa0fcc1fe90c5172a132c941870d01ca03a4541437f8c8601d429a82cb1d362f6c8c080e507e64a0c5ca4177859603ec19b8013026229245c085230ae60dfc0c38107029e47bc4789105271a05dc008437f81f60cdc009837f071b591c18c437f8596004c0988a49170214d42758011250201d403e809b0c86) (q (ReplayFast.packedGroup 6 0x15a42b7857300be2b8c569851b2c022c14476872d119603443b1838b02aa1f9426586a9212a2b241b986a113e90336066889700bd033645d80cd15e1225e44b896d13e925c6068818692db22ec57883890282066406b8983108606c4661489784fa2af44818aef0ab615f44a188bb15e20dcc1c581552c0223bc47c9139114e225c1cb872d150e2f3c266896981a242524b3c0d11b1d032606496d49287250c4818aee928709f41ad8abc924303447b9491381a23de2481c8bb25522bc245dc27d157a1e441ba88bb15a6240c2ac891d0d1e23b44fa88cb235a05043e384fb2c860e1456e8d490331240e02f82cb010601240cf898301821fc247ec11d05cd22ee45d805f102b02c40cf8814917722ec2b9851b0aae05cc4fa814111d31d9c421832c91b7034440a48c580da00a245dd28d15c51e2e3b087650aaa11cc3df400581a20012006c78b001922a645d800c802f005c00646ef8dde003229ec53d00191ace359800c8d4f1a9c006467f8cfe0032452ce7500192216490800c8cb7196c006463b8c7600321b5c36b00192196b39800c9003200400648439b46003240ad56100191cae395800c901b548c006480592060032318c63100191ffe926800c8ff347f400645c38b8600323fad68f001916fe2df800c8f7b5814006447988f200323dad4c300191a6ea0b800c8d334f140064697a25a0032239c47300191a1e343800c8d0b1a14006427184e20032132c2650019072e0e5800c83a7074c006425784ae0032131c263001909ae135800c818f031c006425984b20032127c24f0019094e129800c84a30944006424b84960032124c24900190306060800c8393072400646818d020032167c2cf00190b16162800c8d271a4c006427f84fe0032346c699001913b634b800c839b073400643a58d1a00320eac1d5001909d613a800c87431ed400643818d360032194c1bb036a048c17a426984d2003216bc5e50825017e13e805f18c64aa416b43178256455216bcf3918c2304c16b831713ea04c41949213113e228489c91ef15f630c4609805f18c64a343b18c5509da467a194cb4705ae304c4fa9213114247bcaf3851f251a315218bcc6105ae017c6318c1306b60e240a08199019e0c5c5a3839900fa333c1d0431780be59c463142d79826017c631833713ea0cecb388b4680bf2d7c57480d10f86304c02f85750ae63184401878d06ea0d6c5f29677168e27d485596d9099d017e5af8ae90af6304c16b84972c8627d41bb875d066e04c43fc91fb12aa47bc4428afb2c3230c44958c5509a6147c02f850085af00346d18b5f15d2304c53182d7020e04a408e8c550b32147c4fa932d24ae210216bc7f5001a368c1948b5f15d203446098a63278a061c06083db06e20e144fa875d066e0b5c18b87f907020e943a48d4b05f90e963d482f8870300346d18a630fea03440c380c107b60dc41c289f50eba2d7c5748c13066e1fe419493c505ae0c5c2658c470f861ffc281850b09aa35a46c78381069636a401783a5106e10f453a87bc8fff154c1e0865728191fe63c88c1318c20d6c8cb4317ab820b842dc872907810b5e5af8ae90262304c19b926905ae0c5a3fac00d1b462d7c5748c1314c60b9c08e8e3524d227d416b833702620c5e9a18316865303440068a6329860ca40c1906b0fe304743f7c2e707f10ca606887c3182615d41948c60862f0ddc18b47e19bd200323d3c0d103051e963968121aa7a003208bc121022e0b9a3c5c5752b151dee2c887698c6a1e123afc5750f7d078e8be81e28eb3138485a474b82f6154a00bc0171a251d1600b8d3a8ddf005c6934269802e09a2367c0171a09037e00b80de8d8f005c63b46b3802e244a353c0170ed11a9600b8b6a8d43005c5a942e3802e0b8a34fc01711f919fe00b88148cfb005c402467b802e1a7a0d8c017036119ce00b95b287f3005c1fc43db802e0f6a177c01705dd196e00b8d168c77005c664432d802e0cb231cc0170cfd0b9600b82e48c6b005c8f64599802e1662319c01724a518c600b92d08c57005c8e94167802e059a311c017255d17fe00b8d6e8b8b005c31945c3802e5a422dfc0172c2d16ee00b96448b5b005c31a459f802e5a520a1c0170285166e00b865a8b23005c31c44ef802e13ba2b3c0170d9d157e00b86c68aab005c9304541802e471a29dc017232513ae00b87448257005c09544c3802e1d2a255c0172371127e00b91de88e7005c8834413802e1712014c01700510fc6460862510190f2e67a83c98792085c10c8e4a879348dc7df43c793ea2edc3388bac8787102c32243bd8a721e12064c0c301920ec600b92af03250e6e93482e6871b4d2400643338ede06dc0dd838902820cca0b7c16f02da0dba1c1c5bd0b5e163c2c8848523150dbe239800c84ef09dc006435fa0d60032183c19f010605dc165c5690162067c0c142c7802e06e498e42c1802e19ecac685670a6259ea13dc0d1216d06ae160800c82f3066c13d40cb8d424aaa059c0d10d4d020e0cf81d6804f38bc208904a804b4a7400640178fc209f405981ab078e005c4b880250f3e4f3cb4683b112fa26043c8851b0aae18ac0134025802e02cc13e81ab1312009404181551319020e4b889812c0223b48d681ab1246009eb21896c804b16ec2df8569033e4c34b06879c802f005c2b480cd002e) (ReplayFast.packedGroup 6 0xcbc43b854d09b60a8405b82e314dd20f6027834b1ada09c4122850d0a1e0cbc43b854d09b60a8405b82e314e11af600382e901a2272c017883d04e21af24e5c5ed03aa072413e800705d2013c06882591b2635746bf8d6d072a272c56c8d2e9397136426d869a907b06d4003804f05e60ba40e485ed107a0344285850314b2272c4a2942f14de0d2c538cc7b01d232e2537cc8301d232f252cc1b5000e013c17982e9039217b441e8c9b14b22514a178cb701ca31e252cc5ed000e0ba417981b5009e072441e850b0a06272e2218123061920f628685030f0a09143fa8fe10cca091415681232a1d199606886651aa632846928c831b2a02841028a9c8ccb0d2c64e8d4f01d631ea2f6c00705d203442058263049e099401786bd022304446c68a5919410446088826f8696359a088ca590c51001e00380d10a8e04446a98263030d04460e48111000e0bac1a086652a163264017400782220bac068840b0bda272c017800704de10e46c7802f05d60d2c6b4426f84e206d4799826f107a0d2c6b38d6b1ada34842e6864b0dbe103241ec1b5008a136c537426f99ba36346c88d65197a364c01e86df0b925044325840d10d2349441e96690619001e08882eb139600bc00382b5193a0d2c13749cb81a2151c33281868bdb001c15a854f0a9a143c2a3911d0bda199464f826f192e272c10d8395029209f40e48a7a91571bf49de45ed8222140c28584430bda03443bc8d9a8bdb0444175802f000e17b4314c34b193917b601781c904fa0444175850f223a140c285843f088617b452a81b504e218a466a8a7104360e544558a7b02923392538c34b1ac522ae10d8395164a397c3a48671115504462d681111abe03446cb81c904fa33a42878a71192644746c1821b02920e5453d4a718b5a04441a08665005e357c0688d9704e2371c0da8f33199650448b788711b6e10e46e186df1b0629a610e913c8b5b098c1a041118682102c0888d5719ae03446a982711aba1e84527411186821994017804b01a206d42a7850b0a8e140c0888d8d04fa09c40e481d50f7e36b42e887a11156442c488916f2822330479985ad087d22ae15e82bb164d16b626d850b0a063ccc4548443190a34a43148a6882230d04068840b022233741168933115645bc0688d8f0cca00bc06881b509aa142c281827d04e207240ea8d9314ca50443148cbd1e66110a088c5d706821994017804b01a206d42a7854704fa09c40e481d50b5a1efc08884e10f42192c5388f33195a5044437891b0cea1b7c670843919c529c626d850b0a06110c21f8c6f0c5203a465688a919a629a61029545164d199652a95de8b5b0d0402580d1081606d426a84db04fa09c412b81c903aa29a47998a650b5a10e43328a6f80ca29ae06080288ccb00bc285850d0cca295e308944e8ccb1b5c37b8dc914ae33322d6c54f0a9a13642858503087a16b433286f11b7529a613e84d50a16140c221843f0c52299653282b705763032532cb21057a2d0a137c0d104dd0d06068834094c7296c2348a5d9b5e1e846c64a5b99421e846544a598ba611a427846298de618a4a274a578c96151ca08886f123619d44e4886b040e4faa52ac1b50a9a136428685470a0603ec24980d10c761a64179862d0f09287e2fd8a1e948b346c2a9469184421a42521c16d05fd28fe0fe9420947718740484a37a0f6082c7f8417f809e012c0bf4a078a1e142c26d8a069463141428480728cf710e43bb8238830b15cc33d8184945f167c1654a2d808201240af4a298e161bf413f4a1d871e410a3f3c52323e257923ddc0b526fe09da2b3c5750f261f9c2b387ba913b0cec1cf889d235a22848f78a1d09fe515250fcdcb03c9287603a833b02a613d4a2a47e18a4248f23bdcbd50ef51da65ea876885831fdc16041ef8c5e07ba0d4c1a903ad069e0d387e094331bb4a0549cd807e55ca454c1b71399036e06d88a8916b06ec3918412897305d425c440d840e103233fc0c70cfd1a0e06886828cfb034433e41b1836e06c2196c141065914761e7851d01d603a445a846c8a3b3464073851c942b18c416282688e071c0c13a4a118bfe0fe2506c4fd19b51afe2b486be9417067c18a47038e060042503c0730051280607d8693091d27de599835b163527ce6e98ee4939334bc69987a11a4921ae2a7854d139221ac6c8458d9ca639b43d08e6a8ac7158c2c642c780c20b1a4f7cf471d8a03a46fe49e39042002a0e5c0c7039609fa4edc82103bd276696f8932877344fc1dc809293af049c08e802893ab047409382c6939f0e0424749cd815601ac01449cb98d6154a4e4cdbf0aa527163a482fe8cbb128432e49bb84960aaa4dcd01f1d0e11a480c44d789ae41124dbc7290f39135e7478faf09ae3f7204bc40b012d26d624f87e49367083c71649b18a7232224d1c6d5134608647d549ad80722952240c481225526ae308863a85e30a9c17849a3843e1b524cecf471cfa039c7624181896e066c06e80d7030126362b7852b098645524c4c79118d9060629d818093070924aeb4981820a00a20dfc031037d20864108ed301ca3a424bec0d1030924de2e989368ef7140c26c877a92f72ed46e786df21b125b631a833c92870a741ed49038c7e1c4245dc6110825225e12480b68d43385cae140cd91762bc44a1827d157a240c57780cd0a96))) (q (ReplayFast.packedGroup 6 0x41ec2e7909f042e5132187c0d1280607f483d424d80ea034476f81e51f8a394485282512022219c4349141075242b46c089cd213d07960688edf1d422a440f280e51ca10796068827f151a1c2c0088fc5087208dc1408099049a19147f8814500b617ec1418b37212e0b84833830f03ca2174446907b03fa0cfa546c0d1002209fc7e290ad152a08045464a9581a2004413f828101a23f1485685cf1d4200dc54a4a978816516a54ad4211fe12a4606890a4951b0a047f84a8782da3c122efc5df11692a0e0688707216d0fb6068840b08220fb484f4a7781a2081453ac2971fe122ee28688ba934703447b8475f81a21d7a409c0d10aaa1d7a105c20b102511464d1845092eb0b3c1214813a77225d44098e0892eb08644ba4a719c8a38fc2348dd494df10448124a63a9a62dca4aecb6f278d09b602080ab04d9065e14f829d032d197653190e921ce1b6c82d447788ee1972304c95d0331130e30484c294c758a482e86d90dbe417a52ec5b30b5615541d04a5b8a820b7417b4a598b5e16f434e87f494af2d84b11839e94ab141c9614663815a00cc6588662816302c40ce418386be04ac0c146458b5616cc322406d80da145a2cdc5df0b35294e85186df207118e681e90ad0dba42ca120c1e9286a0902203c6fb0dd6101c31c45cb8b9617d430d49f38a4647ca45dc50b09b222ea4e5c91d15a9082e9dc8217041527267578ead0db23ac24a1c5490ae62fe2228ce4308a23822252cfcd0db23f3a204c29f128501b6036933f094a10224ddc385137524de01c85d308d2456a24ac573092923fe14387f2918b49a41ed88c50ce521de311863290d7132c7c7483d84961502414c6550f391fd60da81b904ed1f8600d8405126a13223dfc22728591d4e3a984728f0338d42cc471d87160f6a384c0df1b4911ee0ba917108f60f0235ec7a90f3919de0188780841b08347864665850a004232fc70b0e1a103a315c12305fd18a607a883311e6247230bc09913e6077a2f6cfd31f4a0834708420b841608847024583a15a160c84f45ad850e00422cac2bd019915ae01894208acf197c3298276892b03ec24943d3869640a21deca2f01050cbe1ad8912860b1a5c19642fb81a204a434c426f81a2159a136c061005104463f08676816f1d245ea862a8163197c387407789b600ca016c2630a8e09b4058818700ee001c286802d0462026417983bc805b013c26a8007112a00b413281110a9a151c24981a500f206d426d84c901be1534132854709aa001c44a8493005a069403c8111099206d428584b3051a0a1c05b407789aa001c44a802d04ca04442a3854d0926069403c84c909aa001c44a802d04ca04442f1823323321534285807684db13540038895005a0994088854d0a8e124c0d284cf00f1044626a854d0a8e124c0d280790e1a28f203cc079194900b6132802c816f153405b402d805a0ba42d640b7816e281a016c0d10c2e1354003889504c600b4140802f01a20d04088826d05e60a04017803908d217b40038d9b11fe181c38482fa805b034418285ad04c6093c01782f3005a04463148ca0805b153c127802f0a9a151c26a8007112a124c3df802d022209b61378d8c82231434287832f007211a42f6856b17a100b612784d5000e225401781110142298c4e4826d005a29742f683d318e235d21e9c02d0a8e093c0178007082217b44358d8f1b2a08cc3858594860b16b42a6854709aa001c44a82630926153c06882f30f7e0344118849505e61354003889504fa093c017811107a60f3c18285ed0c510c16286850f065e001c6ba8d651a4a0c145868bad0676048c6e645eda29220a448d893706961e846b8449585e601d4083850d0a1e0cbc26a8007112a36346b38daf1a5235e447f87a1060a09f430987f5092a2f121b4c50b0a1a295a171c54712f9001e06882e3000e1354179836885c7001c17184d505d20da634c8b7285c70b8c1b482b511fe096401784d5000e2dcc0da84d90c76245c9e68fe10c0e19921b4c0070bda0da46a98d4f1aba096441e436989aa142c28183690c2f093c6c9883d1ad917b633382e389aa001c5b9850d0a0603ec38e8784800f2954068800705e60ba413e81c90bda1af417189cb0c2e355c6a98d4f17c61fd42348c9b04ae20f61a5802e8feb2ffc59d833b02462b5230bca5501a2001c17982e9039217b435e82e31396199c0ea81b509b2151c41e8617043a086c101886b1392181c209826d0fea092ca27426d84da324a3fad42f054621da30bc83d05c6072413e800705e6295428687f5163a19c430b8b248feb20f42058a5501a2001c17982e9039217b435e82e31396199c1ca83931b1a362c2e98a530fea298c52d8bd9013e0a6c65e483d94aa034400382f305d207242f686bd05c6272c13e883d04ae00bc52c8a53164d296610e821b14b20d2c6b58c7b087235a252cc8ff190610e46c74a53872a05b467c483d94a60e546c68ca108d220f2529c66717fe2c9c10e821b14a6328c6d58c85087201e2529c469194a329c21c8c6a939709f46ba8d511af2360c6b187a1069600bc12b8c9f08d22ffc41ec2b716751af62a7800701a20bcc2a387bf036a1364239862d11fd0b8e00382e90a1a143c35e8877065e0b8c14a802e85c7001c17485ed01a2294c00382e901a21af4027883d1b2609c4122850d0a1e) (q (ReplayFast.packedGroup 6 0x3449d4903b03f63f0a02ac53b296d00060688055207a016476f80e71d4203ec06880591dbe015481e80e71d42067412b9011152203a47288001216602148568f7312ae42dc37b8d930996133c9ec84a30816427c2e681a91fe228dc2fc96d1120a18820d4c60b061a1efc3b38482833b034400090b300aa40f402c8edf01ce3a845488277015a11dc7e28f7301d239444ab90b70dee09f46c9819d099e102c21c842d02ea05b401990ad213e5abc7828213100654543d48758833b034402a903d00b23b7c07380fb1d410166068800121660a7c06880012166255c54890b70dee4d7402a80fb033901560688001216606a406880591d4201547f88001216603948528e51037e093c04290ad052228dc0689097000242cc04290ad0bf2404404f805b035e5b448b381e1111224bc2cb85a30b42217c80382e905d63c1485a8035102241ec184873502120cfa0dfc0d1000216b485941a985263b7a0c3c859109a06fa07ec3ad0199016606880551fe20344131800121660a1c80882931dbe03447e2907b03fa201a02ac0d100020a34859400181a2429402a81c901a201647288001207a03ac75080550d5203f40c382570555061e06880591ca2000481e80e91dbe0a6c808892101fa3fc4ac98859107603ac7508187153a000c0048a8701a204340a4907a81fb034449080591ca2000481e80eb1d4203f40b68f0500aa012c0748edf115209f40c3907b029229ec09981c481fb034402c8e51000240f40748edf0542425c1c9907a80b301540e480d103523fc407e8061000240f402c90110c9e067402a80450d520c2c0d0840b085a42b431c909f0b9a10320d4c0d100aa06d40008059033a03f41368061008a364c113830d29ba14dc09984252a62145c1508323200d03f6068800100b2404402a8045207a061c76f80a32b623fc411394dd0452102c21690ad213e1734a0393251209016606880fd00b23fc207ec0d100aa095c7508001207a039c14b8ede80b3034402a82571d42000481e805901ce3b7a02cc0d10002015402c917d10e240f483d8045030e1aa4030829b212e0e4c15f8639046a50ea02cc0d1207a17ec83d81871122500c84b829b1dbd000602a824f01a2061c02a9011000208c4119822520f639448568ff101fa0164a0a885f10c2207c47381a903ca427c2e684110c410796068818700aa014c2f7916907da5be40948f048353034402a9011000208c472882251fe208cc22f858308fe3a840d4828f03c906a60688187282a2174446907b00aa425c803830905d23c140a4833e80030344327805504c63a84050824710d221b48bc882703523944000917b01a2248413d81a91ca2193c02a82631d4202841238869105a162c0c393d91c1a0fdc84f840b215a173485f400181a2061c000803500724ff4782909f1fe210b4a1241a981a201541318ea103523fc414581e581ca3b7a0d4c0d1030e01541318a9d01423a820c3c0d11ee6034412690a5058a03440fc824d061e087c02a8263008a1aa40c38065035222040f241a9875a02242fe418781a202440d4922d1286061a187c0d100aa093410f8edf04c639440728ea0849b034483d80d100aa0934025903d043e07e43548d93043a086c10190ad1ca23fc412b830d285e537415785370272109c1938516849b034410f8edf207a039c750421f81a201541268e51043e0c3c81e8a7703390c3e068824d1ca20a2c7f8820920f5087e068821f04c640f210fc0d1009607e410f8205215a3fc403594371c6a22a2126c0d100aa07e41268263207a0ea418790ac8753034410e907a861f034402a80452a1e06d4136813300c2025429b8d93084e145c0688777216d093654880d103f201540228061012a10e4856824d207a06741038a74849b0a2c068805503f2018402280950872079651b90ac80ab03447e28055152207941268e5100c20c3c332827e861f03440fc81a1215a085c83d424d81a208440ff824c83cb034402a8a91061e09dc13f81e51ca2018414d909707523fc42fd903d1f8a03ec4e8909f035a212c8be889120f5079606883a903ca3fc21d4c0d100aa0c3c14b827683cb0344187827f207a2a447e281e52b250c3e0688fc5061e3944548805505160a147f88011282a07960f28858861f034402a806115220c3c856823703421992187c0d11f8a173c02a81c11096034414582851fe2078c808424da07a0a2c7f841e5909a079202ac0d11dbe093402a8e5101a203a481e41e581a20ea40d690ad1b02427a02ac0d1049a40f40f28fc515220c3c02a80651fe207ec9fe8859109a06b484f8d8107f642b2187c0d1152219140f28041049a40f47e28a83215a0c3c3858092861f0344187470b81a21fd4020903d1f8a084c13b80ad005203dc0a2853b1e0a00ec93c803b2349191606890a501a20794126903d1f8a19140fc8a8d045e019485685cf01f6274484f81ad10aa239ca03840b0e152a36068864503f2079476f8fc51fe2016c9fe8859109a03440d6909f08fe10b4385c957099d191606881e5049a40f476f8fc50c8a3fc402d81fb27fa216442681ad213e10b46d380988c8b03440f28041049a40f47e28fa329ba42b4187c40b085a173c1099407213e241c01f959a849b03440f28edf1f8a0934728804104a240444338869228245e4852830f1fe23e8ca6f90ad085a) (ReplayFast.packedGroup 6 0x148c9c688ed235a47ec13e8bab04fa38d44ff8a2084df09f44ff897d0f4e167c1b8827d145613bc0bb8bf5251a2dd49b4897482ef09f41dc826f13fe1e9c0bb897c877309f41378a2b09de15bc2b98b7517d20554182939911da232c1dc86a926b6033c1c581948773152c1c587f284df055413e8a2b138e2fc4277819b156643f4479892904de2fcc182838b0772152c2b987f317d21aa499b836d01ce4aaa1dcc27d03362acc51589c717e213bc87e826f17e60c1426686172e322eac09888f123de148c4ff83b917d24cdc0d580b912e2041c0a68843023a0b9c41043b984fa27fc1dc80d701ba275c04243b984fa271c51584cd0336185c1c58199027e0ee407d81ab13b509be13e89ff04dd2a1e39686969457067c46d827d0d7e067c94989ff09931d6c2644975a3f22eaa160c7490581227eb8c8b328d8f18fc0e4897489df09f45f78ac3186a227c3c48a2b0712050471a8aff18660d6c946887f185213bc3b5805f057a1664363828b024e1d345ab489f96be2f0413e8ac717de0cdc1b98aff18660d6c909889f22724a3461493392ace317c396810709c22a1c44a82fe95ff2b0c9548c3495872d7c13e8bef158e0dd457f8ac317812bfe13e8bef0f220cdc6369195057a0d6c02f802518652b0e13e8ac717de5c641c280991cee2cbc19d8e3c94d7031c5354abd84fa0c8c4018a9b8ad2067c3654a79899a205426443338666265a510c8430b310c161828c230d7e020c0cf929301f613224cac4b7022e2af2182c3050aea28844ca8bbd132f210c3c04995860a4a3461085572bf605cc9548c26860b309413e8beb06b62d7c9468ac32bf6591c5828bbd0e5a1d9c182436382620d8a4c9c6fb0dfa0c8a488c041008a09fa44bc0590d4e084c54d48778ec21dcc17082f685fb1ca439082fc8cb7030432d47cd858a1a4c07d827e8007173c8b98905120e45bc4269409000649e2344c18d0555196e12482748223030406b88968163196c058863481c3044458b89950b8a09f4584868916261f3458c837513ea2d7c53c90fd11da46b4ab286a9128e2c3c4ca80db10ee021407089d690ef09f43448b130f9a2c644fa8b0906ea4a34588855716be29e487e88ed128e2c3c06d899502222c5c2ba88430c46038c8d695650d5223c492f852326e613ec3aa8b0d29b62ddc2a694e9161521963a4886515fe536a3e6c11125522c5a344c1112d1a2c5a088c1111626205413e811116262c2434489f5057a258458c8995161a5a94587875b81b6067c04180e3018e0fe2344c1110d7e2c4a088c27d16120d6c2ad8993132e4a345af8b1114f2146c88295c7160a23b447788f10ba21cbc8d6913924be1a2458c83752aca1674b4e86490db61d5427d875b259e27d43e685a516162444088468984fa2c241ad855b0d1209f458489c71a711a2613e8b0906b64a34588851b160a1cb44ca8371138e27d43448b0d01f6021434b811d05ce260c43b4b5986b623d25abc2ff15fa02145b94b55a102421c2348e9a96a7152c4be4b479a562b2a454c0b904fd0c3e000830f0db222a252eceb71de6039473540d181a22972389c0d10e25294e0688a52816303440584a5981a229620c1c0d103052d0e06895a2966f0344a4347f581a21fd22b3c0d10acd2c6e06891369453034451441cb81a2072a58ac0d123391636068858c8f7703443dd43b981a20ee2326c0d10c9905fe068817e942b034450a470381a21c0a42dc0d110b5229606888a48f1703443c540c981a203221afc0d106bd1fe606887f8871b03441c642c181a20b021f8c0d107e12c0e068937086df03441b74b0181a2361a134c0d104d114f6068853c95ff03445c241cf81a2073a358c0d10d612bf6068903e80bb034402e4af181a232ea116c0d104592006068880084c3034413042ed81a20bb2577c0d11cc50ae606882b895d303448a647ff81a21ffa571c0d12da92b8606896a884ff034413f47e981a21fa256ec0d123ad2b6606892c695a70344a544ac981a23d7a55ec0d1292d09d60688274953f03448774a9b81a23e7a54cc0d11a492a560688fee952303448544a8d81a2365a543c0d120ed2a0e06890a094ef03447264a7581a240da51bc0d11ed92746068909c92af034484d494381a23632497c0d11db9248606890a69153034485c488981a23dd2440c0d11a150046068801090e3034478a486181a2382a42fc0d11f7109de068827690bb034466e485981a23bda41dc0d11df9207e0689064902303446a947a981a240d23c9c0d11e011d660688cf88e830344851473581a240ea385c0d1215d1b460688f768d4f03447ed469981a23eb2332c0d1207119160688fec8c73034474f462181a239ea2fec0d11f8116b60688e4e8b47034478145a181a23c822cbc0d11e81160e0688df68a77034483c452d81a23d72251c0d11d190fee0688e2687db034480743a981a23cc21d0c0d11d850e4e068902c864f034471d432381a242aa187c0d121610c36068907c86170344820427b81a24262126c0d1208248cc751423388ae154a114c133005108960688f6e843f034413a848504ed07ee20186d0830b03440c241e581a21e4c1d087410ea21a9c66c41c5a6ca22a40ca41bf83760bf20d7c0f1105e20cc8d688f327de1f1a0d4c6f5051e4d920cec5cf0402448a042c0d10d3101ee296807a80b3)))) (q (q (ReplayFast.packedGroup 6 0x27724efc27d13bd2ae613e8c00956f09f458e4ab584fa2fda559c27d17592a8e13e8bfc940b09f45024aa184fa2fea501c27d14052a3e13e8c0494fb09f46044a7b84fa2ada53cc27d163d28ce13e8bae945f09f46014a2b84fa3042513c27d1571289613e8bb0944309f46054a1b84fa301a4ffc27d183127de13e8c1493cb09f4607497d84fa2ffa4bac27d164925ce13e8b20921b09f459348df84fa2ca245fc27d156922e613e8abe913f09f455d489984fa2a8244ac27d1581219613e8a7a900709f4401485b84fa286a410c27d1839203613e8c0c901709f460d47e184fa305a3b8c27d17651cae3a18412820b22d4082420da766086410647098fea12241b746b782861daa34fc5352d551a0e26a80071129060e2b781828c2f468406845c5810203422cec44101a1165608180ff05e913be14b827487634af4068437f90b61c0438943498c2a0c420bbc2c304ea04962f4869c81a303444e3812502ee03444b0834906e20dcc4a789f5019a0554b8c84cd1a562cc21a4c17701a225842778125069227d45af80cd2c8e4aa461b434982ee03444b084ef024a050457a88e1019a30dc291837f067655b459840d1869213bc06881250d7e30e21a4c17701a22d7c5668523069230ecb23938d178e23e49188fa72e32033c24e8b3486930344092802518710c161d880c7010d0b364b880b90182031c40581e5819e0f6a092c12503ca1652137c65b0f75079609292a904de05dc0f283730dae551c166858511f2229c5af839f066e2b2a166c26f0aae0b32137c17703ca0dcc2ad8b5883cb05dc2ce84ef04de279409286d7057a0e2cb43815515460c1426685231a5603842e2835b178a06ac0f290431ab22eec1a383492a511716137859d02ee0494b438aa30dae05542668d2b01c20af40d586648b3b09bc4f28307024916564b084ee859b4a34616412581a209bc5e38177024a13bc1d68acd066e28cc041819f017228bc06080c706e20fe415e80cf059a03c2092c0d10b2a2b3409180d10b2a2b340bb82bd01a2049425b819b010a30bc67380cf010e146c35b459581a205dc15e826f178e14ce19b90fd11f2229c1b9839e899307244e2426f81a209bc2648c3b0aea28cc4cb44c982ee0d6c3cf826f0dae2bdcb2184cd15790b26338800084df25843c481770dae2bd46a284cd057a0b24954967104dd0b26332828b198509be13e817706b62d1c4fb41af85260a7c80183450cc9034613780d1035e21ec27741af84de05dc0d782c90e9203441da83050aea1e9c16a8049001a2f5417243b587a246bc87e42c9859206bc29180d1251a30ac2ab817311710b26012826e835f09bc0d782c9004a0332164d55904dd06be13795590dae05dc2be826f01a21e441ba928d05aa2b142ca80b92672155c0b981af117e2a8a137c2c9010603ec2ce826f059213240bb856901a20eb4365889901061e341ba835b2cee2f942c183b5057a14cc2cb826b00010ed61658083009227d471a83b48a6703440bb82bd0ce2165c0d5853289930b24041826f01a215a436583ad12e603ec264459d859209bc2e2859d178917163c883ad159605dcaa38c6c8b3b38d406885690d961ed41dac7670d3e29e2164c26f01a213bc1648c370f224a343da8c2d0aae146c46d910502e6307c4768bc517421d9c71a869f06090b260bb835b04fa09bc3e1880301a2244a137c2c516be1afc277826f251a0b2435f84ef0aae4ce406883b502e647e45e243b582ee1afc27783752672347a164c177144e28946168acf158909be0bb86bf251a13bc1378a27144a30b45678b5f158909be13780d1059205dc31f8add16860724a95870285930344137863f03920ed429c81230d0509be0bb82b702ee1afc277851b0aae0dd49b9868f0eaa131c07040d185920094068817705921afc94684ef04de289c5128acf185903462ce82c901a205dc01282b70d7e09bc0a284ef056a441467588ef01c22f1489c863f0392559c1218bdd151d16761648767098f0504a5784c68593067c0bb84ef04de03443e182c901f6133c87e88ed235a47ec2ce82bd065a27d22cec27d02ee200caa3835b06450b2613e817701a21f0c16488032a8e13fe1ad8004859305dc068826f09de148c1ba87910166041c16484cf21fa23b447891ad23de13e40a7814d072a0d9e07586388593034415a872b07020b2413f426f81a209bc0bb86bf251a13bc068819b158a0adc99c855714fa05ccb8c8aa284df066c2ca817681a309bc068832d8ece15d4421832c81a3067c277819b01a22a8c94691fb17262b12068c17706ea1e441378575033e13bc0cd852318da27942e2928d0e92210c4fa8bbf21fa155c9b988ed11e21d5427f91ad128e47bc3e483051a6e1aa407180db01c221940d581c906d620344de8d07151e57044eb80d10e121df43f0867284df05dc0cf84ef033609bc3c883750b3a2b2c1b38be511bd131e1c286ef07731dc43b58a1484df05dc0cf84ef03361e441ba835b1596148c636928d178a30b488288ed11e246b48f784f91a6e227a0bbc27d02ee4a345f6417784fa28ac277817717ea146c2ab8173175609f41378bf3145627fcaac85c52c865c64266861684df09f451584ef02ee2fd4137856f0ae62dd42ad8b5f02e62eac3b3827d2c862434263861684df09f451584ef02ee2fd4137819b1566) (q (ReplayFast.packedGroup 6 0x28dc5788583034a2cb40a4840b019a19c4527406980f61df43bc877701562f5406080fb009205ec51d8583020a52b40348a370b1e057406885c500fe1eca0aec623267d04169c78d81044901a603d87770efa1de4055804914762f5406080fb295a225c3be80fb0b2e073c13e8225099e108c03440ab945a048c0af92c90872089203dc16d018e03ec060877d0ef21ddc40b96e900f60eb405584cb099e49ec39d82288157205c3bb877d01560b4411c8165005102ae40b877d0b7604cc5e1911c80f705b407d8779102e1ddc3be80c1018e05d402e89e72bbe178c17c8a3b0c4619cc3028b69084624d432682db05be06344a2841322420aaa02ec77905fd01660d1816d02ea016402e807b0bba1bec07d87f722ed01ee37d826b09aa204448b810504f901760d180590df617740ba816d04d6274c02e84851012360412d840b088e1c2c03d827d018e030405581058ef208b2055c6fb101212142ee917705ae1ebc99f81bf0c4501ee408869914ea45dca8a87af15f9017613586650346016437d85dd02ea05b407d89670f2645dc3d794ff22ae2a4413e84e112ad016602c81a302ea05b402e807b0156041407d825f07d904162428809086e109412f802f060102ae02c81a304260dfc41b83ec80f7068c0b682ca80bb01743758701034609ac4c9864d091225e40ed85050a2620dc19f868880bb068c0b6826b13a6010440b805d012a5374a5582f505fe1c8ca9c825f0ee6101a02ec70100ba04140b689d300f6056417a80ab05fd041628584d5122e10f2055c5e502ea45c45d388b480f70174380816d24fe1004031843d2a9212240ed8dfb0ee6455a02ec70100f6057448b870480b3068c02e805902ba14d404c405980ba09ac082824500b252aca9c805d0082016404a806701320eb40d1817502da20244b3830080b3017403a826b13a6041402c81a302ea05b405c80ab0e02162c2168425088e0c044088a99128622041cc827d1cc2164a180c04113a60c0416bc2d70ec6200a16bc7af037e13b43c540ab834605d40b680ab05ae0ff4aa4843d0912076c8ab87af22ed0b5e07d826b13a602ac205805d048a068c0ba82d7075a49fcb2d840114ca55240ed8b1922ed0b5e13589d3020a09140d18175018219944b387410bfa191423d8b190d6a200c36e87cf124102ae02e8041034605d40b689d3015610f4a2e85110a160ffc23d8a3b22e20bf419482d705fd02ae375805d008209ac12281a302ea12240ed91630bce10848b880aa8603120c51d40ab9eae0564194896c80bb041412281a302ea09ac4e982130b420e4c180805d0e264604055848903b6179c58c9171031a53e434e43938726068a2d0c1a3042609ac4e98105048a204439a86990d4e14d40ba91710426102c180864d0e26460405584891632331436b8650860305d40b684850e02162c5b385a1122d04160d1817502da09ac08288110e6a45c4180821307260cfc289936f088a122448b85e70e024c2456c43938a6a084a19fc1a3042605d48b881b7067e100422185170bce18d219fc2730346084c0ba9171036e05b4a98819f1f4e0e14b2180ab067e121438084ca867f1c4c52a8489009a245c2f388c5116a2b62180c9d304d61a640d1816d107600ec4088065072649fc10b814502ba056493c953110a20c04446833e820b06dc0d1810500820194a6e927f02ba056433d842514d619fc26d91912a6119ee082806524fe068c0ac815d036e259c53594292a6104160d1821302ea05b41bf81b700ba1c4c4b380ab00d6031c07d8979122e179c8b880290a260ffc0828ad886ff05d40b684850e020dfc48b84290b4334b43d78ad886ff1214380858b2c65084e06888b306fe1c4c2428b06834709ac4e9859710e2084c0e7870b0b06089401884850e0220dc1d4867b1346173c93c884b10aa45f447288e711d6168415288890dba501c0d191088cf709ac1098225018e121438581cf13a621c49128a370cf6102c21a84232a2a01a63ac87790eee2bc45ea80690a2e03fc535467b8e022c748ee42138eb20104109867b0449084e1098099044a0eb42428fd88427274451b89d310e2268c2e7826b0b2e084c20580fb018254540d6885511ce501c44486530dd62c7c57887af293d2c7e375875902f6089423b96af0e961eaca888803293244924e8c8b3085a0892430c5090286599a42fc6650db62482385c9d30e16217c1fd82150d31217e10d820f10c11c2e193885f04220e4a2d1c5a313a213843854a95940619c450b489783521fba02cc059112e2a5258ec48510121fdca88499386fe1672109c8710426268a1bfc99306fd1c4e220871301a12c6613b87bb0f56154a172c57510860d7c1724b17805e36841a28966826f04dc5354b1384fe544c13a4b1186b6571a045c08b01a12c3e132848e961b01040434b0b8ad2067c04182cb00922c223d4c3750f512c261af87f095ff46cc87e4af587fa034256ed4e901a12b3e08380848a5f14bc0684acdac3643c2565c29f052609d2563c1b7001e006403583da958b38d45354ac3a10a07f47fa4a658a5e10f213ec27d14c90f1e13e83c6911709f444546a384fa1a8a1ccc27d0731285e13e8a16942709f45094a0984fa2822560c27d1645266e13e899a941f09f4507496f84fa25ba55fc27d17712aee13e8bb693c309f44f049dd84fa) (ReplayFast.packedGroup 6 0xbec55187bd18e6021217dc17909aa203402f9559019a441447891ef24be155c2a785470a06284c22f87490e0a17dc4fa87531c3e184c316807f239a1fea0bcca1305f62a8c0bc85752ab20334368805f0ab24a343a4880d0e0a265c4fa46d182f215d44218a13033e1c2a0bcca13161605e417d8aa313fe1584509805f16be4a34066880d0a462c14396870513ea1a5c3c0417985f62a8c4ff85610f1e284c38e81790e26017c5af928d019a203487d88ef22721e8c39687050da11c765098b0b13fe1e8417d8aa30ac21e3c02f857716be4a34066880d21f6134c35089010ff623b4477846108d2041c29a91ad069e22dc1a883470e761c7404387350a2e05040c58e951d4e1cfc09d82e08e6b2bd439a84cb10060e2c752471d85f62a8c02f8b5f019a43ec47688cb251a20343fd853514260304063867307e62bd439a8a8f10064a0c067871c8e771d543b192ad10151cd65098af507fe132c872883d20451c4e17d81791426067c2b4870b96120b2a35ec1c90d791c16551891d11de189451a868f12ea202c0e487630d7b27c429a85f90f0905e655185610f1e031c0bc8083019a017c87c88ef22722a1c3d142fb8ae6210c46d808505f6066c0cf880d019a017c88288ed11e246b48f786bd0dab115c08846bd820e284c4eb86bd0da31e044fa46bd942647ec098880b23fe1d8c29a86b5880219ca256caf509591ace2b0890a8d4f0a0c47f41978372065a04cc6df013111de23b889e841b01d410646998ece21da204c1b908111a462e08a5a8d1333b4185425b8702096a119c573046519ee39086bc8a3b157428e447f809a11fa2cdc63f22c1030e06195d6899b1c842cd440b858a09d20dfc1b5037d02562058094888b102c26643e988160fa21f7c40b07dd0fae20583ea81a31114068443d887a034221fc43f01a10f961f280d0896b12d406844bd897a0342215c42b01a110b621680d087bb0f7406843e187c20342217c42f01a1109621280d088431084068441f883e034220ec41d01a118f631e80d0811b023406843e387c603421efc3df01a10f9e1f380d08c5b18b40684427884e034221dc43b01a118de31b80d0886b10d4068442388460342219c43301a110e621c80d0885310a40684437886e0342218c43101a1022604480d08a5314a40684401880203421ffc3ff01a114d629a80d08ca30b1435942698fea09a20b3c32902cd1936af2852302620cdc40c4643880657e22f6c15b12e114de29b8e66843317b46f182191275189e28595328bf3190c06844c5898a03422e2c1c904fd170e33388a8897f12fc06845bb9dc63a940728e548b73294c00045b194d60b0a2d4c571008e16a494c92cb0b5b04a417f45a9886215c49df8047125616a48b444a5894a08047fb86d91ff116a63a885ab0b43387c4de457f95863f2a220c03d2c710cfe22080d1067e38aa2b8c9fb16e5157e23e95ac8a6f437420890d288ff11fc8b4452b8a1e0662276c4ed1f4208247dd44ed842a07fc7f444df9462189c3c241e783ce06ac0e484cf0b8607bc52d44bb89760342267c24b00ed13060e4809088ef0d6c57544519e2237ac0748eba81d738e481580eb1d31111e69b88310939110e0ea827e87db2324661410d8a6e034207bc99b06b626ba049c0b9010d000e7a38f8b1f0e3cd40018f1680ef09dc32a86570ace16f42d48275018e01dca1a8a6b01ee136c3a580330aa6266422183ed1f0a3c6c79d8efb122600fc4e68851107e0d140868f7f028a0a840488d0f01250fb622182750b7a159c03b82770caa50d453584db0cae1a142d885b90c62154c2b48033018e200c3f982a12d920fb411d8090888716c42de85b904ee18c413a856700ee1954a1a8a6b09b6195c221863b0aa615a4019874b018e0ab45fc942f09be024c2058f171e8e3e2c9bb8f8680ef09dc32b865504ea01dc2de816d018e196c3a584db0fdd01de13a85bd0b6216e413b863b0c62195c2b380770ad205d42238bf913dd111e03b85b10b7a16e413b86310ad209d40ba80c70c761a140718cbf0996200c7c7407785961e9c13a85bd0b6216e413b863b0c621a1432a86570ace01dc5fc8cb30066200c6dd407784ee195c32a82750f4e031c32d85bd031a188c03b8632888709d42b3865b018e06c44dd440d849609da203c4510d221b544d98e0e87fb2694a018fe287db1de468343999f123e2c36d8f46832f188c0cb43938afe03421bfc1d30361009e013905886cf275c4b8433fa092104482743018a5646a409542f984b2123a057c0af08ed0b7e4ec965085af16b4168c92f01ca18e212fc44301a1096e2aa85710bed08e626080d0845b1f3c40141db905a45ca04cc5c9081901ee2d683670cc9001e043815d0086048ca8780870246057416a81d716020264b2e899d087210dc0ed80070e022b8c2654007810e048c0ae8099133a10dc021836f04fe0b0c00381d500f628ea0edd11111b2200c3b181da8427157c25941db8f0a1d341798b12834709244eb4165824e0b9a0afc701100505760438127023a35341b782e6820b0a6c13a40ab8fe6200a03dc24b0c6901a62fc820126d90166034875902da217426a80590002031c07d94ad12861de4546822d04fa20444f389671102162c88d84ce80d301ec06380fb00b200043be87790eee14b436880ab00d25ba442c88bd1476))) (q (ReplayFast.packedGroup 6 0xa841338f971339099e39d942e83630ae40d8802f068a33ea110c607008a50bc0db82572cbe0a5412486b704d108460fc809d00ee01543ac81b107420ea20d8c607285e178c0db82dd05b60c6c19086510786109c133405580aa06c414b82a11592086c2c18def068a37e20d8c09d13de01541038707272d015604e80770bc6181c0fc8cf300aa084475f8d4d13de274c12b8d811e963cac7a2864b0146174c0d8942b10de246c110867516061b5c46a83c30a6a5992110c597013a1e847a887791e9d084604e860703f20a5c0d8958680ab165c03b809d0c0e07e4a1781b104ae597c14a82691e860b7402a41b18b2e3cac581834506363d0a056c0410272024203bc07703f202747888f3f042a37c47a386071f4606c203bc09d0c0e02b413b85dd036e07e4108822113de01dc209942f05460b741d042a39e5e083c7874221813a02b413b85dd03f2181c0db82a12b0e0ae403b83210ed6104a108c09d015a09dc37e82078576007a0d8c735087102b60fc8007015a027414b80c7040e06c4a17420788a208441078df480ab0d0c02a409d840e02747a48f3f04420a8c6f8409d83f2027478c42078b622a4c7b182071e3d16c67a48cef1e7d0a8e78c81f905460276310809c85473c642d885971e560a8c1a28f42854707e40228065012a3cac15082a31d7e3d344338869105a186c310c271000d186e7a68f490bea3d2c4a8861a8b6307e478c810d84ae001a04ecf1903f216c410e8d99008a081c78f806519ee188436f85c901220254086874b0b4e16cc2f9860b04e63d9c09c813329661a6c04e86b91e5d1d2e0fc85b1043a3c646cc82071e3e01940228091012a04343db81f68b631dec78c87f51ec6086c1018dff1e4a019402285b103ee024404a8139021a058c17481191eb600a41a582491e6d16c6022860b0a5a16cc2d3806519fe1fd40488095086e09cc09c81330d3616c230dc5c90c3518867b2821d1f2114b64bd871087430ae41508b030ea207cc3a5834b0a5a0e843bd821b15d218847d182248ef714b410e89a28ea30ae415087510ef60e841a58ebc8ef71d44581877b01d22ba23bdd42f0ef656bc4d1477b843a3cbc1a5852c8e231c4400f462181ce18823a8c2b916060a8476080e91be650bc7ad821d1ea51d2e7608f3d01d2001c39d942d1be51cee0db81f11589015614b81b70e7601940038041015a00a402a80908e773b0479e80e91be51cd613f8a290bba0f0a0b2c40102c91c7631e801e828f18b40a3449d95ee0382096c523056e0cec87e8aff11e223e41b891ef246234dc24e812d13211c4e1a085168e1715244b847058172031c06081e515591b4621e85a901a11b1e2b7812912e11b16294956a8bdb14bc25f858e87731e041c28041077106162f681848d1b18746918516826f04cc09b42cf803e18f416741e783ce06ac0e482ff05ee196c4de89d72b821c9c30e92f08d171b1c00f463b8d8a007a2cdc693003d155e1f9928715e914ce0ea83df0be113e629a876305de1d3431b877e89eb03ec07c44958b36007a21fc2c5003d0e2652b839f09ea49621a6c19b11b50b3e25e82cd95ea10f20f7c61321fe18f20f6c1c903de38d431f823b03da29ac13a827f0cb21a443184213859e007a0a3c3ff087903f657a84b081bf007c066c2bd0a65017e2ba82cc803f037c07e805f028e007caac80cd0a46084c4fa834d06e605e45a7928d0392317488288f123de4cb408389c4869b084c4fa801f2ab2033407e805f01be1e4446b433389aa0c0217dc53515ea0342109c141003e15d4474401f85f6021400f8c4d01fa017c109819b019a148c9cc88f123de497c47691ad0ab2051c633880301be1e441ba937309f21d5427d8d37251a2d3462d89310a6a17e43c3401f81fa017c06f82130336033400f80fd2c86132c0a380df06b62af217dc2fb042605b407e805f0336033429180df036a06e453680110cce2c4217dc129023a049c10981070336033407e805f01be0ccc3f382fa866703f402f852301be316c88288f123de4cb417dc59913e9084e46d82fb019a03f40a3880304260c5402f8ce701be038c0c881951d9204b40a0837113ea0cdc57f80e921ed0bee07e814710062be4109c0fd10d5051e1c5821311c2084c0a382fb02e20cca17dc08501be253c06682130f12033c07e805f21fa23e4918849d11da232c3b7814102aa132c17d8b4d16722cfc1ad8d152506259c1f985350a2d0bee0a0921c8427037c4a789f501fa033402f8373066e04c40aa89f3020e0214265907e82f30cdc098807d056e2d820b2c0d1295a10fa07ec0fd033e21ec4b082cb020e282c57b89f501be0cdc0b2851f265a21048f791ad114247ec9098c6682cb037c62e868b2e36316a06fca1302f2143c26d80df033e0b2c0b2819081bf05e42a3863b019a135440684d100be146c17d89ff0f1e125455180df151e132ca948dbb12ce0d341a388031ad236841c495c081bf05e426a880d00be151c31d80cd220a23b48d684951086155c2a684d909b6142c50980df0c4e14ac35483712aca202c3c4821313ea1d34382463b83362c5224ac085020e017c0bc84d5101a4ac41e682fb0da21cb42ab854f0a9a136428685031426125434686870c761c2c4fa92e30ef625d2385ce1f0f0618044e188028da32b3c48042fb80be05e426a880d0a9e) (q (ReplayFast.packedGroup 6 0x2612133c19911fa08960dd81b904c20894117c34506864022112c1bb0372324413040eb99a20d0c0754221858a086e0b782e6842301d416885bb06863b5c0728e96841f3bb477486d91dd5081e37b84a7088901c62ce80d116e601c2102c25104c6069a101c1ab0392133c090873f0cfa1644a0e41e390be0002031c7fd00c5076653e91fb1465071e02196de834311c43d141978ede0e140a085172606565c29541878a9215442fb417f853a09da052c0a50789018e1628531098a18f438b87150ca61b042a0877f121e018c31a41678ec6071c3c296df0a6905961ff80d082c7072400341498dda17a423e857127a1046632e870f003d04560c394148153132c01540998a12144c21e40958a6a10f2031c5e7087900ae7c780039ec20254425916f0006015401580631e2e3cd40fe8f23051a3e2c14588671d8902560318f17012a27347c0400380563cd4112834500063d1c7bd809905223e2a04cc0631e2e02547c0802b035a212c79a81e305123c8a001c0630056026479a8225056a09dc13a80a901f64a4c08a8803068a563c00184cf2d9504560318f17012a3e042ed803f044a1e7c1ae409980c600ac162805504ee02647c786eb00050266031802b058a09dc37d8f8e812b018c01580950132041613b848904e9026604a80fb013221b4413809508be018c78b802b1e6a031473e4099812a00ac79a82250132122473e80a1048e193c1a281051f15026608a8f88812b026401580631e2e4efc6fe8031012a09dc7c485d50916212c8b7811580563cd4112942b01460d14762828f1ef5025604c93bf1bfa00ac0318f171e6a02541358e7d01ca3b141458f23074e0a4c7c54095813200ac0318f4704ea025402689be813300ac0318f171f0e173c04c80551e8e09dc13a8095122e179c244804d01f24ddc0e08f8f1f16214437593d1191616a49c881148133018c0158f35044a04640088e7d01320d147bd833122c637f4072828f1d8904567c7852909ba018c78b8f870b9e1e7c34287af0da23e341ff87370e32104a04cc11900c600ac0088f87058a007c04c8cfd034e121c2f68f8f100604543e88848822b00ac79a811504490466162826b1f12007c7c386d91f1600ac79a8225052204561a28f7a8133018c78b85cf044a186404c804d04d63e2407d80f907d617ac26e8f8d0f421ce443e40998056018c78b8f35002239f42f393db10a220fc04c845f062102660318f17006e03e41f48051008e137477c8dfd00fe0452031c09904c6018a082c2911ef5018e0158225010e0ba403140999e8e072404a402b8056041408c801f058a3d1c4ce84a9012a0a7c04c4105805639f478b8037020a0a14129828705023b147c48f8b1e46175451f8f60820b00ac78b8e7d00aa3d1c4ce810515960a5c7bd93e91f163c8c42585fb22fa22447b041198056093c12c8f4709523e2404a82351879026612c82350a5900ae0a48f4700aa20dc7c482571e2e058c01595a9109a21cc08c829f073202620b1c5ff02310526142811984a23b1402a8f4713de025412b88371e2e3e24ad3884b109a45f443981191e46016ca0181dd1f163d84184829d1ef50466112822f1ec23e1c61e8a68813301540b182be812b015400380fb012a02e404c80a9844a0e547b04095812a02a408c814902c709dc02a82251e2e3e241c8835b0baa3decad38855123619d4324829d1f15052602a809d1582025400380fb156e247447c9231023202a413b87f5018e030405c81331d8a03b414f8f8b052e07647914133819e0fe208cc095015209dc00380c70182065c1cc40a980aa001c07d8095013a02e433388370152007c15e8ac1156e24742ac8f171e6a23bc46087ff08de11342278fb281530154003809501520436946891681533c5c7c78f810df61bac0d685db1f0e02a47c54095800e274c7c48055000e025405c82251ec20e5407d8099956e0ebc4b98b1b10ca454c9054095812a3e1c00380c102fe06d41fc8055000e03ec11281b5013a3d841ca8ab71582247447c92311f1e03040bf80b9019e0264076877d1ec2059c43281491df2275c0948164813b15a4297858e813310ec13682111ea9025604a800704ae3cd204ac00713a6184c29680951e46001c06082a50c1627bc1bf87be812b192c04c40639e6a0d2c7ac405580c6015404a820504363c7a04ac06300aa3c741048f3e80c7043404e81f90232007c099809504ee0b0c2f181630342088415d806319e633c47a841638406027402a8163040e1de47a84203812a01547938f4b04063d92103c09d026604640fc810d012a09dc2f1801f073218041e1843300aa058c2cb8f4f1e8a1e845278ef505d22c0a0b1cf2304063d8204ac119003e0aec0fc809513a6083c79f4095813a17740998119021a07e413a804502c633cc10391530786025429c80630c09081e04e84391e8d058e08c82068267046400f82bb1be1046602a81191be237b41018df4823307e40868055013a099c37d86f1058604647aa82ac8233027408681f90df6244416187f50de20154156943504da025409981190876058a086c10d04d2083c91c8f1284d3043410780551e3d083e02a82691e3a083c7864269840607f4788426780aa269a110c055013a1df44d3421182322dc20d8c61d012d04360fc810c80ab027403b805503f2011411082110362) (ReplayFast.packedGroup 6 0x241278e0904a2375401b80a714e205a605f809f050a37720a4c06d1c3a00241278e0904a2375401b80a71c8a1754245406d814e391412281691c1200440a485eb00da21a48a085871bca13a423f8e4080db029c72294111bba0c9c03680088293029c7228e3f1c8205a4004814903461c3472541a39c863824004801f0db2391c14682931c2a082c7308ddc82d305a419340a78012099400480a704a63872053c0091c1209ac6ea80a10346390c05386870ca6195432b8e472812460c7208ddf04aa0ae2053c0090dfe38241358dd5014209142f2817b045e1a74723845f014d068e704800904d6375401b85e502f6173c24580091c1209ac6ea80a1048a212c429916f104e031422f8e4b0e061a74323824682f7086c72281491c8605ec70e8e4b03461b64723800904420c9a0edc2911c79068e00481a3003d05ee7228e4b001205ec0d1c70d1c8105ee0a48e430012007c36c82871c8d05263bc8e4a80db0d141478e3c801338940a481a31c8e39040048e450db605ec00f40099c82392c10881491c961de45ea80090292390437e8e4b18fe1df43bb806d090a012430f84230a2e03fc0b680c10fdd01b671281491c82392c63f8dd507ea039c6ee818900d900260a48e411c9637940ed845f090a11f46ea8e3f0ef239244d685d709c2002422041db83b6379471281490346391c72086fd003e392c15d861f085638fc1268e09115609c470e8dd50142502443488af1266081a126c2df040f1de472441db857e39020b4c2eb049905267208e431c4a0b740b482f1003e096436e8e1d04e2391c7258dd507ea052407380a10b1638fc6ee85cd094e081c265845f17b105a616e8e4303b605a471282b71c8a1b7c00f83271c961bdc72382a7190e2092153ce45064e1e84724832705d638cc1a58343054e387215fc2111c95076e7128e431c8a1b7c00f82dd03b60c2437b8e4a83b739141908e250dbe007c72586f71c8e172436f82bf03b621d2190ce451c4a0c9c1c88e3d0642375416180e705363772190c6df003e392c37b8e470b920c9c12b80fb1c3a0c84483891f280e1be48844321918e0d6c88542dd9c863894704840705ba391436f801f1c961bdc72385f50c810c267128e431c8a1b7c00f8c411be90b767128c7f05ba0bc400f86dd1c8e392c0578df50066162c3e787ab10050b7671282dd003e0bc63808e4a85bb37540738ddd0dba2b2c72342b9939a38fa153c2951c79098609494e2845f0c9c70e81a304430a4411741c5864e214c42a8827123603146ea826b1c8a1e844fe41a39bea068c72081c5015e31fc019816d102e133417f41c59c4a3904379801f034609c47228e4b0bc606d40e2860105760af41108779156e19c4409890c849b0d2c719422f868a38f2110ce410de6071472593130423162c6fa41c581f6068e7128dd503460b0c14f8220834739041088ddd053e071410f82a7034508860738ddc84371ebc72542119c4a039c6ea41c58bba1ba49e88e410ca60dbc30084a724560bc43f582d0834738f41938259032b0d1470e417b8e0e392a074cedb01d2392a0b7cddd1c3a219c7234163a0060f4c33240d98e4a1982011c0e30045032610d80c9037204fc0d140c98192067c0b183bc819305bc09380c90046086c06c8623036a1c0c008815510061ebc5ea40c98046086c09f82250b3e03644eb402380460b140644111845e0982064c0c902f6020c26580230222086c09f894f04660b44110808303120a4c16a8b5301563e3a0bdc11102df05b42cf816383760ae2011c1110192086c287816302da01242cf817b038a06d42de85c12d660aac011838d0d861e72011c5bd004611742db96fd14b1058e08880c9043604fc28a85130a1e14244a7808306de09d4027867302de132c0ca818902c5065613a82c30bd227ac4f1917701225b7c11a86d082df044413a82c3009e086c09f894f02de062417481950e0213044f14195845e09320b7c16304e9044610d813f13aa06e41de859f019202d410d813f028203fc287894f032a05c42a983bf022205bc162816f09963acc77780e50466399a0b7c16f0499044610d850f019202d40ca81710aa603fc0a083bf03720ef409f894f02220b14265823305a2167c1084233808606ac04841118372167c1de80c9016a086c28a85130a1e14240888043049219ca088c9db09961c0413f804f022219ca064c21b027e050407f850f019206ec4eb83bf046505be0b7834305b90326064821b027e089436a89d685bb350c754416f9db240ac0738e9881931b54064819505ba05bc10d813f13ad0b760648195033e086c09f814101fe1454289850f0a12253c0d586d5024e0b140488673296606d406f426782fa088616b85bb068a211a064c21b031203240dc82b88437086c13382208437066410d8061129e010cb6f85f92a1d099e0cc821b129e010c0c9950f02da089c11584ee8443253c110821b0332010c0e4950e8443086c0cc8043129e543c0d5823a8437064c0cc8127023a088408e812704ce064c0cc821b03320b74b0a8199129e0a2c173887f0356037e06f8bd50ef2082a06fc0e11352266c06f8962847f17e411f42dd836a0b9a16dc63d097a0bea168c4cb03bd0a8e4018535222501b63be87770c0a01b2136c5370b3908be1178c9084cf049c1334269a0363ea47118fd703fe))))) (q (q (q (ReplayFast.packedGroup 6 0x10741628285050e044c1f383e1015e0832089c069050a03de141806a816701a412481b90346014c1f283dd081202cc26580f70506095207bc1a307ba10a42b780f712e21c6cab540f7834610ac214806904920f942048837023206e426a841d2ad61dcc33940b383460f741f283e300d210ac20e842d0852014c16284bd049210240dc856f016609fc08f8701005203741d940b38166092c0dc80f70826044c31a8610822715bc124824b26a207d207bc7432ad502ce16288370232092c059806b0fa219ecab540b38492092c0dc829701660bf439283328167104c3b2861080d709240dc83da80d34a34029824d00d201ac0d1842d085201dc162828d0522132c06d82a701660044026847f063e281c2d589bd002e1d9caae40b380a6093426584a100ee01ac135811329c61fa42ba860880ef09dc48b827480d74d7452886ed04ed01a6029806b058a08bc029824d00d60b14265801f00ee06ac03481a3083a10a425980b30b5e26844cd89a9015e1f042ac80f711e902ce0d1841d00a6093403582c5099612cc3138459294610a405980af07ca043631a8672816702cc15981a3083a014c126806b058a132c2598449003e01dc0d5842b085a10a41e685c70bce17ac1f18011030e02e408681cf10061f543c241cf861e43ac3d0858d1faa3bcc7ff856b21d904365a48b3b06f6004a059c1a3083a014c126806b058a132c2598551003e01a421582890166179c2f581870156432c86786d9219902ce0d1841d00a6093403582c5099612cc14480af07ca0952057c549268e11fc4b8406b80a609d4086827680d3014c12681a308520dc403480af0166133c13b8275055e0aac13c865b0bce245c035812b22aa1e6400240b3858a014c1178371015e014c12682c509960acc0db80b2815f01a41b88053049a068c21680af058a0a4c265800509421b4c40182a7057102be126827704ea286448b8113015e00140e784d5063101a61b88053049a091c034827704ea179c3768a19122e044c05784cb0552190c2aa856c80d3091c1a2837100a609340d1842b085a0b14149828d0996128436982a700d2200c15cc57501921a540cc86090fd204fc53540699f52388c8128ed11fae00c402b8068854f16bc00a8261a51a45a2123c34506e2014c1268077034610a412381ab04c216bc00a91690f8203da130c053049a0b142658371016702cc008804d04ab0b1411786ce8167098413585e7058a132c0d1841d00a60954059869c84ab0b141178458848f014c12681a3085610a4267827704ea0abc15582790cb6179c48b804d00d6266409591d90f3240147d4902726ee4092089c5e70225082e3f489710aea02aa03bc053034610ac2168077041508be14280e3049a132a03bc077034610740db8247058a0a2c146828105121a5412a84cb158e12cc535870a841b12cc265407780ee083411781a3085610742168053048e0a2c14682810512095438d84cb09661544580826b0ebe02ac1e5425580a6093607d847d0021091e0d1842b085a0916029840680ef08341178053058a01da106c22f034610ac029842d041908be0d1842b085a014c105816d00a2014c117827f0d8e157a117c289019108369d9820d1039088611e8006843713549a3834082f709fc2f3817b23ee0fa20d1c21b044208bc0d181c580a607141f483a504fd068e117821b00a609140d1804d0182076c2d783a504ee28440b688bc834708bc0d1822127ea086c029827f0bce1c0407c804701c60eca122c56f0bd62a5c0ed8970845f0b1410d42218436014c162853c8437068c02984450c3e03ec23e853d00220a0c14282872702375a108ccab192a039466641a38346179c23e81db01f215a40288970840f3ad477880e51cd1068e0d18a970595076e02684f4838b013407d83ea834720540d182c528ca043c1f580150eb5068e029853d04fe013407c83eb0bd651920cac44b08da170c235417b81f20134589416f9bb6007a08fc11f12e1036628b85530fb203620b4c38b1005014e0298418817f18b420940a795120d6c4324053839203ec0538007014e014c2f7869f01f61a0c0da928d07de021417980c9031601b44008634814f014c2f7869f01f61a0c0da8265049e236c4cc928d07de021417980c9051e062c061806d06ce144431a845505121244216807280db1e1420f8516806b105c279841a8013002405382631baa0994722824f1c3a192c0368e49064e1e8405089371c7e174436b834b221638cc48c82e9104e379401a80bf08be298a053c009058a0c9c0368e491c121764004801f014e39143d081691c8e192436c8e431c8205bc70e82511baa00dc2458855123619e422f8a7104aa4894215805123d6187a0b7c01f014e39140b48e471c821b64721806d1c920c9c7048009056a31f46408245002202e46c08e3f139a212c0e2916f08ca118443380ef06a60d44419854482d300240ed832700120a1c0ca40a7864e01b47248e090bb20024129826b1c3a375401b848b109645bc053822102dd029e00482531c3a38240368e490bb209ac6ea80370916212c8b780a100120a4c123864f1c8d01b6053806d1c3a0024128817b010e1fa47208e4b0e1a162c353880282931c3400f40a780da387400482511baa093c70480370292214c41380a70e36117c0b440a78292214c413806d1c3a) (q (ReplayFast.packedGroup 6 0x3a0a05fc21704023fa2056c79107110146003805104d60a0414482c5003e02c405985e1015902ce57090c1068a407c80e86d9204102b602880fb009a098203bc76d00090146003828105120a2c02681ab01620144133943902b600aa028c04d00a6001c14080110bce008a026c00701620134023805105160a24140826680a301440268077008e001c16280b100a6077c276806f0162011c0ef80531fa23fec08a90e280ef0134041406f8e161fa41a085530aea05a410540078162014c003806300de011c0d188f680df014c031800712be02c4031852d017e02cc34f800703f2014c0db806500de16cc0f980772a6202b413a859514d502b60fc869f00ee0194056953080df02c4059800703f21a7c05f8053099e06dc31a80dd00ca104c0fb84d90a2e01bc0fa814281bb144c285868c817f018c1228006815b20dc34d80ff004501de02984db09aa1a6c03b4097870216a2037c0b1016645a407c852900a6133c0db841309b2018c00381f90a261454037966501a20c94056813d04ea0b1c23c406da76a17da031c0dd016202cc02984cf00da1c2403184d509b20fbc05f406380a6001c05880b301ba01b404b8103134a1de426787090c6a0414124806307de22f418080ea80c702c405980dd00da1c2402984cf0206001c0318097134a1de4316863d07ba096c4018113030d040e05880b3000e03740368053099e1c2431a810504921a7c0fc8433279a13540818413036218741148d76820716cc3e683c2812f014c2678709020a092434f81f90162181c14b841301d6019421993cd0052025c08d873d23b503ae07d89da80db037405880b30d3e001c02984cf22d203e426a862d01d606dc31a84130e7a06dc0fc805300da196c43040eb8162001c029970e81bb001c0588053008e01440d1805d1349018e05880b300a6133c06e927701d60134028827f02060f84031869c8207040c0bd856307d1040e298805d221903ae05880530166001c0fc80dd01d603e41f7810506ae135412483c30c4635da075c0b124ee014c26780b301ba18b40318413020645a458991350e7a03aa081c41f0a62014c26780b10166001c0fc80dd0c6a18b420984d90a2e041412488612e1d03ae0b691ea81bb06ec0dc88cf00ed01ee38a816e804726644b84007800e04ac1558249056209e405880b300a6133c01180dd010a0c140c4807b01d610bc0ed86c707d103ae04280b1016614b441b89710ade0fa429a407b810a02c40598053020645a41f4804d008e09fc4b883410aea1a7436b807b02ca08f40c386310d2203840be81cf0162014c20a84d680f702c403d805304fe181420f86fb0c62145c39380ea820713542b7915512e220dc535867f020614b2095c007251a044e0298077049202c405984cf0256044c02680fb22d104ae0298077037202c40598047279a26641f79169117610c407d86350c3a0d9a089c0b100a609fc13a88370536276a081c1030c0a22d2003c0b10166014c0d18007052a07aca1a8053099e0a5408280b1034603e403b852909aa09d40db865b133204ac535811305ea22d4081827283d7014c05881a3000e0a5403b80b3020a03e42948275099e07ac32d821b22ae07c4303816483e313540db8413041a1c7c0f89664841b06dc0958a6b03ee04f418d898083d70a840588053034602cc14a810501f203f403b84d5036e133c0f581e90826196c4cc812b04de044c3908552834701340238275052e276a003c1a3016202cc4cc820d12e2014c32d81b7000e07a44eb400780a609d414b80b1000e16ec0ad9438841b02c4106821b82da00aa106c0b1016603ec8b48053036e133c8ab820d03d61caa106c0b1005603ec05880b322ae45a426a81db0a5206dc02984cf0e56183c306860702ca120ca1c41f5849204120d1c1b7016202cc02984cf06e2068c0f58413036e02c4029865b019202140fa804d22ae0f6c391839a83eb09fc13a8971052e15bc8b189da83470dc40db80b10166014c267865b01922b1c0428305034607d420981f709b2590c7d383c109dd07d61b8860d03e61f9407081cf86e60de446f41a3810a06dc2a5854f0fd2044c02681db063e1c84311852904e6104a0c3c4ab136902ce2f385e10a5902c60d1842b002e131400f80b10166162c0c38951002e02cc2c5858906be0b2c04181a900a21fbc2d7928d08fd061e00b80b30b161f2c02980b102fe005c3fa83bc82ff0a440bf40b3834610a48f280168163005c04181a3002e12fc08f8569097613142148053122e20dc13580c1016602c49ce411f8bce135448b821a8227455c4b840b3922e05b423d91550f5a34b2058c4d5163234b2057c35b059101ae7658e1101ca3a02034c65308b1005e0d1842b083a10b4214805300d206e4089853d00d60a5c00b85e7106e086c11080e30312132c28b87010161005e0898053034610ac034806b0a7a0a6c14f80b304fe0464026831f002e1d7c05584bd053606e418982e709b6198a00bc0b300a6044c13f847f0b5614f418f81a300d206e420e84290a9e09fc4de80170ece145a035c06900a6044c29e80b3034602bc8b485eb0b5609240dc841d085a10a40358295140e26f418e82f680d7014c0d18069022602cc29e806b015f1074216804d07ce014413f83b3015e1fa438084cb162612cc3d8829d0c11044e05980690346) (ReplayFast.packedGroup 6 0x91e16d801e848b1b5c26540a98dae02a2055c6d7015508fe36b82d080b31b5c02c423d8dae2c4a0bbc6d702ed08e65d2801e845f131c00f41258dae0492114c6d714b1089636b827c8443102c00f421f8b7e007a10cc65f003d084636b8d0c841f28a400f420d8d7e007a103ca15003d0806481801e83ef1b5c1e341f58dae1f720f9c6cd003d07c6466801e83d71b5ca6c41db8dae45da0e7c9c7003d06f6318801e836f1b5cb654025804a007a0d8c6d72679069e36b94d683471b5ca8341878dae53f20c2c6d72a01060636b912482fb1a0400f417b8fda007a0b7c707003d05a6380801e82cb1bdc00f41438c7e007a09ec3a5003d04ae37d801e81bf1b5c40140d985de0e2c11240c386b60c2a053c01d0c6a187200cc0830031028604f96c080d701fc04080a6809f2b7c1ad8a7a80332b8c058808500d6059406c80df003208e42b980c9031606340508437087204ac0278cab199a00b409e404f8032037c06c806b010a03240c5818d0ae6028421b8425016205941c58517009e0b0c24087251051013e00c80df01b201ac042804f0192062c0c680c30ae6028421b8425087202c413282910c061d1c1798533021904ae40187d51c250286058816504720284301826507661f4440140a1816208e400f845f01420ecc10882650aa6297422a8143040e0a440954143884610d42f186350a2d04ae36c85c9204e435c2788eb8814302c40b2823902d101ae06c812b069a021406f80190ae6050c00888db0192062c0c680a102de01aa050c01108ea08e4058845f084a10e4021817b0a9e0a8c7e48e811f523f4c05085cd17b105ee23a821f0902291428684d906c2057c3eb89aa81b32b8c0428019047215cc05880c903160634141838b053a036413f816510060ecc21c811882cb0bcc3fc40d987020362095c1bd010a00640b2812b0021059646d8085019206340c58143003215cc0b280d988ea094c06c816f8716057a0b2c085019206f4141827e828702c43a487f881b30ecc21b842502860362095c1bd034e117c064838b0256176c970412b82be02c46d88a83203612041a588290e5241ba06fc34d003a00540dc80df110a024206fc1b5037206dc0dd834d003208e4058845f0256037c002826904322bbc1a5898520dd037e0da81b70a6a08fc12f85132c0e037a095c12b0ef22f52095c019036a06e42e081b70b5e12d411c80b108be001411282690256229408d412b800a16f4915811b836e06ec577834b1fce38e474c83a720e5022631b8634807315cc0448329030900661a6811b088a04ac04280c9031a00e402196df29ee00648a941439956333409ec0e71ac1006600c8409110904ae01c85730162046c222845309260e0404380432dbe101403084b302561b4c0af412b8072021c02196df00c2597401c811b088a114c2b9915303f202c4249801f08be099412982371f2a3c6c79d83491cfd00e646d85730162046c222845309260e0404280c9031a00e40af87d10fae55a201cc085019206342b980b10236111422984930702199c00f845f000a0d941d9826504a601ac09586132d0204f46ec8e231cba00e406285db274a208a09ec07f08ed04ae22f82070256185430c83111d5610446ec411b81621a4c04282c504fe0b0c1b78ae30ae64b4c0c080c9031a0a5409e83b30e0e15cc08d413d8d2609fc09ac1c922a504ae80d8a6f1c45046e1b382f309bd045656086a112e5044e0298b0e820b151c2a6848c81ef03dc24740ff8a6a051a07cca010d2603de029827e81d713643bc862d17aa104a04bc57301f61a1c6ce406d8c3a5b7a028c04d000e014414780b1110501360038051050a0a3c02680b100ee025c03680eb162e03dc3f987790f362f540c381891aed03de058800700a20a141478077058a007c059826b00df032403740eb800e0144142828f058a007c05885e70bc202ca04bc007058a01dc4018051051e0a1402980b1034e013400f8097016609ac36395ac812f1de4a5680c9117901de0038051050a0a3c058807680db02c40154051800e06ac026806d00a25494048405180a602c400381ab009a0144075806d058a03dc00c801d07b60a0c1c580f901fe025c4018fd11ff63bbc403902281ff007c05880530fc6004440180fb0b5103e603680070356014c05882c500a203ac02680f7003200741ed838b003e15fc25280971006342207bc5e108664f341e1915309aa04d46bb406d81d601440268007058a06ac05880f901fe03dc159838b0056014c00880b1031601b42f0869f018203ec0ed816d140e107cb7481038eea145a036c5e1037616dc56983c30a6a1ddc4018779083e4c0c03640f7809a03dc00340ff80a2001c129826b0162014c0ef8857108e037427680a281f3014400380b100a603e4135825303be351c42b884701ba028e54e80a3014239c207cc00700a202c4162801f009a03e407581df041e1f8c07289c90056094407d816d056645a41c591f7100503e607f800700a2014c05882c5003e351c07c80eb0b8e0f7c168820f01ca27241288103020a40847fc88071f9d041636c8fcb0cee3fd2081c0b100a6407c7fb88071f9903fe003805301620b1400f81df041e03944e4802b02da076c2f582fe81f3013405884b1095e03f4ae58505080a116c1f580f90b5e17ac18b40eb816221e206ececd01ca))) (q (ReplayFast.packedGroup 6 0x19e0a182132e2607b2028c767045d009e007801d825a038200bc2b7018500562ba88428027030433984db14d5003e09d801716be454c29a871d001e024400a80470026007407f80270f0a1cfc0de40278276005c5af800f012210fc488401d8026005c09d8b5f001e02448a9871d0a6a10fc48881690f0d004e00b813b16be003c0488041002a1d943b08206801f001c013813f002e01840cc8371251a2d7c09d802503d203ec00988ed11f246b4453800f0eaa4ab445c8a89109e2aba007c00716be005c0328067027e003c946813b22a61c7429a80250a2e007400f89671b6610648b191691a221d3405f81b31511007609f813b002e2d7c8a9853500ce145c032801d0e3a1e143c3874d02d205240b288bb06d2103417982570681009e00e801b001e166200bc017096e14e4194811702c1005e003843f0276009407d8051002e4f1c47c9231012a2b5454482b71472020407a8e2b016205a40b78e2908d2009a04ac00701f6005c9e388ed235a014421f813b03d2248c04a80e1154a0adc040928d038a323c5544095800e03ec00b8051087e04ec0508a7f1f4e033c04a96431501028615b808106b60fea00bc00700a204ec01281e901f603dc47c88a7002e25dc53f8ad5056e213c55283850386069428d83751a3d005e02880fb004a091c07b88f9114e23bc46088ed11961c7429a843f027607a42ac801715be2a24027825f07e64a0c067884f1f4e2aba027c007079a10640ca4017800e03ec2ac8051041a009412380f711de230447691ad0e3a14d421f81e9124602841e68419002e06540688aa70a260fcc02740a180a207a407d802501ee23b48d689230e3a14d421f813b04be144c1f980a7009f581c07d855900a2009412380f711da232c21f813b1f4e033c9418a81056e013c05040a781f61564070896b056e029a028c007004a07a407d88bf117224743c688ed119646b412185350e3a091c53d85b50d52014412f83f32506033c7d386a28487001c07d88bf0276219401288b9087e02049468a270ff60f3c0e28e5d1cb208e653b81690f42396a110c007117e0d6c56a413b8d1604ec01ac21306de050c0e48203047600d406441938a6a022c200825b002e034209dc007044214d40a1928d0d16022c11c831f0326145409d80990f0e05a40a487f514d5064e0a182430326064421f82a1039208ea121c16d102e080a11cc2210a6a08de5ea81e68443050c5af82058426031c0e4801883d307a45af81cf112907f60bd912e83d32d7c0e781e9004a2bca0f4c00701f607a40e78ad7123a23bc89c8a8b0426262c2ad835b0f1e46fc10295d083d3001c0f481cf15ad07a607d82b70ab610fc0e7898b014f0d6c050c0fb123a23e4453839d061619941b880b102d2029c38280a1000103ee1068b5f01f6073c57640fb800e08345af81e915562b440128aeb0ac2227c4bf843f03fa2a1407d91850606081639686670396050c21f81e70392006429a41fd96be08340128aeb113e07a4555892312b6229c1bb8477072d07a65af820d004a08e4576889f070a10fcb8c8a85056e227c23b87a883871d9c0a0833d0ade0324a3588bd0986014209bc0e3145d044e0919685026e021a082c0070ab615644be40eb81d601ea07dc20d004a11da07bc0072c02272a075c20d0c760132062c51d25fd029e541814914e9006600c8242814311a4251409592ba3452042c13d088501ee29a82ce806b0a541138220803f454c048840108790066b6f81e90475001e00c805100a6001c07d82050106028404b859b02fd006600380fb040a0064247859b102a037c1c580c90d61001e07d800704d2006408980350d623acc174801f0d11001e07d8035069a020c36a80a1010a029c021800708120a4413a4007800e0064026807b0356454c04880670129029e07d800700320ecc148804d04d902860648084812f1f5c06f40638526014201cd06106161e8482e40078032001c07d809700c608dc05080c5086600e4082848f0d62177402180a70121031611b80fb22a61ac40ad88da814310ec29c915280c703ec00c8063006a0b5a031c03500c6001c3bc826f05fe018c3bc8bd50032025c050863701d61ddc3be80fb13061a5c35a89d68143001c050806304de081400c81df0ef218ac03540a18356001a031c00704de006419190891fa2018c77780a103fa3fec14082890ed9028600c845f01f63acc01b80a127d1018e00c826f1fa2117c1458ffb03fa03ec75993e910a6209c06282852045001e003803581f62b8c13086b0800f001c00c80fb1d66415c00fc0191229001e07b85dd003203ec04b836f000e09d402981c3020a1ac446d877d04f209844f14007800e00642b980fb04e61234031829f13b5001e00c857301f609cc24683cd01ee199c00f861300ea10cc01a925f124e1b84354800684e703dc2ee80fb06de006404b854d08ae2c0438582730efa09e605389d684e703ec00c826113b5007e21f801901f6007a137c01913ce044a134c01900a60be2130c18d019108161c0801904c208144e7811300220a1c0284261870203de00c80fb01ed006607d801884b717e407cc40104bd007e07c801e845b1b5c116406f8dae01ba105c6d7041507160e2801e84ab1b5c9ae40098012007a0f7c1ef003d09361dc801e84931b5c30f410f8dae043a0f6c1ed003d) (q (ReplayFast.packedGroup 6 0x4544b983cf0a6a1c7403281fd11bd01960078009002e148c012810502e500d601a800f0012148c00b8025020a499c47891ef009e5c0c02880650e9e2892032c007001e00242918017004a041493388ef11e247bcb8180511566013c39689dd13c223e4918913911da134c48086a10ff6042408583cd07aa01ec51981cf157e1e3c58287a3251e5a8c335846902d60d1c3578c8d2646034c3ab88e2806b003c0048017004a0414486807d25c62aec00381410ece002400b802512fa285c0078523020a499c47688cb2c860e147d38a1b0192070c067844b13ca34642c9849b0a6a02e41f987128013013c00b820d00ce001c01a804f09ba0c7c032800900ea005c1068aa10e5a003c0a281ef00f608148a94035800e0194004804f011e1d3401a930f00f500d6004800f028a00d48a940678e9e2882032c20d002e019404280810cce0024507804f001e05143a6873f0e3a10fc01a821f03e2081c48887732872019a032c20d002e021400480a1087210dc21280c70102199c507804f0e9a1cfc21f821f03e21dcc009808b00ca50d4560825712bd0286003804f011e0c7c06380850102199c0048017041a283c00781450e9a1cfc29a871d028e104c00f82130392159c100408f8e9e013a042c04f0e9e023a040c085014202e404040a18d8e023e0038009001e05148a98213041a4fd400b8a2f154228840e280c4810b001c00b820d1542013c396808101721b1c510855d010a041c4b8857513ee023c3b885350e3a07f43f0878d0f46495c4a0408f802e08340048a0f02820932042c007002e0834550855d001e147c517844b001201d4027872d2682223c46884fd0262232c44387708103001c00b820d154228bc225804f0e5a00944fb85610f1e0682004c04f0e9e001c00b820d14422a84027872d001e1d343458ac100fa07bc004808522d20202042c00f00fa39a40e983c88013003c00b820d0d162b0403e804f0ee6002419c822f0ee102060038017041a2a84027872d001e1a2c560807d03de1cfc3a68a0f1cba0f3c1c983ff037a087a027c051009e005c106808101421f82040c085001e05140bd808122a6001c00b820d009e023c5108aa1079e003c0428ac100fa00944fb858d027a0fa472e40a1841a013c00b8771010a2b04007808f14c22882042c017041a013c507800f028a072410981430d161a5c00c808b0109023e09488bc809f013c04785ac809f023c0538025009e0284007807f002e148c082926711e247bc92f82ff020e053407584f70426461a047c007004a013c050800f00fe005c082805328fe03cc87b808f0262030c55940f3800e003c2918017004a041493388f1009e02840e4805328fe03ac08380a700fe002c8f7925f11de1894445821901e620e44868973079e331c11c88fa81e7001c00b800f111601fc0708a25079e23ec8e6821d1c5103ae003800f00fe47bc29180171ba205340a581311116030e1e78a24814f013c007814522a60724075800f028a013c061802b22a6029c521800f028a454c109827f025608ea075c00f028a005c02780c322a6084c0fc905701d643947e885d912120702061c04f001e05148a98213014e030c075820f0475030e003820d009e4fd431d80c281d7013c00781450269030e027800f028a031cb6f80c322a603cc11a80ea81e7013c007814522a6029c012807f002e148c082926711e247bc92f80f30c2613dc51140f3801e148c00b810524ce23e491880b901da033c1098119106e0ab2061c04f001e05148a98213014e05940b7816912225b7c061823b01d7003c027814522a6084c12b82408187003c0a29153042605a42e240a7801e0514032822714be5b7a050d719000e013c10680a12c864fd2027c04f01031d8c0bd85350e3a1dfa027c007018610fc0078523002e0094082926711de44e446088ed235a1b140798081157e2acc4ee89e1144a1e3429a871d01d628cc053804f0b6a126435786ad06560d1c1b895d1160a03242e8872f0b46169448285ca810300940078523002e041493388ed235a47ec00b8081145503ce00b882123f62aea061c5350e3a387a040c007002e00940078523020a499c4778625157228d404088de814f1d543c240a1801e051403f8095a2a6077a033c007041a1c4430883ff08064fd200bc025002d009e03f859c802f4a3402880670142005c4fc8095004d019e0078017041a315c28f80a117be001c1068c49001e019c5a4807d056e590c7d38c53019e03cc2238a0d105d028600b820d0142073c0538c64817f14d424a40a7801e005c10680a118ae147c533837702f202545a440a1800e003c09883370a46339c93388f123de054c03a868b000e003c00b8131066e29242918ce724ce23c48f78d3701422d146758b50814314d40bd8495135e13e200bc0a1001e591c0e780a1002e003c0988337041a0d6c3c79213232a22845a58c5923de147c0a980750d15005e0078131066e083403e82b70c9a0d6400b8c590a3e0dcc5b040a180a204ec07080a1002f10fc0bd80168143014409d80e1056e003c03e833b041a029c5f080a10f1a0e22053c12d001d0286106837517c1025604a811d040502560a1821303921a2cb89823b00ca021439f8a6b04fe50740de4085801e051434b8d072dbe29ac29a808504fe05f43b44081839207cc68386990d79) (ReplayFast.packedGroup 6 0x4a3407b810725624414479892911e247bc92f88630e621cbc28d855b01a6184c46985f925c2042c0b2821f00fa4b8c00e8227044604bc0948a1e826b04d409dcb5f00cd04d608581650186441447c9231028a087c03e820f01ea1d9c04f80a522a6092473340a5a20a23cc49488ef0c4a146c2ad85350f061e1c396861309c6007409a8bd8807b030c94680f7220a23bc31288ed0a36134c2ad8577061a4234844813502521e84122824909c6139c8488497007a4b841eb8fbf116222bc0e482eb107e042c8319637069e029410f40e981d204ac84640e981d240cc84681431b0a362418690890162420ca5d846508c2098c1288fbf201a00fc1ae834503a103a6846813d0276422c844908f0492095421c80e883a30d4c1a888dd073d071e460812b0d66259423741c18c3a01b40e38b0c803f28ec00f80071b6906b60b881da81ff1794267811881670614128838701662c5c0e04041808228ea02bc24901fd00e62f2811880633ed413b824b1daa41742ea830b1c6200c402b81ad1fc62694879884b22fa0ff40f081dd20be17cc14e904706860dcc81585df00720eaa0d6c24b20ba17541858607052a411c1a1902b0bbe00e41ae838f2065039e29791e4806f02c412980e7035a00dc14c8fe2806f00dc8c441ad8162039c41b82531d25039e41b816501ce3aac0d6884b22fa074414c8e848293058419d807d071104e63a4890e826705540274115a05e287433240ff848a02c457a839281e32bd4122400d8aea0b5400687a70172012409980f081db1aa40504081819225c405c80c701820794078405f871600d6064870512e1003e040800f006a2d7c066805e806b020400792a90aea033401a80978d1e02169468234806b00d44ca806481030204007816101fe02fc2ba899502124aa44c480fa81032584040968d0109020600781610f2231b41d6805f01e60b02007c00f0102025c076811524aa042208ac5752c122652076c0c5075a03aa04bc081001e025c075857501da265204bc081001e025c2ba80f3132d025e040898f01ee146c09c960902c214e43b381230e92387c04d87450ebe199c29c8e1f0c26090a040c00f16be017a007c00f012e09141248af5045a052407f928d046a03dc29182d911de18943b380810a6a05040968517022a151c2fc81930392185c421801305da0eea116c249048a08b429a874917aa387c31686370aaa1d4c3af422d81da031406d812d01c217e40c989d70405025e57b968d0291002604b8008823f08b4004406f80de0022059c0b30011001e003811e815f02bc004420b8416002212ac00704aa0022139d3150011092600382490011043e0048007021d091600480070489033606680088153002400380a880e3001c03840ab81560022137c0070da1078e0f1800884db16e40044269800e16a211fc009000e08fa12ec007152a002202cc0590011096e5668008847b0024003823c82ef001c0bb8008849b0ed400441258012001c09242298012001c1144225844a0022108c2110011091e00387ba848759fc004424184ba00220fbc009000e07da065c0cb001108e61db8008846b001c673422f8fa60022113cc450011087e5c48008843b5254004421997420022109c0071159083e003888a841b586c0044207800e12e20fac00703ea0022102c00707ed080600383c083fb14fc00441f3938200220f8c8f5001107be90a800883d7002400381ea83db150c00441db8012001c0ed41e98fbe00220e7c3d1001107161be80088387251c00441b7800e06dc00441c1800e535205ac007016906c60d88008834f002400381a68347002400381a2830f001c0c38008837b00240038a4c830b001c0c280088303060400441b3800e4d420d2d3c300110686a458008832b001c9df417da50a00220bdc951001105be004800727f505ae887800882d3001c38d4165857600220b0c2bd0011054e35580088293001c5e841438cde002209ec6df001104ee36d8008826b19b4004412b8ce20022094c66900110466003881b0011045e0038ab8822b001c59d410b800e2ada084c00715a104160038ab481ff001c62440fb800e312a07bc007034903ce003897681db001c4f440eb800e2a9206fc0071565034e0038a04818b001c5e640c3800e2a8205fc0071481029e0038a0281431b8c004408f800e25f2042c007189d02060038a4680f7001c59e4067800e22fa032c00715ad017e0038ad480a31b94004404f81be002201ac007149500763738008802f032402f400f800e005c28285190a6214d400e8035001e2f4201ac009000e01fc15e832d179a0b6440788ed019e46b41ba83b52aca24fc5e4401d800e002400b853500fe14c415e801d2552312c5e9812d1a6100760038bd1189e31242b28788802f005c00e80072e3227a4012c74903cd00760039277065a00745e64017800e2f4454d800f989204b4b8c8b3a8013001c01a80250012013c3968017251a0144007897d104227943fd80be801f00d40a1800f0012148c00b8025020a499c47c923111de44e4027872d0f1e1e8c10981c90d16199c3fa81cb04ee09fc11d8075017203040768623052a2642028c035251a014400780090a46005c012810524ce23b48d6804f0e5a47ec4ef8a251202041c1014035806a019402880e080cb001c00b820d006a013c3968ab7011e)))) (q (q (ReplayFast.packedGroup 6 0xc2ac870481671d8c44981a6814f30fc496409580065314828409382ca237a047c7db040d0236001891d11da232c1b691a7019e0fcc295851680f7421c6bd81a70a2e179c2ee809880db09240784067a18607ac863403d800607d40be400f807a066c01e819f0006003c44f855900ca1a3c53d9643113100f60079207062a289c01e889f220a23b48d691f90d4500f60019207001e0c5451382cb020e47e435189530c4a4cac43d803c80cb000c2ac844b034900f600788b9007a019453d402184922b74122400f80f60514010800f00fe09240ef971922a50086001807b001e092403f8525028a1e440468021011e15649cc817311e2497c90680e300ce1aa431384b1095e141428885570a9201b449e8a2480cf000c03d8145001e14943c8808d0042023c2ac817301c64e64478925f11da46b44ef807f0492005c07087c90f8a0dc427d80c9270624c4033898d1449023e001807b001e09240a2807f002e1494560877123f6254c946862514424cac2ae83cf011e138a046c00300f6054c2da81fd0ee10086001807b145e28cc2ac8172802f07e404a400f8006008404680930ab2003c34780e0801f000c0498523273223cc49488ed235a023400787c3146a059403e821f13be18a4067853501721e4410c81d915ea027406480170e1607dc07684b2813b0dc40c580c281270234010807b158201ec3b88bcb0a3e4a34510408d804201ec7d39643019e02345608a2f02ca01f4106954c811b087c12d8a7881170344058825e804317e429a808b004201ec3e1808d0aea015c2ce826f05f6142c108804c811b000c03d85f90a6a022c3e1804f13ee49442ac80928117000c03d87c30f3e04ac2b0878d009e14d42fc81290f0e1cb428a87550f4625044a591ad043247443e3960106e247d451740218116023403a807b001e1f0c04e857504d2029c059837103161e4405f8af501b614d4061895923a243f4507802900421322061c7c70f921d543548d7c817f06ac12281b1035609a42ba85350bf210f42858139042214b43d781e680432bd429a85f90042136c0808673223e0d543b2863508e613ac0e685f0816715d4064869512e2205c53540a780f6003c0678189031a029c4178833041a23cc87e8136814f15d40648199243225c204ec00300f627dc2ac87c3009e14d42fc925101271a3c55d408f820e1e92003c50b000e10f203dc19f001d019e3b2862f03f5003e033800f028a01ec01e80e300fe064428480e3032204fc28a850f0dea00f40418569038229ac0dd81b90706097471b80010696388203dc0670596020c0248569001e04741af87ef142e01945044067a3f2000c033878d0ac204ac03d8a0f0ee247ec4a98955251a44e48f78a210f46147c1f8872f0e5a14d40f38ac102a2041c04981c680f7000c2b0852303da05cc51989df01c6036c3da83f880cf000c00789f70a464e648fc88ed24ae2aea032c0030f1a15842258219118609cc05c81d680b30924015403d89760272007c87b0e922f5417280a88007003c001808f2d1a003c01e8067018643f447691ad00b2045c03291fb01bd01960078059022e00f403380c32c863e9c08280cf04b5016600780032552023a01ec00f00065564047400f801e000e01e819f00060584053806506b61e7c03d80bf01a60dcc1ba80c501f6590c7d39719048a035c0d783230cca02ac037854b00b202ca069c27b12d2027c02740bf800605841c2838b018a0d6407d407b8006029c03295e511f248c41ad855b03e20dc40b080c90f1e148c5b2872d037e02042a58375019a04b405f820300f502fe1b8816102aa1fcc12281af022a1e240d580e080cb000c1ad803d01e6067c08481610ab616140f888f906e20dcc1ba9231010203ac032854b2c86270c3c48245035d029e0cd803c814b0d6c2cb403d807a000c3cf80a5009e0cba052c02b013f0554122403da526000c058809f01ee00f41ad821301060b2c06480b902c20dc48f48a370b2e0e743988263114621c4419969f25c1027e29391350162524201ec09f007a04242b4835f01e6020c16580c70fe1027e01e83ad017e044a01ecb5f0afa00ac122879f02661e7c11089128007000c01e819f0596041c05383bd06e2045c2bd83ad00ce2bdc06f81310eba445c04f895312aa083c31291ef062a47fc07b82130bf2134c28f84e50a0205341e683f300ea0e4a04fc0030596041c05383bd06e215a401e819f0d96045c1d680670262445c4aa91ef15f6052c0a7852f00ea01f428f810b01ee17e40c180b101f100f64b080038186029c94680f7220a23bc31280030e5a4cec083809f040600f204fc0c3251a03dc88288ef0c4a000c396933b020e1e7c053804f014a037c04f820302150296061928d01ee4414477862500061cb499d810716be04bc03340038186156c3cf8003021600f4027809f01be4b8c09d409f81862d7c0338845043d00f6085816501864a3407b910511f248c447891ef0ab62d7c09a8067007a5c0c10f807d0cce037c07a821d0ece027c052400381864a3407b910511de189428d855b0242041c273800301a6103a097c0c32c0223c48f797030216029c10141298f0a103c3b1804e8007030c3cf804f0ec64a3407b910511e247bc396812301a6000c29a87848007019c083824923fe000c09882610f12037a069c12300ce) (q (ReplayFast.packedGroup 6 0x5540278d61272e05d488f81b70062012c06080890ce500ee024816d07f100a6001803b01720054215843915ea00640718ee708d200a452e403b800602e400a842b08722bd406780e5003227b4014c069036d006600a84bb026500560718019018e001c01e801501fa00640b0802920ae3bbc785826304d609447e890e1204600ecb2c828d1ff500a600a84ad007a116c014881707b500a600a84ad0a9200f43d3854d01fa21e457a8028807b086c00cc0070032058482b801501c603f4256870b0522032200cc01515ea00f407e83b100320984580403d8106005457a803d095a15343858b01019200a60c58029001100f604180190192098416a80088033020c1a0808712e206242ba804f0a6a523200ac015033600aa00ac00702c2005407181552c8621e40279057035600f200ac00702c2038c0aa964310f2005401e81c90356415c00c877d0ef208da01ed15303be0b4c03f8dc101c2025c54240298a6a2b743bb826e804f1b4c027400181a60002010c0951d21007e00190bd218611a4752401d800e05840b1400f8006001c0578007001e1e7c0cf808302c20614052400f8006001c00e800f0f3e013c3b1812b02c20d6c0d0894b1292253441a8929114e02841ce86a906e203243f981eb037e152c040401d800602bc003400f89fe001e00395250006001c00780210356007495487e1112a237c2ac92e3043e400455f401d8006001c01081ab056a003c014812b0ac2009c44a896f113e219410e8535003a007c01e838b019202fc3f4820b0d4e0a4c133401f800600740108027113e00a40958007056a029c02b401d8042009c0078895013e000c0108029004e04ac44f8007056a15840d58865043a14d400e800f112a1d8c01e801f018e011c04c82cd14f60e2c03786a901190076001889f001e22540958007056a184c1028195003a00f4496877923a251fc8828a26804f000c014812b000e00840d5800f00c2091401387e115821d8c03e8017047e14d41c5806b084e065c03d83390ee101ae0018021004e00a4030800f0fc20e2c0648245000e06ac560807d002e14d411f87630256007c06380470fd202642bc80ab05260662013c0030042018412280290f1e1584095800703560ad487e852311de032c12191390d52184c3d1804d0e5a009c11f880f22a6033c29a8099033210f41c5804f121d009e03a802680c30084007806102aa1f82030c00300521e3c2b0812b0042001c15a90fd0a4623bc12191390c261e8c3968155009e103a014c003000e00840d589f7117224342ac821f25c6033c7d38aba8043067c003800f12c2216c2b4835f03520b2c09387ee800f024c4b0800700421dc4954822902aa0e2cb4380c9048a227c1018ac102ca1aea010c093003725843b183870dde3e9c1f68cc3054a01ba003c093255208a41c580c90406001c3a68093071603240ea82fe800f024c4b0800702aa08fc122838b01864aa406c80b300421aa400d861304da01ac0618093071625840aa8245000e08fc06c80210d52006c30992a9023e08a463a8b2b251a1d8c29a80d100e2144c0468a788037000c00d910511e624a404992a903de01440b2890c8043024c05992a904521fcc29681e30f36127c3be86a500d60312003c0c301264aa41148763000e011401085350392075451d8091287213640308c7519690086001801b220a23bc312932b11f6041c39681210186454a003c0030186006c88288ef0c4a001c99588fb020e1cb40909152800f196c2678093255208a44b085350136151c28584db0a9a210c0148061004206dc00390d104890086001801b220a23bc312851b0ab2024c3b1827f07760084ae0409b8a6a030c04992a904521d8c30e865b13ae026c10180410479030eb4380928037024cb43800301264aa494689e5025615643c78a272bca23bc89c87a30e5a1a5c06185030a12006c29a4021870e1bba00dc093255208a43b18961071618cc010920d00365b7a061c00301264aa494689e5025615643c78a272bca23bc89c87a30e5a08a43b180c303ce0892069c0030c7211a44ab409381261d24069857501ae0bfc138897081af000c0078123112a041c9468a2b01261d2406b88df10b6034c342968d0fc249b429a80c50ea628d455f40d78126003c42d8749016e07244e282f70d2e079c3be865b1a69034e06981c9012609fc13b865b001e034c0e5885b142205b44e240d3801e035c00788df01a614c429a80df0fc1034e00788df0126003c42d8749166e1d7c3fb87e101a6037e001910511e2497c28d83cf045d034e3ca87970e9203142aa81d50c6e1682062c5a70c5a1da2049c003001e216c410812b0f1e03143f0804f01a6417487080b121aa4a345158241079e1cb429a81e70125034e00780d301af4a3451540d38006003c06988df018a1f8402788210f1e04ac12091050e5a23cc494840f0c26059400e40d3818a013cac681190392133a062d2030006003c41085310256216c06280d303ce07243a6873f0ef25074267841281a7003c46f81652995031600783ad112a14c442d8187018a237c0b2807d01a6035c0db81250b41035e1d686530496133c0de81d303ae162c7ab81de81a700e412584cf037a0bac0eb858b02c503160f381c901fd030e001812b0ab223bc479913912521e8c11c95d0814f184c053801c817f) (ReplayFast.packedGroup 6 0xeb42b4819f0596020c0d4835f0192031c3f78371071600e4030809b0f22001a002c009000214bc11484cf0cb6001404581b704fe09dc063819f14210016004800f0802144c0058005000215a4267822914d606cc063865b2a3e26dc08c867f142209da007c229060e0002004c00901ce0002004c00500020044004896100a60254009858b067e1de4a6685e30002025402990491ab615a400781db1dfe05b4010401380020eb4002805500f6012c02b80e5093900264b080530a5e15a46b985f90b3a022c004858b0a1609c40c0817a801300242ce401184c6002e04180008013162c0eb4001800a006412280270022093c13181a300a6000407a8345003e0024009800b05120a3c07c80dd10ae0824051401380320044127826300a6001412281a30002009c02780f5068a00b43b185350462011451d801d02b600c2008c027009e1d8c29a8005048a00640088029008e1084009804d00e60a4458b948d147605640ab9200802710840ca80470ec614d40c9816702d217ac40b8013004500a60088027009e00141228019003a018c02680730522047c3648b170402099a008c027000a0914014801100ba1672008c005048a00a44d88027009e1d8c29a801903560e2c0088251162e0102008c005048a00a44d88027009e0e2c00c81ab0ec614d43f4834100de1a9c01786c9002206dc04c4031800a09144d88027009e0e2c00c81ab0ec614d485e8f091b42003c02080670cce007a017c04107160664149820a80530074014801d0a6a001412280190c6e167421e815b080208ca014c17102da00a40138005048a14d40a3804f00320ad401781b904a602d424f80790aa500be0b681710022076c33384d11a2231a46d48ca5006200ba014c107004e00141228535028e013c2fe89570052176c01f89cd10a2214c42a8c8b22be239c1ec80330ef218dc5ea8a91093e02440698719103e34f49d640338a6a001412280190b3a04a43a0872d042e067448086450456016a014c005048a14ea013c033005200640028245004e01340bf80bc80e70a1c02640338052179c0b78076805300141228019004e3f441918dbd1b720ad486980290cce09ac1298eb3204600c6059809f014e0d4c1a8889b139a24944259325014100a600282450032009c7e890d3007e0c8c6de8db9056a438407480bb015601f41289023139a212c8be916f0eda0d4c1a8889b105e24940148075051203bcb2c8ffa80530ad4733859d0c260a240288ffb03fe5922013c2630346014c07440198032007600280a8803300640028095048a415c6ad804f00523a440578031006609d400e80530bd241240d68eff05d6009a019c65904b206dc7d8904f0f72215414a88e7033a3f7a018c095000a091408440299ab6199441b847b20061f441a290428033001404a824520ae356c0278019018200a412380330fa20422014c01902da3bfc6ad866500a6095c8249003068a410c047852d0ef2009e0079054803309fc0298020800b005425d8005006205540af4005802a02c400c8af5000a009c01480f701c6036c1418289052212cc22c8011100a2c0438581b503a6062c4eb810d086e01ca013c0150976006457a804f00121d8c29a80270966189c580818b2919009e00a818d031e0b8c6a0400581c6001457a81990a12050428a801901921c2c2598695002a12ec08582e10e46009c3bf410b95ea0064064870b0966005425d802700520a1c08840078292001a084c115000d04160bc8006800718a400141038d7a000a07fc12d000d0336066800681fb0d8c00340fb849a001a07ccb55000501e603c800281ef28f400140f59372000a079cf6b000d03c600181f3000d03b619a800681d731b400340e99752000a072c1e9000d037e0e7800681b3567c00140d7838a000a06acb7f000d003e0078a4e81a7003ca0c40d1abe2001a065c7fb000503160b58002818749b400140bd953e001a05dc469000502ce05d8002815f02f400140ad879e000a055c4610005029e2318002814b112c001409f88ce000a04dc00f130d02560b0800681270dcc0034091801e1cca046c00f17cd02260078bd6810f003c5ef407d88ca000a03dc00f168101c60078c5080d7003c5794069801e27e2030c00f135d016e0078b4880af003c5a8404b801e2a22024c00f15c900f60078aea80770dd40034039801e29ca01bc39f000d00c60718af500d200e40148265030e590c4de4029800e000c071801501620064002816115ea125c749899f20b63b5405d80bd00d205dc01c812520c23ed41d18037109612cc415870b01aa032402d82951fc5006600a80c1018e006411480b9000a12ec31180e302aa590c25b819906e200a4001800f000e05843148aeb17be319419b80ac805301d402b40198172001400a84bb00ae000c007800700ea00540b084bb02aa590ca9281ab0c522bac6328f6b113a2d22002c031000a279c00a826b097610e400c843515ea17e407196430006003c06080c701d200a40b6803b1c063c6c10a89ae8053205c17a82ff0c4657040814005800e005421c80310032001421a802915ea39fc65580e31d3a0e3c754818b05220a0c28b84591d12046c0444031800e005425d8439086a00a40b08af50062128c7498c9b02ba013ca468e8b03160e3c7474031800e08a400a84350872058425d8af501c6))) (q (q (ReplayFast.packedGroup 4 0x344542800b804a0002004c0010aea2d7c122800b12e203241b8838b0012001404a80850b0a23b447c91ad114e00dc0078b5f00ca47ec553400f800202142c288ef0c4a2d7c4c58ab101da4a343a48ae70206141c0f3400b800209145af800b010a161447c802b114e05b4007809301a2025c9548a8b1316080a007c005012a2d7c4b58aa7017e01941c58ab0801709145af800995b600040028b5f1556024c052809525522bb4078879102a6070c3ae8535127224941f980510c2609ba002c001012a15d45af814100365a34b0391f92c863e9c1c28261010225c441780bf235a2bb406f8ada80074aa4000c09500060eb42b4800115ee067c16580c906e21b2c087875b013603540344003800a000400480850b0223c48f780fd012a01fc40780cf000602e41248015028a48347d39153011206ac06c80fb20ae1aa4046838b00dd00260008249000a051403f8017012a016c0d59057009e0e2cb8c90430126021a002c009000a00f2004c08500021604478925f0a42092400a8009251a01c406180cb015a041c396822f024201ea004c001049200ac0cd80850002160447688cb018a035c04a809b009201ac2b7805e800b00041d6819b00b100060028001012a15a40cf82cb00120d7c02182290fde28440808b02800b0014004c1ab0002) (ReplayFast.packedGroup 2 0x147c082400d800a02543c880ea80130cb4000400580025a34004801500da0924008800502aa003c29a800c801f2d7c4b580971315003600080850b0a23e491888a711da46b40718155000a02542ba8035001a0dc401b800f0f220272008c009002a09240aa800516be25fc5558aed01e647ec4ad88a70a6a)) (q (ReplayFast.packedGroup 1 0x1a5c5ea865b283e002c3be823a8007001494680090006003401d8791000e0382001c0050012000c0078be101fe0382007c0050006024c0668c591696) (ReplayFast.packedGroup 0 0x12d1a000c0008749035602dc0e4812106d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42667 : (runProg 6 (evenMask 217) (s42667,get4 s42667 0) p42667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h79 h87 h90 h92 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s42667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3309 124),(R Z7568 u92 92),(R u1 Z3 1)⟩,⟨Z993,Z4556,Z993,Z993⟩,⟨(R u107 Z1819 107),Z5767,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z6775 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3559,(R (R Z7748 u40 40) u92 92),(R u8 Z160 8)⟩,⟨(R u87 Z1175 87),Z4945,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1983,(R Z5991 u92 92),Z1983,Z1983⟩,⟨Z2764,(R Z6945 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5322 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z6278 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,(R Z7259 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R Z719 u77 77) 78),Z4104,(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨(R u87 Z1607 87),(R Z5480 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6558 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7377 u16 16) u40 40),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7620 u40 40),(R u65 Z28 65)⟩,⟨Z1009,Z4594,Z1009,Z1009⟩,⟨Z1867,Z5796,Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z6814,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R Z7781 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1191 87),Z4992,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨Z2783,Z7005,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z496 78),Z3823,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1400,Z5376,Z1400,Z1400⟩,⟨(R u43 Z2247 43),Z6358,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2924 113),(R Z7311 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u79 Z809 79),Z4282,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5501 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6606 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3176,(R Z7405 u40 40),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R Z7659 u64 64),(R u65 Z62 65)⟩,⟨(R Z1040 u92 92),Z4630,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1886,Z5824,Z1886,Z1886⟩,⟨Z2673,(R (R Z6842 u40 40) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z281 78),Z3665,(R Z7803 u40 40),(R u78 Z281 78)⟩,⟨(R u87 Z1228 87),Z5020,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2087,Z6142,Z2087,Z2087⟩,⟨(R u87 Z2820 87),(R Z7057 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3873,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5401,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 Z2309 45),Z6422,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2979 90),(R Z7334 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4331 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5675,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3210,(R Z7455 u40 40),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7687 u64 64),(R u65 Z115 65)⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨Z1949,Z5864,Z1949,Z1949⟩,⟨(R u113 Z2725 113),(R Z6870 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3733,(R (R Z7839 u40 40) u64 64),(R u87 Z345 87)⟩,⟨(R Z1306 u93 93),Z5042,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2175,(R Z6210 u40 40),Z2175,Z2175⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7144 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z613,Z3946,Z613,Z613⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5452 u22 22),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2337 45),(R Z6490 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7356 u16 16) u40 40) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z959 u23 23),Z4475,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,Z5701,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3261 u111 111),Z7507,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R Z7587 u64 64),(R u1 Z12 1)⟩,⟨Z997,Z4562,Z997,Z997⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6783 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z3581,(R (R (R Z7758 u40 40) u64 64) u92 92),Z176⟩,⟨(R u87 Z1179 87),Z4950,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1988,(R Z6006 u40 40),Z1988,Z1988⟩,⟨Z2771,(R Z6970 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z463,Z3795,Z463,Z463⟩,⟨Z1365,Z5353,Z1365,Z1365⟩,⟨(R u107 Z2230 107),(R Z6310 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R Z7266 u40 40),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z755 79),Z4116,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1617 79),(R Z5484 u22 22),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨Z2475,(R (R Z6567 u64 64) u92 92),Z2475,Z2475⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z7384 u16 16) u40 40),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R Z7637 u40 40),(R u65 Z34 65)⟩,⟨Z1019,Z4600,Z1019,Z1019⟩,⟨Z1874,Z5802,Z1874,Z1874⟩,⟨Z2660,Z6822,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R Z7785 u40 40),(R u1 Z213 1)⟩,⟨(R u87 Z1195 87),Z4996,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2038,Z6094,Z2038,Z2038⟩,⟨Z2787,(R Z7015 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3829,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1407 u92 92),Z5381,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6374,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2937 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z816 78),Z4294,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1661,(R Z5508 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2507 113),(R Z6630 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3185,(R Z7422 u64 64),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R Z7667 u40 40),(R u65 Z66 65)⟩,⟨(R u87 Z1071 87),Z4644,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,Z5830,Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z6846 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3677,(R (R Z7807 u40 40) u64 64),(R u78 Z291 78)⟩,⟨(R u87 Z1234 87),Z5025,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2098 u72 72),Z6158,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2828 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z579,Z3877,Z579,Z579⟩,⟨(R u29 Z1470 29),Z5410,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7338 u16 16),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4346 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5680,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6698 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3235 u64 64),(R Z7473 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R Z7704 u64 64),(R u65 Z125 65)⟩,⟨Z1136,Z4704,Z1136,Z1136⟩,⟨Z1962,(R Z5931 u40 40),Z1962,Z1962⟩,⟨Z2736,(R Z6877 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z359 8),Z3739,(R Z7847 u64 64),(R u8 Z359 8)⟩,⟨(R u90 Z1341 90),Z5047,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,Z6226,Z2201,Z2201⟩,⟨Z2867,(R Z7158 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z617 u92 92),(R Z4064 u22 22),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5466 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6510 u40 40),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z968 87),Z4482,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1778,Z5753,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R Z6763 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3292,(R (R Z7525 u40 40) u92 92),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z7601,(R u65 Z20 65)⟩,⟨Z1001,Z4572,Z1001,Z1001⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨Z2626,(R Z6792 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z188 u72 72),Z3589,(R (R Z7768 u64 64) u92 92),(R Z188 u72 72)⟩,⟨(R u87 Z1183 87),(R Z4957 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1993,Z6018,Z1993,Z1993⟩,⟨Z2775,(R Z6976 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R Z483 u26 26),Z3810,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1377,Z5357,Z1377,Z1377⟩,⟨(R u107 Z2238 107),(R Z6326 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,(R Z7295 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z4256 u22 22),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1627,(R Z5489 u22 22),Z1627,Z1627⟩,⟨(R Z2484 u111 111),Z6582,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7388 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R Z7647 u92 92),(R u1 Z38 1)⟩,⟨Z1027,Z4616,Z1027,Z1027⟩,⟨Z1878,Z5807,Z1878,Z1878⟩,⟨Z2664,(R Z6828 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7790 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1199 87),Z5001,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2047 u111 111),Z6110,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2809 u23 23),(R Z7024 u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z522 43),Z3843,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1411 u92 92),Z5386,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6390,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2963,(R Z7323 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4308,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1671,Z5666,Z1671,Z1671⟩,⟨(R u113 Z2511 113),(R Z6650 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3198,(R Z7428 u40 40),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7674 u40 40),(R u65 Z70 65)⟩,⟨Z1124,Z4656,Z1124,Z1124⟩,⟨Z1913,Z5841,Z1913,Z1913⟩,⟨(R u49 Z2700 49),Z6852,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3707,(R Z7819 u40 40),(R u8 Z304 8)⟩,⟨Z1242,Z5031,Z1242,Z1242⟩,⟨Z2102,Z6174,Z2102,Z2102⟩,⟨(R u87 Z2832 87),(R Z7106 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z589,Z3881,Z589,Z589⟩,⟨(R u29 Z1474 29),Z5417,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R Z6454 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2990 90),(R (R Z7342 u16 16) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4362 u22 22),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1745,Z5685,Z1745,Z1745⟩,⟨(R u49 Z2527 49),(R Z6715 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3241,(R (R Z7478 u40 40) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R (R Z7722 u40 40) u64 64),(R u65 Z130 65)⟩,⟨Z1140,Z4720,Z1140,Z1140⟩,⟨(R Z1967 u40 40),(R Z5966 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2748,(R Z6895 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3760,(R Z7852 u64 64),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1351 90),Z5053,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2206,(R Z6242 u16 16),Z2206,Z2206⟩,⟨Z2871,(R Z7166 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z710 78),Z4084,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1572,(R Z5471 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z6526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3045 107),(R Z7365 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z979 87),Z4493,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,Z5757,Z1782,Z1782⟩,⟨Z2574,(R Z6767 u16 16),Z2574,Z2574⟩,⟨(R u124 Z3297 124),Z7535,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7612 u40 40),(R u65 Z24 65)⟩,⟨Z1005,Z4584,Z1005,Z1005⟩,⟨(R Z1862 u40 40),Z5784,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2647,Z6801,Z2647,Z2647⟩⟩,⟨⟨(R Z192 u72 72),Z3602,(R Z7775 u64 64),(R Z192 u72 72)⟩,⟨(R u87 Z1187 87),(R Z4961 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2017 u40 40),Z6050,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2779,(R Z6991 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u90 Z488 90),Z3816,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1385,Z5362,Z1385,Z1385⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨Z2893,(R Z7302 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4268,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1647 u64 64),(R Z5495 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2492 49),(R Z6597 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3143 109),(R (R Z7394 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R Z7654 u40 40),(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4625,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1882,Z5813,Z1882,Z1882⟩,⟨(R u124 Z2669 124),(R Z6838 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z247,Z3652,(R Z7795 u64 64),Z247⟩,⟨Z1219,Z5015,Z1219,Z1219⟩,⟨Z2078,Z6126,Z2078,Z2078⟩,⟨(R Z2813 u23 23),(R Z7035 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u107 Z548 107),Z3854,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z5393,Z1421,Z1421⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6406,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7328 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4323 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1675,Z5671,Z1675,Z1675⟩,⟨(R u113 Z2515 113),(R (R Z6669 u40 40) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3206,(R Z7444 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7678,(R u1 Z91 1)⟩,⟨Z1128,Z4676,Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z5856,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z6863 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3715,(R Z7833 u40 40),(R u79 Z341 79)⟩,⟨(R Z1278 u26 26),Z5036,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6190,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7127 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,⟨Z1519,(R Z5447 u22 22),Z1519,Z1519⟩,⟨(R u45 Z2331 45),(R Z6469 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3015 43),(R (R Z7347 u16 16) u40 40),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z932,(R Z4367 u22 22),Z932,Z932⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6730 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3250,(R Z7502 u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z149,Z3551,(R (R Z7735 u40 40) u92 92),Z149⟩,⟨Z1144,Z4940,Z1144,Z1144⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R Z2759 u22 22),(R (R Z6922 u16 16) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5318 u22 22),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2221 43),(R Z6258 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2876,(R (R Z7182 u16 16) u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z714 78),Z4092,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1585 29),(R Z5475 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6542 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3089 124),(R (R Z7369 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨(R u43 Z1793 43),Z5762,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R Z6771 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u124 Z3303 124),(R Z7554 u40 40),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3314,(R Z7572 u40 40),(R u1 Z4 1)⟩,⟨Z994,Z4558,Z994,Z994⟩,⟨(R u107 Z1827 107),Z5769,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z161,Z3572,(R (R Z7753 u64 64) u92 92),Z161⟩,⟨(R u87 Z1176 87),Z4946,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨Z2768,(R Z6953 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R Z5323 u22 22),Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z6294,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,Z7260,Z2881,Z2881⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z4106,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R u79 Z1608 79),(R Z5481 u22 22),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6562 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7379 u16 16),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7622 u40 40) u64 64),(R u65 Z29 65)⟩,⟨Z1012,Z4596,Z1012,Z1012⟩,⟨Z1869,Z5797,Z1869,Z1869⟩,⟨(R Z2653 u60 60),(R Z6817 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R Z7782 u40 40),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),Z4993,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨Z2784,(R Z7008 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3825,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1401,Z5377,Z1401,Z1401⟩,⟨(R u43 Z2249 43),(R Z6362 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2928 113),(R (R Z7314 u16 16) u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z810 79),Z4284,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1654,(R Z5502 u22 22),Z1654,Z1654⟩,⟨(R u49 Z2500 49),Z6614,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3179 u64 64),Z7406,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R Z7661 u40 40),(R u65 Z63 65)⟩,⟨(R Z1041 u92 92),Z4632,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1887,Z5826,Z1887,Z1887⟩,⟨(R u124 Z2674 124),(R Z6843 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u78 Z282 78),Z3671,(R Z7804 u40 40),(R u78 Z282 78)⟩,⟨(R u87 Z1229 87),Z5022,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2089,(R Z6146 u40 40),Z2089,Z2089⟩,⟨(R u87 Z2822 87),(R Z7059 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z558 107),Z3874,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1467 29),Z5404,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2310 45),(R Z6426 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2982 90),(R Z7335 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4332 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5676,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),Z6682,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R (R Z7696 u64 64) u92 92),(R u65 Z116 65)⟩,⟨Z1133,Z4694,Z1133,Z1133⟩,⟨Z1950,Z5865,Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6871 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3735,(R (R Z7841 u40 40) u64 64),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u90 Z1338 90),Z5043,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2176,Z6214,Z2176,Z2176⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7146 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4058,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1558 90),(R Z5453 u22 22),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2356 109),(R Z6494 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z960,Z4476,Z960,Z960⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6752,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3262 u111 111),(R Z7511 u64 64),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3320,(R Z7592 u92 92),(R u1 Z14 1)⟩,⟨Z998,Z4564,Z998,Z998⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6784,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z177,Z3583,(R (R Z7762 u64 64) u92 92),Z177⟩,⟨(R u87 Z1180 87),Z4951,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,(R Z6007 u40 40),Z1989,Z1989⟩,⟨Z2772,(R Z6972 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z474,Z3797,Z474,Z474⟩,⟨Z1368,Z5354,Z1368,Z1368⟩,⟨(R u107 Z2232 107),Z6314,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R (R Z7282 u40 40) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z756 79),Z4118,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u87 (R u79 Z1618 79) 87),(R Z5486 u22 22),(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,⟨Z2481,Z6570,Z2481,Z2481⟩,⟨Z3105,(R (R Z7385 u16 16) u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R Z7642 u64 64),Z35⟩,⟨Z1021,Z4602,Z1021,Z1021⟩,⟨Z1875,Z5803,Z1875,Z1875⟩,⟨Z2661,(R Z6823 u40 40),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R (R Z7786 u40 40) u64 64),(R u65 Z221 65)⟩,⟨(R u87 Z1196 87),Z4997,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2043 u111 111),(R Z6098 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2795,(R Z7021 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u90 Z505 90),Z3830,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1408 u92 92),Z5382,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6378 u40 40),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2942,(R Z7320 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z819 78),Z4296,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1665,Z5663,Z1665,Z1665⟩,⟨(R u113 Z2508 113),Z6634,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3186,(R Z7424 u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7669,(R u65 Z67 65)⟩,⟨(R u87 Z1072 87),Z4646,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),Z5831,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3680,(R Z7811 u64 64),(R u78 Z293 78)⟩,⟨(R u87 Z1236 87),Z5027,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2099 u72 72),Z6162,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2829 87),(R Z7081 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z586 u16 16),Z3878,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1471 29),Z5411,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6442,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2986 124),(R Z7339 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z921,(R Z4348 u22 22),Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5681,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6702,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3236 u64 64),(R Z7474 u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,Z7708,(R u65 Z126 65)⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨(R Z1964 u40 40),Z5954,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2742,(R Z6880 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z365 8),Z3756,(R Z7848 u64 64),(R u8 Z365 8)⟩,⟨(R u90 Z1342 90),Z5049,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,(R Z6230 u64 64),Z2202,Z2202⟩,⟨Z2868,(R Z7159 u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4074,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u90 Z1563 90),(R Z5467 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2360 109),Z6514,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3041 107),(R Z7362 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z969 87),Z4484,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1779,Z5754,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z6764 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3293,(R Z7526 u92 92),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R Z7604 u64 64),(R u65 Z21 65)⟩,⟨Z1002,Z4574,Z1002,Z1002⟩,⟨(R Z1858 u40 40),Z5779,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2628,Z6794,Z2628,Z2628⟩⟩,⟨⟨(R Z189 u72 72),Z3598,Z7769,(R Z189 u72 72)⟩,⟨(R u87 Z1184 87),(R Z4958 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1994,Z6022,Z1994,Z1994⟩,⟨Z2776,(R Z6981 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3811,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1381,Z5358,Z1381,Z1381⟩,⟨(R u107 Z2239 107),Z6330,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2890,(R (R Z7297 u16 16) u92 92),Z2890,Z2890⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z4265,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1630,(R Z5492 u22 22),Z1630,Z1630⟩,⟨(R Z2486 u111 111),Z6586,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R u109 Z3134 109),(R Z7389 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R (R Z7651 u64 64) u92 92),(R u1 Z39 1)⟩,⟨Z1028,Z4618,Z1028,Z1028⟩,⟨Z1879,Z5809,Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R Z6829 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7791,(R u65 Z233 65)⟩,⟨(R u87 Z1200 87),Z5012,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2048 u111 111),Z6114,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u23 23),(R (R Z7026 u40 40) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z542 107),Z3845,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,Z5388,Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z6394,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7324 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4312,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1672 u92 92),Z5667,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2512 113),(R Z6654 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3199,Z7429,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7675 u40 40),(R u65 Z71 65)⟩,⟨Z1125,Z4660,Z1125,Z1125⟩,⟨(R u109 Z1918 109),Z5845,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R Z6855 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3708,(R (R Z7822 u40 40) u64 64),(R u8 Z307 8)⟩,⟨Z1245,Z5032,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6178,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7112 u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z590 u16 16),Z3882,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5444 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6458,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u90 Z2991 90),(R (R Z7343 u16 16) u92 92),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4364 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1746,Z5686,Z1746,Z1746⟩,⟨(R u49 Z2528 49),Z6719,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3242,(R Z7482 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,Z3546,(R Z7731 u64 64),Z139⟩,⟨Z1141,Z4730,Z1141,Z1141⟩,⟨(R Z1969 u40 40),Z5970,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2755,(R Z6900 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3761,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1353 90),Z5056,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2212 43),(R Z6246 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7169 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z711 78),Z4086,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u29 Z1573 29),(R Z5472 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6530 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3079 124),(R Z7366 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4496,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,Z5759,Z1784,Z1784⟩,⟨Z2575,(R Z6768 u16 16),Z2575,Z2575⟩,⟨Z3300,(R Z7538 u64 64),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7617 u64 64),(R u65 Z25 65)⟩,⟨Z1006,Z4586,Z1006,Z1006⟩,⟨(R Z1863 u40 40),Z5785,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2649 u60 60),(R Z6805 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R Z7776 u40 40),(R Z193 u72 72)⟩,⟨(R u87 Z1188 87),(R Z4962 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2018 u40 40),Z6054,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2780,(R (R Z6995 u40 40) u92 92),Z2780,Z2780⟩⟩,⟨⟨Z489,Z3817,Z489,Z489⟩,⟨Z1397,Z5373,Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R Z6346 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2898 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4274,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5497 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),(R Z6598 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 Z3145 109),Z7399,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,Z7655,(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),Z4626,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1883,Z5816,Z1883,Z1883⟩,⟨Z2670,(R Z6839 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z251 8),Z3653,(R Z7796 u64 64),(R u8 Z251 8)⟩,⟨(R u8 Z1220 8),Z5016,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2080,(R Z6130 u92 92),Z2080,Z2080⟩,⟨Z2815,(R Z7053 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3861,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1430,Z5395,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z6410 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),(R (R Z7331 u16 16) u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4324 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1676 u92 92),Z5672,(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3207,(R (R Z7447 u40 40) u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R Z7681 u64 64),(R u1 Z100 1)⟩,⟨Z1129,Z4680,Z1129,Z1129⟩,⟨(R u109 Z1931 109),Z5858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z6865,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3716,(R Z7834 u40 40),(R u87 Z342 87)⟩,⟨(R u90 Z1283 90),Z5037,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,(R (R Z7136 u64 64) u92 92),Z2844,Z2844⟩⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,⟨(R u29 Z1523 29),(R Z5448 u22 22),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 Z2332 45),(R Z6470 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3016 43),(R Z7348 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z936,(R Z4368 u22 22),Z936,Z936⟩,⟨Z1756,Z5694,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6732 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3252,Z7503,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3553,(R Z7737 u92 92),(R u8 Z152 8)⟩,⟨Z1145,Z4942,Z1145,Z1145⟩,⟨Z1979,Z5986,Z1979,Z1979⟩,⟨(R Z2760 u22 22),(R Z6923 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5319 u22 22),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2222 43),(R Z6262 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,(R (R Z7187 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z715 78),Z4096,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u87 Z1603 87),(R Z5476 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6546 u40 40) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3090 124),(R (R Z7371 u16 16) u40 40),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z990,Z4508,Z990,Z990⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,⟨(R u49 Z2588 49),(R Z6772 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3305,(R (R Z7556 u40 40) u64 64),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨Z995,Z4559,Z995,Z995⟩,⟨(R u107 Z1828 107),Z5770,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6779,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z165,Z3575,(R (R Z7754 u40 40) u92 92),Z165⟩,⟨(R u87 Z1177 87),Z4947,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1985,Z6002,Z1985,Z1985⟩,⟨Z2769,(R Z6958 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z455 u77 77),Z3793,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1362,(R Z5325 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z6298,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,Z7261,Z2882,Z2882⟩⟩,⟨⟨(R u78 (R Z721 u77 77) 78),Z4108,(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨(R u87 (R u79 Z1615 79) 87),(R Z5482 u22 22),(R u87 (R u79 Z1615 79) 87),(R u87 (R u79 Z1615 79) 87)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6565 u64 64) u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7382 u16 16) u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7626 u64 64),(R u65 Z30 65)⟩,⟨Z1016,Z4597,Z1016,Z1016⟩,⟨Z1870,Z5800,Z1870,Z1870⟩,⟨(R Z2654 u60 60),(R Z6819 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R Z7783 u40 40),(R u1 Z207 1)⟩,⟨(R u87 Z1193 87),Z4994,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2029,(R Z6078 u40 40),Z2029,Z2029⟩,⟨Z2785,(R Z7010 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z498 78),Z3826,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨(R u43 Z2251 43),Z6366,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2930 113),(R Z7315 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u79 Z813 79),Z4288,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1655,(R Z5504 u22 22),Z1655,Z1655⟩,⟨(R u49 Z2505 49),Z6618,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R Z7410 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7662,(R u65 Z64 65)⟩,⟨Z1042,Z4636,Z1042,Z1042⟩,⟨Z1888,Z5827,Z1888,Z1888⟩,⟨Z2677,(R Z6844 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z283,Z3672,(R Z7805 u40 40),Z283⟩,⟨(R u87 Z1231 87),Z5023,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2092,Z6150,Z2092,Z2092⟩,⟨(R u87 Z2823 87),(R (R Z7062 u16 16) u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5406,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2983 124),(R Z7336 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4336 u22 22),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5678,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z6690,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3232 u64 64),Z7457,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7699 u40 40),(R u65 Z117 65)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨Z1960,Z5868,Z1960,Z1960⟩,⟨Z2731,(R Z6872 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),Z3737,(R (R Z7842 u40 40) u64 64),(R u8 Z354 8)⟩,⟨(R u90 Z1339 90),Z5045,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2177,Z6218,Z2177,Z2177⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7151 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4060,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u78 Z1559 78),(R Z5464 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2357 109),Z6498,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7358 u16 16) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z962 u23 23),Z4478,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1772,Z5704,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6754 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3263 u111 111),(R Z7516 u40 40),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,(R (R Z7596 u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z999,Z4568,Z999,Z999⟩,⟨Z1840,Z5775,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z6787 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3585,(R (R Z7765 u64 64) u92 92),Z183⟩,⟨(R u87 Z1181 87),(R Z4954 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1991,Z6010,Z1991,Z1991⟩,⟨Z2773,Z6973,Z2773,Z2773⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3799,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1369,Z5355,Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6318,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,(R Z7293 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z758 79),Z4120,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1625,(R Z5487 u22 22),Z1625,Z1625⟩,⟨(R Z2482 u111 111),Z6574,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u45 Z3108 45),(R (R Z7386 u16 16) u40 40),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7643 u92 92),(R u1 Z36 1)⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1876,Z5805,Z1876,Z1876⟩,⟨(R u124 Z2662 124),Z6824,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7787,(R u65 Z226 65)⟩,⟨(R u87 Z1197 87),Z4998,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2044 u111 111),Z6102,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2801,(R Z7022 u40 40),Z2801,Z2801⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R Z1409 u92 92),Z5384,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),Z6382,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2946,(R Z7321 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4300,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1666,Z5664,Z1666,Z1666⟩,⟨(R u113 Z2509 113),Z6638,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,Z7425,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7672 u64 64),(R u65 Z68 65)⟩,⟨(R Z1093 u93 93),Z4648,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1898 45),Z5833,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2692 49),Z6849,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3683,(R Z7814 u64 64),(R Z296 u72 72)⟩,⟨Z1238,Z5028,Z1238,Z1238⟩,⟨(R Z2100 u72 72),(R Z6166 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2830,(R Z7089 u40 40),Z2830,Z2830⟩⟩,⟨⟨(R Z587 u16 16),Z3879,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1472 29),Z5413,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7340 u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨Z922,(R Z4350 u22 22),Z922,Z922⟩,⟨Z1731,Z5682,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6706 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3238,(R Z7475 u40 40),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R Z7711 u64 64),(R u65 Z127 65)⟩,⟨Z1138,Z4714,Z1138,Z1138⟩,⟨(R Z1965 u40 40),Z5958,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2745,(R Z6883 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3758,(R Z7850 u64 64),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1343 90),Z5050,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2203,(R Z6234 u16 16),Z2203,Z2203⟩,⟨Z2869,(R Z7160 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z708 78),Z4076,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5468 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2361 109),Z6518,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3042 107),(R Z7363 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z970,Z4488,Z970,Z970⟩,⟨Z1780,Z5755,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R Z6765 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3295 124),(R Z7533 u40 40),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7608,(R u65 Z22 65)⟩,⟨Z1003,Z4576,Z1003,Z1003⟩,⟨(R Z1859 u40 40),Z5781,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2640,(R Z6796 u92 92),Z2640,Z2640⟩⟩,⟨⟨(R Z190 u72 72),Z3599,(R Z7770 u40 40),(R Z190 u72 72)⟩,⟨(R u87 Z1185 87),(R Z4959 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1995,(R Z6026 u64 64),Z1995,Z1995⟩,⟨Z2777,Z6984,Z2777,Z2777⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3813,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1382,Z5359,Z1382,Z1382⟩,⟨(R u107 Z2240 107),Z6334,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2891,(R Z7298 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z4266,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1636,(R Z5493 u22 22),Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6590,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3137 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,Z7652,(R u1 Z40 1)⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨Z1880,Z5810,Z1880,Z1880⟩,⟨Z2666,(R Z6833 u40 40),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7792,(R u65 Z239 65)⟩,⟨Z1201,Z5013,Z1201,Z1201⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨(R Z2811 u23 23),(R Z7030 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3847,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1418,Z5389,Z1418,Z1418⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6398 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7326 u16 16) u40 40),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4321 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1673 u92 92),Z5668,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2513 113),(R Z6658 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R Z7433 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7676 u40 40),Z88⟩,⟨Z1126,Z4668,Z1126,Z1126⟩,⟨(R u109 Z1924 109),Z5853,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z6857 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z326 u15 15) u23 23),Z3710,(R Z7829 u64 64),(R (R Z326 u15 15) u23 23)⟩,⟨(R Z1253 u72 72),Z5034,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6182,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R Z7117 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z591 u16 16),Z3883,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5445 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6462,Z2329,Z2329⟩,⟨Z2999,(R Z7344 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z927 90),(R Z4365 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1748,Z5688,Z1748,Z1748⟩,⟨(R u49 Z2529 49),(R Z6721 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3244,(R Z7485 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z141,Z3547,(R Z7733 u92 92),Z141⟩,⟨Z1142,Z4732,Z1142,Z1142⟩,⟨Z1972,Z5974,Z1972,Z1972⟩,⟨(R Z2756 u22 22),Z6905,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3762,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z5315 u22 22),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u43 Z2213 43),(R Z6250 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z7176 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z712 78),Z4088,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u29 Z1576 29),(R Z5473 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6534 u92 92),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3080 124),(R Z7367 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u87 Z981 87),Z4498,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),Z5760,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3301 124),(R Z7552 u40 40),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7618 u40 40),(R u65 Z26 65)⟩,⟨Z1007,Z4588,Z1007,Z1007⟩,⟨Z1864,Z5788,Z1864,Z1864⟩,⟨(R Z2650 u60 60),(R Z6808 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,Z3614,Z7777,Z194⟩,⟨(R u87 Z1189 87),(R Z4964 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2020 u40 40),Z6058,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2781,(R (R Z7000 u64 64) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3818,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1398,Z5374,Z1398,Z1398⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R Z7308 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4276,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5498 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6599 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u93 93),(R Z7401 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7656,(R u1 Z44 1)⟩,⟨Z1038,Z4627,Z1038,Z1038⟩,⟨Z1884,Z5817,Z1884,Z1884⟩,⟨(R u124 Z2671 124),(R Z6840 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z260 8),Z3654,(R Z7797 u40 40),(R u8 Z260 8)⟩,⟨(R u8 Z1221 8),Z5017,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2081,Z6134,Z2081,Z2081⟩,⟨(R u87 Z2817 87),(R Z7055 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z554 107),Z3866,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5396,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u45 Z2300 45),Z6414,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2975 124),(R Z7332 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z883,(R Z4329 u22 22),Z883,Z883⟩,⟨(R Z1677 u92 92),Z5673,(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z6671 u40 40) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3208,(R Z7448 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R Z7684 u64 64),(R u1 Z102 1)⟩,⟨Z1130,Z4688,Z1130,Z1130⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R Z6868 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3719,(R (R Z7836 u40 40) u64 64),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u90 Z1284 90),Z5038,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,Z6198,Z2155,Z2155⟩,⟨Z2847,(R Z7139 u40 40),Z2847,Z2847⟩⟩,⟨⟨Z609,Z3898,Z609,Z609⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5449 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),Z6478,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3018 43),(R (R Z7353 u16 16) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z957 u23 23),Z4473,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,Z5698,Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R Z6738 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3258 u111 111),Z7504,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3555,(R (R Z7740 u64 64) u92 92),(R u8 Z158 8)⟩,⟨Z1146,Z4943,Z1146,Z1146⟩,⟨Z1981,(R Z5989 u92 92),Z1981,Z1981⟩,⟨Z2762,(R (R Z6926 u16 16) u40 40),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1358 90),(R Z5320 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2223 43),(R (R Z6270 u16 16) u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,Z7229,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z717 78),Z4100,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u79 Z1604 79),(R Z5477 u22 22),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨Z2435,(R Z6550 u92 92),Z2435,Z2435⟩,⟨(R u124 Z3095 124),(R Z7373 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z991,Z4512,Z991,Z991⟩,⟨(R u107 Z1815 107),Z5764,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2590 49),(R (R Z6773 u16 16) u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u124 Z3307 124),(R Z7560 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z7584,(R u1 Z9 1)⟩,⟨Z996,Z4560,Z996,Z996⟩,⟨(R u107 Z1830 107),Z5772,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6781,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z175,Z3579,(R (R Z7755 u40 40) u92 92),Z175⟩,⟨(R u87 Z1178 87),Z4948,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,(R Z6005 u40 40),Z1986,Z1986⟩,⟨Z2770,(R Z6965 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1364,(R Z5326 u22 22),Z1364,Z1364⟩,⟨(R u107 Z2229 107),Z6306,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z7264 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4114,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u87 Z1616 87),(R Z5483 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6566 u64 64) u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7383 u16 16) u40 40),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨Z1018,Z4599,Z1018,Z1018⟩,⟨Z1873,Z5801,Z1873,Z1873⟩,⟨(R u124 Z2659 124),Z6820,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3619,(R Z7784 u40 40),(R u1 Z211 1)⟩,⟨(R u87 Z1194 87),Z4995,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨Z2786,Z7014,Z2786,Z2786⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3828,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1404,Z5380,Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z6370,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2934 113),(R Z7316 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z815 78),Z4292,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1660,(R Z5505 u22 22),Z1660,Z1660⟩,⟨(R u113 Z2506 113),(R Z6626 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7413 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R Z7666 u64 64),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4642,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1889,Z5828,Z1889,Z1889⟩,⟨Z2681,(R Z6845 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z290 78),Z3675,(R Z7806 u40 40),(R u78 Z290 78)⟩,⟨(R u87 Z1232 87),Z5024,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2097 u72 72),Z6154,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2827,(R Z7064 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z568,Z3876,Z568,Z568⟩,⟨(R u29 Z1469 29),Z5408,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2984 124),(R (R Z7337 u16 16) u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4344 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5679,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6694,Z2522,Z2522⟩,⟨(R Z3234 u64 64),(R Z7460 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7701,(R u65 Z118 65)⟩,⟨Z1135,Z4702,Z1135,Z1135⟩,⟨Z1961,Z5871,Z1961,Z1961⟩,⟨Z2734,(R (R Z6873 u40 40) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z356 8),Z3738,(R Z7845 u64 64),(R u8 Z356 8)⟩,⟨(R u90 Z1340 90),Z5046,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2178,Z6222,Z2178,Z2178⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7157 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4062 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u78 Z1561 78),(R Z5465 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2358 109),Z6506,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7359 u16 16) u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z967 87),Z4480,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1773,Z5707,Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R Z6758 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3291 124),(R Z7521 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R Z7599 u40 40),(R u65 Z19 65)⟩,⟨Z1000,Z4570,Z1000,Z1000⟩,⟨Z1851,Z5777,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6788,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3587,(R (R Z7767 u64 64) u92 92),Z187⟩,⟨(R u87 Z1182 87),(R Z4956 u22 22),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1992,Z6014,Z1992,Z1992⟩,⟨Z2774,Z6974,Z2774,Z2774⟩⟩,⟨⟨(R Z481 u14 14),Z3800,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1371,Z5356,Z1371,Z1371⟩,⟨(R u107 Z2234 107),Z6322,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R Z7294 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z767 79),(R Z4254 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1626,(R Z5488 u22 22),Z1626,Z1626⟩,⟨(R Z2483 u111 111),(R Z6578 u40 40),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,(R (R Z7646 u40 40) u92 92),(R u1 Z37 1)⟩,⟨Z1025,Z4608,Z1025,Z1025⟩,⟨Z1877,Z5806,Z1877,Z1877⟩,⟨(R u124 Z2663 124),Z6825,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7789,(R u65 Z227 65)⟩,⟨(R u87 Z1198 87),Z5000,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2046 u111 111),(R Z6106 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2804,(R Z7023 u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z521 43),Z3842,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1410 u92 92),Z5385,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),Z6386,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2952,(R (R Z7322 u16 16) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1667,Z5665,Z1667,Z1667⟩,⟨(R u113 Z2510 113),Z6646,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3195,Z7426,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7673 u40 40),(R u65 Z69 65)⟩,⟨Z1122,Z4652,Z1122,Z1122⟩,⟨(R u45 Z1899 45),Z5837,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),(R Z6850 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3684,(R Z7816 u64 64),Z300⟩,⟨Z1240,Z5030,Z1240,Z1240⟩,⟨(R Z2101 u72 72),(R Z6170 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2831 87),(R Z7101 u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z588 u16 16),Z3880,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),Z5414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6450,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7341 u16 16),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4352 u22 22),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1742,Z5683,Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6710 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3239,(R Z7476 u40 40),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R Z7717 u64 64),(R u65 Z128 65)⟩,⟨Z1139,Z4716,Z1139,Z1139⟩,⟨(R Z1966 u40 40),Z5962,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2746,(R Z6885 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3759,(R Z7851 u64 64),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1350 90),Z5052,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2204,(R Z6238 u16 16),Z2204,Z2204⟩,⟨Z2870,(R (R Z7162 u40 40) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z709 78),Z4082,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1565 78),(R Z5469 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6522,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u107 Z3044 107),(R (R Z7364 u16 16) u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z971,Z4492,Z971,Z971⟩,⟨Z1781,Z5756,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z6766 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3296 124),Z7534,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z7611 u64 64),(R u65 Z23 65)⟩,⟨Z1004,Z4582,Z1004,Z1004⟩,⟨(R Z1860 u40 40),Z5782,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2644,(R Z6800 u40 40),Z2644,Z2644⟩⟩,⟨⟨Z191,Z3601,Z7772,Z191⟩,⟨(R u87 Z1186 87),(R Z4960 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,⟨Z2778,(R Z6986 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z486 78),Z3814,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1383,Z5361,Z1383,Z1383⟩,⟨(R (R u107 Z2241 107) u111 111),Z6338,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2892,(R (R Z7301 u16 16) u40 40),Z2892,Z2892⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4267,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R Z1646 u16 16),(R Z5494 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2491 49),Z6594,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3139 109),(R Z7392 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,Z7653,(R u1 Z41 1)⟩,⟨Z1034,Z4624,Z1034,Z1034⟩,⟨Z1881,Z5812,Z1881,Z1881⟩,⟨(R u124 Z2668 124),Z6835,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z244 u77 77),Z3651,(R Z7793 u64 64),(R Z244 u77 77)⟩,⟨(R u8 Z1218 8),Z5014,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2077,Z6122,Z2077,Z2077⟩,⟨(R Z2812 u23 23),(R Z7033 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z547 107),Z3849,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,Z5391,Z1419,Z1419⟩,⟨(R u107 Z2277 107),Z6402,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2971 u26 26),(R Z7327 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4322 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1674 u92 92),Z5670,(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2514 113),(R Z6666 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3205,(R Z7443 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R (R Z7677 u40 40) u64 64),(R u1 Z89 1)⟩,⟨Z1127,Z4672,Z1127,Z1127⟩,⟨(R u109 Z1925 109),Z5855,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z6862 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3713,(R Z7831 u64 64),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1254,Z5035,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7122 u40 40),Z2840,Z2840⟩⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,⟨(R u29 Z1489 29),(R Z5446 u22 22),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2330 45),Z6466,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3011 43),(R Z7345 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 Z929 90),(R Z4366 u22 22),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z6725 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3246,(R Z7500 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3550,(R Z7734 u92 92),(R u8 Z146 8)⟩,⟨Z1143,(R Z4937 u22 22),Z1143,Z1143⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R Z2757 u22 22),(R Z6920 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z5317 u22 22),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2874,(R Z7179 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z713 78),Z4090,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1579,(R Z5474 u22 22),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6538 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3083 124),(R Z7368 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z986,Z4500,Z986,Z986⟩,⟨(R u43 Z1792 43),Z5761,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2577 49),(R Z6770 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u124 Z3302 124),(R Z7553 u40 40),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7619 u40 40),(R u65 Z27 65)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨Z1866,Z5794,Z1866,Z1866⟩,⟨Z2651,(R Z6812 u40 40),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z7778,(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R Z4965 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2021 u40 40),(R Z6062 u92 92),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2782,(R Z7003 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z492 78),Z3820,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1399,Z5375,Z1399,Z1399⟩,⟨(R u43 Z2246 43),Z6354,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2921 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z4280,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5499 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6602,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,Z7402,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7658,(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),Z4628,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1885,Z5823,Z1885,Z1885⟩,⟨(R u124 Z2672 124),(R Z6841 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3656,(R Z7802 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5019,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2086,Z6138,Z2086,Z2086⟩,⟨Z2818,(R Z7056 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3868,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5399,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (R Z7333 u16 16) u92 92),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4330 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1678,Z5674,Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,(R (R Z7452 u64 64) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R Z7686 u64 64),(R u1 Z104 1)⟩,⟨Z1131,Z4690,Z1131,Z1131⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z6869 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3722,(R Z7837 u40 40),(R u79 Z344 79)⟩,⟨(R u90 Z1290 90),Z5040,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2174,Z6202,Z2174,Z2174⟩,⟨Z2853,Z7141,Z2853,Z2853⟩⟩,⟨⟨(R Z612 u92 92),Z3926,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1556 90),(R Z5450 u22 22),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2335 45),Z6486,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3019 43),(R (R Z7354 u16 16) u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z958 u23 23),Z4474,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1769,Z5700,Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R Z6742 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3260 u111 111),(R Z7506 u40 40),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3557,(R (R Z7742 u40 40) u92 92),(R u8 Z159 8)⟩,⟨Z1147,Z4944,Z1147,Z1147⟩,⟨Z1982,(R Z5990 u92 92),Z1982,Z1982⟩,⟨Z2763,(R (R Z6931 u16 16) u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5321 u22 22),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2224 43),(R Z6274 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R Z7232 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z4102,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u87 (R u79 Z1606 79) 87),(R Z5479 u22 22),(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6554 u92 92),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 Z3099 124),(R (R Z7376 u16 16) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z992,Z4554,Z992,Z992⟩,⟨(R u107 Z1818 107),Z5766,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R Z6774 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u124 Z3308 124),(R Z7563 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42667 ok42667)
