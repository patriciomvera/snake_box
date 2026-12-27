import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s24998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495538143256) (lf 57349) (lf 57349)) (node (lf 11879653513) (lf 7822239225953552613400) (lf 11879653513) (lf 11879653513)) (node (lf 105015911243935) (lf 9298023806540972556346) (lf 105015911243935) (lf 105015911243935)) (node (lf 68727597867109) (lf 8781397866791225835556) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 92368171745412) (lf 107215269593152) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189316623) (lf 6715425577628246376478) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 116009885728810) (lf 1744981) (lf 1744981)) (node (lf 139104664527069) (lf 1044931877553012784) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516071190675) (lf 94566053412880) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 837761897721184296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353237) (lf 801715504489578504) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 303139) (lf 138546787581968) (lf 303139) (lf 303139)) (node (lf 94905178115550791936065562) (lf 810743598491795502) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7315742795) (lf 8560172032700990390284) (lf 7315742795) (lf 7315742795)) (lf 3391835))) (node (node (node (lf 1597587) (lf 878300893987373086) (lf 1597587) (lf 1597587)) (node (lf 129205167022219) (lf 864774699392434200) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953575601) (lf 1144019866924712000) (lf 12953575601) (lf 12953575601)) (node (lf 1103514964915290292) (lf 882795691481989156) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13624500363) (lf 774702701744422928) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 9297996769550045495326) (lf 131403519221927) (lf 131403519221927)) (node (lf 679959) (lf 134148203995196) (lf 679959) (lf 679959)) (node (lf 140204578824383) (lf 1062953972912341052) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3691175943) (lf 864790088797028368) (lf 3691175943) (lf 3691175943)) (node (lf 11363716799950764670996) (lf 1144006672785539112) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1990891) (lf 8707502790911056789516) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 125905692598437) (lf 9371657641756916432920) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124085) (lf 9371810776238875213870) (lf 4094124085) (lf 4094124085)) (node (lf 13429720636300764741676) (lf 8707601871202370748430) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 107213658636328) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 9298113859841822457880) (lf 59926403964941) (lf 59926403964941)) (node (lf 125357547602052) (lf 1144030862041055308) (lf 125357547602052) (lf 125357547602052)) (node (lf 70926621122665) (lf 8560081975002093977638) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 43433863667727) (lf 810734797835190288) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 954849990474891294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901705) (lf 8781280757807751200776) (lf 8120901705) (lf 8120901705)) (node (lf 17249067201) (lf 9445831974898843418734) (lf 17249067201) (lf 17249067201))) (node (node (lf 972861642219094152) (lf 1144014369366392848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292339) (lf 9371765739143089799212) (lf 12819292339) (lf 12819292339)) (node (lf 15638241477) (lf 7231862344203410636812) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 864790092555223092) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040911023) (lf 1152999578522845198) (lf 16040911023) (lf 16040911023)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 107214598160438) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 78070896099342) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114816747) (lf 9002803834970951778346) (lf 17114816747) (lf 17114816747))) (node (node (lf 1140957193) (lf 864783491727163408) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 7084333443002902364200) (lf 11879702701) (lf 11879702701)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (lf 3211535)) (node (node (lf 1302559) (lf 5100863504) (lf 1302559) (lf 1302559)) (node (lf 12953493673) (lf 1144008871808401452) (lf 12953493673) (lf 12953493673)) (node (lf 16577847527) (lf 7231916387398939181068) (lf 16577847527) (lf 16577847527)) (lf 3359055)) (node (node (lf 57727112224777) (lf 7822203197156533583896) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 864791189114060854) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248886961) (lf 9002812830075578630164) (lf 17248886961) (lf 17248886961)) (lf 98960543219728)))) (node (node (node (node (lf 1138821) (lf 878307490654584856) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 140200551833775) (lf 9298113878533520130106) (lf 140200551833775) (lf 140200551833775)) (node (lf 68727329169461) (lf 8707628904894762926116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 1144021520621748288) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 810734802398773278) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 1062965521945559082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609606910172) (lf 1153018270220517424) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 117110136316053) (lf 819750793317302288) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 864783492532666408) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810649) (lf 1098953083654209544) (lf 1810649) (lf 1810649)) (lf 3162407)) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 102816351084699) (lf 9371765740242601426990) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255266859) (lf 8707908114877520871436) (lf 8255266859) (lf 8255266859)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 83570937364504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 565315) (lf 1144019866924728384) (lf 565315) (lf 565315)) (node (lf 8121147507) (lf 1153011673150750756) (lf 8121147507) (lf 8121147507))) (node (node (lf 42334217707533) (lf 837753097467133968) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 864777995108745246) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777875) (lf 1062965523690389572) (lf 1777875) (lf 1777875)) (node (lf 1153061708850118846) (lf 1153029265336860732) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12282175639) (lf 954862082686615568) (lf 12282175639) (lf 12282175639)) (node (lf 134702322573477) (lf 7822203208151649861676) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929278100447367282850) (lf 6272559594774731063308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522869)) (node (node (lf 125906229436549) (lf 6715371531134182948888) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389107771) (lf 819754096281436212) (lf 8389107771) (lf 8389107771)) (node (lf 16980484325) (lf 9002758783581515202574) (lf 16980484325) (lf 16980484325)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 107213927071788) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 9372080980121890029592) (lf 33538393350157) (lf 33538393350157)) (node (lf 126457193447558) (lf 74772361216008) (lf 126457193447558) (lf 126457193447558)) (node (lf 13872496543863466164312) (lf 1044926379994873894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 783713206178758790) (lf 86866250678288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 1144001175227400222) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564368537) (lf 639585917903945736) (lf 14564368537) (lf 14564368537)) (lf 2105537)) (node (node (lf 3959676955) (lf 102259816349712) (lf 3959676955) (lf 3959676955)) (node (lf 16577454263) (lf 864785691287486508) (lf 16577454263) (lf 16577454263)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 774702703892070424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956087) (lf 1135006070465986612) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144045712696983726) (lf 6567779561946705330196) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3383707))) (node (node (node (lf 1122313) (lf 107214866546746) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 7822194193255813709854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124504285601103884) (lf 81369430982676) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2072701) (lf 855777391849996330) (lf 2072701) (lf 2072701))) (node (node (lf 10035244958226898321416) (lf 92367030124560) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879686313) (lf 6715425583125804515368) (lf 11879686313) (lf 11879686313)) (node (lf 1663131) (lf 747672308961034248) (lf 1663131) (lf 1663131)) (lf 3375385)) (node (node (lf 104464276209814) (lf 139646433034256) (lf 104464276209814) (lf 104464276209814)) (node (lf 105565331554472) (lf 94566053691436) (lf 105565331554472) (lf 105565331554472)) (node (lf 15503777959) (lf 9445525676248111906828) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 11879653543) (lf 6715425574329711493144) (lf 11879653543) (lf 11879653543)) (node (lf 106115691405487) (lf 9298023804341949300790) (lf 106115691405487) (lf 106115691405487)) (node (lf 7852679219) (lf 1098959680723976212) (lf 7852679219) (lf 7852679219)) (lf 105564055535632)))) (node (node (node (node (lf 1138823) (lf 954870333587488792) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 7822257240352062128152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9371810785588751548574) (lf 954868679756546112) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 139104664576181) (lf 7231916400593078714404) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033287691) (lf 116561319460942) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 116010288382000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70927023726655) (lf 9003074054247129382960) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 954862087250813074) (lf 95662612267024) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412517) (lf 9298023796645367906344) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 8781695088973470040072) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 1351717) (lf 6862900447727854010392) (lf 1351717) (lf 1351717)) (node (lf 1126004372998078618) (lf 7822257252446690033710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846282987) (lf 9445795892225754628108) (lf 16846282987) (lf 16846282987)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 954870333990141982) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 83570937397272) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 1135012667536113728) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 8707908128071660404772) (lf 8523800631) (lf 8523800631))) (node (node (lf 94567463469188) (lf 83568118398992) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403384971407) (lf 9371810767442782191646) (lf 131403384971407) (lf 131403384971407)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635)) (node (lf 70927023841345) (lf 1071986461069115452) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6715326495144419672198) (lf 837769590141796368) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 7084360466799689891884) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047258149) (lf 8559955859918876213260) (lf 7047258149) (lf 7047258149)) (lf 3359035)) (node (node (lf 8412526037914533249156) (lf 756688305382555672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311917) (lf 837768491838160948) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135037413930598572) (lf 7010555459613533536270) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473785))) (node (node (node (lf 1006706695) (lf 1135014320159031342) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 6862945487022662680606) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 950352989259120652) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523849851) (lf 8707718977986822127654) (lf 8523849851) (lf 8523849851))) (node (node (lf 95668115988614) (lf 86869471903760) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941055115281) (lf 6862963506918730334248) (lf 26941055115281) (lf 26941055115281)) (node (lf 761883) (lf 9445372551661757775880) (lf 761883) (lf 761883)) (lf 3252619)) (node (node (lf 12550627475) (lf 1144016568389681168) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322663) (lf 864785694508711980) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003074085041038983332) (lf 6567806579146423091212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424585)) (node (node (lf 26940786663461) (lf 9297933715856727310360) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148527) (lf 1135006070466347060) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040927409) (lf 747678906030800916) (lf 16040927409) (lf 16040927409)) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 107214866939962) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 6641611579735509680158) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339913230) (lf 1098994317488193556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329366077) (lf 1071950177185005610) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 810742494416699408) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7822230227550390878248) (lf 1466419) (lf 1466419)) (node (lf 6241820749) (lf 9002758780282980319240) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 253977) (lf 139646433067024) (lf 253977) (lf 253977)) (node (lf 105565197238424) (lf 9298113870836938735660) (lf 105565197238424) (lf 105565197238424)) (node (lf 66527500509225) (lf 882782497342455820) (lf 66527500509225) (lf 66527500509225)) (lf 3473749)) (node (node (lf 15637749927) (lf 810731500911099928) (lf 15637749927) (lf 15637749927)) (node (lf 106115691372703) (lf 9371900852629469298742) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515)) (lf 13086851088)))) (node (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 864774696171208728) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592305) (lf 105558351380544) (lf 4362592305) (lf 4362592305)) (node (lf 134705544077493) (lf 9445525689442251440164) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13624254603) (lf 1135023667417153620) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371765731446508404766) (lf 97318524510351) (lf 97318524510351)) (node (lf 778329) (lf 127557509644348) (lf 778329) (lf 778329)) (node (lf 115457138711701987074490430) (lf 1071954575231516722) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080579607) (lf 1135002771930857488) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299797) (lf 92367030386728) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 6051171644292049518604) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 88255274378863047984037892) (lf 711652309242986520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026805) (lf 864786791201767470) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772246187) (lf 6125057700878335901710) (lf 15772246187) (lf 15772246187)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1144001175226966046) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 83570937413656) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 139646433083464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114783975) (lf 9445795905419894161444) (lf 17114783975) (lf 17114783975))) (node (node (lf 1171471) (lf 1143997876691730448) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1144001175227039774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 630578718649188360) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 1153055653616320572) (lf 17249067261) (lf 17249067261))) (node (node (lf 10330573011789929414664) (lf 100060793061392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 9297969755648862617644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 88859811120685952419553314) (lf 9297915701458217795608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8389107757) (lf 864790089333997620) (lf 8389107757) (lf 8389107757)) (node (lf 13503584176538450182190) (lf 855761998687207438) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 107214463926324) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 9297915704756752678942) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123517960) (lf 950367282910494732) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16980599027) (lf 792726996932493354) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175854093) (lf 783718697226534928) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132681343016) (lf 9297933724652820332584) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (lf 3547567)) (node (node (lf 499733) (lf 954868679756480528) (lf 499733) (lf 499733)) (node (lf 12282405017) (lf 94563235069996) (lf 12282405017) (lf 12282405017)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463)) (lf 3440973)) (node (node (lf 57727649128487) (lf 7084333434206809341976) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 837769594302578742) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941737) (lf 8707655917696434176020) (lf 1941737) (lf 1941737)) (lf 107212584452112))) (node (node (node (lf 79791760605869319544422404) (lf 105564055633984) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637904994347) (lf 7822203200455068467230) (lf 34637904994347) (lf 34637904994347)) (node (lf 1745107) (lf 116009483075620) (lf 1745107) (lf 1745107)) (node (lf 114852565098911132447113276) (lf 801737494722134064) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46732801155093) (lf 94562832187408) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213615283) (lf 6863008542915004121128) (lf 133603213615283) (lf 133603213615283)) (node (lf 761933) (lf 792708305234821128) (lf 761933) (lf 761933)) (lf 3473695)) (node (node (lf 4362330137) (lf 139646433083408) (lf 4362330137) (lf 4362330137)) (node (lf 33539064487979) (lf 9372080991117006307372) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257833) (lf 1098955282677465100) (lf 15638257833) (lf 15638257833)) (lf 3408215)) (node (node (lf 128104984289445) (lf 9297969744653746339864) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117023) (lf 864793388137316410) (lf 140200686117023) (lf 140200686117023)) (node (lf 2007157) (lf 6494001601647080685604) (lf 2007157) (lf 2007157)) (lf 138551552344080))))) (node (node (node (node (node (lf 90119) (lf 837759151089598488) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 819738703118647320) (lf 15637815465) (lf 15637815465)) (node (lf 140200551866543) (lf 9371810782835944980538) (lf 140200551866543) (lf 140200551866543)) (node (lf 68727597867093) (lf 6494019616045590200356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 756688309476966532) (lf 1135012670153392192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060967) (lf 6862999530218191224862) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 950363986388828202) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131228) (lf 1062946276330930224) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108257235091) (lf 1135001672419213328) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929061900174174208146) (lf 9297996775047603634216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778319) (lf 855758700152324104) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 319523) (lf 139646433427472) (lf 319523) (lf 319523)) (node (lf 105015911276715) (lf 9297969756748374245422) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315742763) (lf 8707745985290935238668) (lf 7315742763) (lf 7315742763)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 819744752982736926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 9298023787849274884120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 17248559295) (lf 954868679756595264) (lf 17248559295) (lf 17248559295)) (node (lf 9298262528114529304756) (lf 1044925280483246116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1155085) (lf 783709901133381648) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 9371783745845017919518) (lf 105015240155279) (lf 105015240155279)) (node (lf 581655) (lf 140746078969916) (lf 581655) (lf 581655)) (node (lf 1153061709118619886) (lf 1098982770468175932) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10268893331) (lf 98960878764048) (lf 10268893331) (lf 10268893331)) (node (lf 12148170917) (lf 783720897994670124) (lf 12148170917) (lf 12148170917)) (node (lf 1925283) (lf 9445372553860781031436) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 99517145063557) (lf 6346436649659320827928) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723570860085) (lf 95665565319214) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980484331) (lf 6272640660667535507470) (lf 16980484331) (lf 16980484331)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 819749701120606252) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 9371900836136794882072) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026937276495052932) (lf 138546787582028) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 113643749955258445950943320) (lf 9002803832771928522790) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 81604190059559036492267526) (lf 819741997224149008) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 9298113863140357341214) (lf 1450033) (lf 1450033)) (node (lf 5973286937) (lf 9002641686692668473352) (lf 5973286937) (lf 5973286937)) (lf 2105597)) (node (node (lf 1269787) (lf 864793387331960848) (lf 1269787) (lf 1269787)) (node (lf 12282388647) (lf 7084387488397454164012) (lf 12282388647) (lf 12282388647)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 127005338427527) (lf 6862963498122637312024) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823350956091) (lf 9298023803242437673012) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114718383) (lf 7231979438893234110478) (lf 17114718383) (lf 17114718383)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 1135014320695902262) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 774706002158518302) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601153092) (lf 116008006680590) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114816699) (lf 9445525692740786323498) (lf 17114816699) (lf 17114816699))) (node (node (lf 26939175837705) (lf 92363808899088) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702697) (lf 783718698971414568) (lf 11879702697) (lf 11879702697)) (node (lf 2056403) (lf 8781388844198808289288) (lf 2056403) (lf 2056403)) (lf 3375377)) (node (node (lf 4228112399) (lf 116553870278672) (lf 4228112399) (lf 4228112399)) (node (lf 12953493657) (lf 94566053675052) (lf 12953493657) (lf 12953493657)) (node (lf 16040911047) (lf 8560081960708442816524) (lf 16040911047) (lf 16040911047)) (lf 3408207)) (node (node (lf 57727649128457) (lf 783709906099617816) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216607263) (lf 864791189248278582) (lf 69823216607263) (lf 69823216607263)) (node (lf 1908913) (lf 855765297222090772) (lf 1908913) (lf 1908913)) (lf 107214597963792)))) (node (node (node (node (lf 1204357) (lf 107212584845336) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 837753098406936600) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833759) (lf 1135009369001230394) (lf 140200551833759) (lf 140200551833759)) (node (lf 64328208916533) (lf 9445498667844487168036) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 2885787659) (lf 13086867528) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 9297969747952281223198) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974708232082422267924) (lf 1071972721200316458) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1139548161054703836) (lf 8707718983484380266544) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136283269) (lf 837765192095219728) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661834773) (lf 864783492666884136) (lf 33538661834773) (lf 33538661834773)) (node (lf 17181671640) (lf 1152996279987961864) (lf 17181671640) (lf 17181671640)) (lf 3211559)) (node (node (lf 1368227) (lf 6420178589958019465240) (lf 1368227) (lf 1368227)) (node (lf 138001260109995) (lf 7084387489496965791790) (lf 138001260109995) (lf 138001260109995)) (node (lf 7181262891) (lf 9003056020057410568204) (lf 7181262891) (lf 7181262891)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 107212987498526) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1134990677303164952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1614019) (lf 954868682172563520) (lf 1614019) (lf 1614019)) (node (lf 8523817079) (lf 7231979450987862016036) (lf 8523817079) (lf 8523817079))) (node (node (lf 5167751181) (lf 864774695634010128) (lf 5167751181) (lf 5167751181)) (node (lf 131403384971431) (lf 7822284265248361283614) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777863) (lf 1098994320709419076) (lf 1777863) (lf 1777863)) (node (lf 1148555360443678910) (lf 1062977062656868412) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10671546515) (lf 98964099989520) (lf 10671546515) (lf 10671546515)) (node (lf 12148056213) (lf 783720901215895596) (lf 12148056213) (lf 12148056213)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 6862945483724127797272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 9297978767246163886132) (lf 4362575925) (lf 4362575925)) (node (lf 15906676909) (lf 6494019603950962294798) (lf 15906676909) (lf 15906676909)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 810743601377476654) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 6346436652957855711262) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259987013) (lf 116007604027400) (lf 57729259987013) (lf 57729259987013)) (node (lf 13872528070710259417176) (lf 1062940778772791334) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 86871016292486) (lf 86866519113744) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941189333009) (lf 9372080983420424912926) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777817) (lf 7010402333927667777544) (lf 1777817) (lf 1777817)) (lf 3162371)) (node (node (lf 10671579283) (lf 954865381221548048) (lf 10671579283) (lf 10671579283)) (node (lf 12282290327) (lf 864785691555921964) (lf 12282290327) (lf 12282290327)) (node (lf 16443547845) (lf 9445471633052583362572) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 8486322021408760414342) (lf 774702704026288152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 1135006070466002996) (lf 35738356146207) (lf 35738356146207)) (node (lf 1958125) (lf 738671706776043540) (lf 1958125) (lf 1958125)) (lf 3408255))) (node (node (node (lf 22541129293831) (lf 107214866579514) (lf 22541129293831) (lf 22541129293831)) (node (lf 1062946280693907620) (lf 774706005379743774) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920488879339946054) (lf 116008409333780) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926889558125) (lf 882798990016872490) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1204243) (lf 1134999473395925008) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 6862999535715749363752) (lf 12953460909) (lf 12953460909)) (node (lf 2056347) (lf 7010510420318724866056) (lf 2056347) (lf 2056347)) (lf 3408153)) (node (node (lf 104464276209806) (lf 116553870311440) (lf 104464276209806) (lf 104464276209806)) (node (lf 105565331554456) (lf 1135001672419491884) (lf 105565331554456) (lf 105565331554456)) (node (lf 9076870068535266164902) (lf 801717703512834060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445)) (node (node (lf 97318121824393) (lf 6862999526919656341528) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691405471) (lf 9371810780636921724982) (lf 106115691405471) (lf 106115691405471)) (node (lf 111830139851395719213236274) (lf 1153002877057728532) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 105557613084688)))) (node (node (node (node (lf 1204359) (lf 83570937061400) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 837753101628162072) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371806279240076607646) (lf 105561169920064) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139104664461525) (lf 8560081973902582349860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722763) (lf 13087211598) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585039) (lf 7822239229252087496734) (lf 61027123585039) (lf 61027123585039)) (node (lf 9002984002601856041108) (lf 116010422599730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 115457138711704186634747998) (lf 9445831940813982957616) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7822230218758660702340) (lf 95662746484752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412501) (lf 9371810772940340330536) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 9003074032256896827400) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 29140078370853) (lf 7084261376612771282968) (lf 29140078370853) (lf 29140078370853)) (node (lf 1126004372998013082) (lf 9371783754641110941742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 9445831921022773657612) (lf 16040943819) (lf 16040943819)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 107212987891742) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1134990677303197720) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 1144019866925072448) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798647) (lf 8781695104366632828964) (lf 7986798647) (lf 7986798647))) (node (node (lf 11543879818) (lf 954846689523597328) (lf 11543879818) (lf 11543879818)) (node (lf 105015105872015) (lf 954849988058873886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728663) (lf 6051162634893771505672) (lf 1728663) (lf 1728663)) (node (lf 70927023808577) (lf 1099008059235991612) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1253401) (lf 864791188308672528) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 810742495758942252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693637) (lf 8707529812508821061644) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 756688305516773400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 837768494790950964) (lf 8389140541) (lf 8389140541)) (node (lf 1957999) (lf 8781442890692871716878) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 7084306415907579953182) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123534404) (lf 950356287794053132) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8389615675) (lf 9445588740936546369574) (lf 8389615675) (lf 8389615675))) (node (node (lf 783713206178758790) (lf 1134993975837704208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605713) (lf 7084324435803647606824) (lf 35737416605713) (lf 35737416605713)) (node (lf 1007699) (lf 666607515668217864) (lf 1007699) (lf 1007699)) (lf 3293443)) (node (node (lf 12550627467) (lf 105557948629008) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449944167) (lf 765688906493804556) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 22542605918217) (lf 9371720692151699734552) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 1144013269855305780) (lf 34638576148511) (lf 34638576148511)) (node (lf 2105583) (lf 6494019607249497178132) (lf 2105583) (lf 2105583)) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 1135014320964337722) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 6715398556030482104350) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644899552838074382) (lf 1098959680724262932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 114852675792889672658419804) (lf 1098971775351881770) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801122323) (lf 819749693805658128) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439284441139) (lf 810740299956912168) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369941) (lf 6494019600652427411464) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 253969) (lf 116553870327824) (lf 253969) (lf 253969)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 13282196222757368004648) (lf 1044912086343712780) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490133)) (node (node (lf 128104447402121) (lf 810731501045317656) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200686117047) (lf 1135007169977974838) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577880243) (lf 9445615752638705991700) (lf 16577880243) (lf 16577880243)) (lf 10939727888)))) (node (node (node (node (lf 1335435) (lf 1144021517937393688) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 864774696439644184) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362575921) (lf 954868679756578880) (lf 4362575921) (lf 4362575921)) (node (lf 1135041812513980628) (lf 801730897652367396) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11476787339) (lf 1144052856904466556) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221931) (lf 7084387480700872769566) (lf 131403519221931) (lf 131403519221931)) (node (lf 974937) (lf 129756532932668) (lf 974937) (lf 974937)) (node (lf 115457101795695841518534718) (lf 1098976173398392882) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691192343) (lf 1144009971319816208) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 92367030419496) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 6493893502061884063756) (lf 1990887) (lf 1990887)) (lf 3522861)) (node (node (lf 88255274414891845003001860) (lf 7822131139562495524888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575931) (lf 7822284274044454305838) (lf 4362575931) (lf 4362575931)) (node (lf 1941613) (lf 6493992582353198022670) (lf 1941613) (lf 1941613)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 1144021518340046878) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 1134990677303214104) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 116553870327884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114783927) (lf 765703200144965670) (lf 17114783927) (lf 17114783927))) (node (node (lf 25840603766799) (lf 756691601501437968) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 954849988058923038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385289) (lf 7010393326728413020168) (lf 5973385289) (lf 5973385289)) (node (lf 141304359002305) (lf 9003074061943710777406) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10268893321) (lf 954863182198259728) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 6863008545114027376684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778560549) (lf 6567779557548658819084) (lf 6778560549) (lf 6778560549)) (lf 3211583)) (node (node (lf 88859811084653856798556166) (lf 9371702677753190219800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 864790089602433076) (lf 1564735) (lf 1564735)) (node (lf 17114718443) (lf 1044913185855340558) (lf 17114718443) (lf 17114718443)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 107214463942708) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 6641602572536254922782) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1062965519932293132) (lf 5302231115) (lf 5302231115)) (node (lf 16980599019) (lf 7231916403891613597738) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973577) (lf 810740295393411088) (lf 1140973577) (lf 1140973577)) (node (lf 11215841098488869093392) (lf 9371720700947792756776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608356753915930) (lf 6493992579054663139336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761)) (node (node (lf 499725) (lf 105561169854480) (lf 499725) (lf 499725)) (node (lf 12953510057) (lf 954857684640268332) (lf 12953510057) (lf 12953510057)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375)) (lf 3457357)) (node (node (lf 57727112241161) (lf 783709902878392344) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 9297996782744185028662) (lf 69823216705567) (lf 69823216705567)) (node (lf 2105581) (lf 9002803822876323872788) (lf 2105581) (lf 2105581)) (lf 107212987154448))) (node (node (node (lf 92919001325701) (lf 107215269232704) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189349391) (lf 783713204634501150) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 950352991003951142) (lf 1728707) (lf 1728707)) (node (lf 141304224768237) (lf 9002812845468741419056) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5704687637) (lf 94563100622864) (lf 5704687637) (lf 5704687637)) (node (lf 133603213631667) (lf 819747499211669544) (lf 133603213631667) (lf 133603213631667)) (node (lf 1024093) (lf 7010555456314998652936) (lf 1024093) (lf 1024093)) (lf 3490079)) (node (node (lf 204817) (lf 116556286296080) (lf 204817) (lf 204817)) (node (lf 34638576115755) (lf 6862999539014284247086) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638241449) (lf 1152998479011217420) (lf 15638241449) (lf 15638241449)) (lf 3424599)) (node (node (lf 11342749833) (lf 9371756720948718764056) (lf 11342749833) (lf 11342749833)) (node (lf 105015911309487) (lf 864793388271534138) (lf 105015911309487) (lf 105015911309487)) (node (lf 68727597867123) (lf 747687702123823140) (lf 68727597867123) (lf 68727597867123)) (lf 139651063988240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304192119652376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 9297978751853001097240) (lf 15637749897) (lf 15637749897)) (node (lf 140200551866527) (lf 1135009369000837178) (lf 140200551866527) (lf 140200551866527)) (node (lf 68727597867061) (lf 6567806592340562624548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 92369178402950) (lf 1135014321366990912) (lf 92369178402950) (lf 92369178402950)) (node (lf 61026184060943) (lf 7084360459103108497438) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153060609606975724) (lf 1071953475719888944) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516071190661) (lf 1144008871808172048) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929061901273685835922) (lf 9371783751342576058408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1040479) (lf 1044909887320457224) (lf 1040479) (lf 1040479)) (lf 3309861)) (node (node (lf 352291) (lf 1144052852273938448) (lf 352291) (lf 352291)) (node (lf 105015911211163) (lf 9371756733043346669614) (lf 105015911211163) (lf 105015911211163)) (node (lf 7449960523) (lf 9002893890470824935436) (lf 7449960523) (lf 7449960523)) (lf 3490139))) (node (node (node (lf 872488965) (lf 878301993499017246) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810658) (lf 9371810764144247308312) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 17248559281) (lf 105561169969216) (lf 17248559281) (lf 17248559281)) (node (lf 1135041811574325428) (lf 1062939679261163556) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3020038157) (lf 810731499300257808) (lf 3020038157) (lf 3020038157)) (node (lf 131403519221903) (lf 864777994706092062) (lf 131403519221903) (lf 131403519221903)) (node (lf 974871) (lf 140751649374268) (lf 974871) (lf 974871)) (node (lf 1153061709118619838) (lf 1062957271447273532) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10671562903) (lf 98961147199504) (lf 10671562903) (lf 10671562903)) (node (lf 12148170901) (lf 783720898263105580) (lf 12148170901) (lf 12148170901)) (node (lf 1990851) (lf 6051198665889813790732) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 99517413499013) (lf 6420223625954293252120) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094124077) (lf 1135002771931119662) (lf 4094124077) (lf 4094124077)) (node (lf 15906726061) (lf 6494001589552452780046) (lf 15906726061) (lf 15906726061)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 878301994438541356) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1134990677303558168) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 1144052852273938552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13872528070710259515496) (lf 9445525690541763067942) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 96217938911371) (lf 837756396002066448) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 9371900839435329765406) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901657) (lf 9445363544462503018504) (lf 8120901657) (lf 8120901657)) (lf 17249050817)) (node (node (lf 253979) (lf 102259413696528) (lf 253979) (lf 253979)) (node (lf 16577388723) (lf 837764096744439852) (lf 16577388723) (lf 16577388723)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 6715398561535624495238) (lf 7084324427007554584600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211759) (lf 9371810779537410097204) (lf 35738356211759) (lf 35738356211759)) (node (lf 140203773485231) (lf 9002866869972572291086) (lf 140203773485231) (lf 140203773485231)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 878307492936286266) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 774706002426953758) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052438445024641036) (lf 1152999578523033614) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846315707) (lf 801734196187250730) (lf 16846315707) (lf 16846315707))) (node (node (lf 3288473613) (lf 92364077334544) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 783718702192640040) (lf 12953460911) (lf 12953460911)) (node (lf 1728667) (lf 6272640657369000624136) (lf 1728667) (lf 1728667)) (lf 3277077)) (node (node (lf 86441664369572064459407374) (lf 8053653520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12148088985) (lf 1135001672419475500) (lf 12148088985) (lf 12148088985)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015)) (lf 3440975)) (node (node (lf 97318121824421) (lf 9297942723055982067736) (lf 97318121824421) (lf 97318121824421)) (node (lf 96111964126363120197550110) (lf 7822284278442500816950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2105521) (lf 882786895388966932) (lf 2105521) (lf 2105521)) (lf 102265520603152)))) (node (node (node (node (lf 1335429) (lf 107212584878104) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 837753098675372056) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551768223) (lf 105558217130048) (lf 140200551768223) (lf 140200551768223)) (node (lf 112434676543674628493180980) (lf 792723698397610020) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5033271307) (lf 138551552344136) (lf 5033271307) (lf 5033271307)) (node (lf 61027123585067) (lf 9371756724247253647390) (lf 61027123585067) (lf 61027123585067)) (node (lf 9003002018649834406084) (lf 1098994318964588586) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153060609204256988) (lf 8707746005082144538672) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810731505810817156) (lf 864786790262095888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299827) (lf 7822284270745919422504) (lf 64325524299827) (lf 64325524299827)) (node (lf 106994141370981130044981282) (lf 8707718961494147710984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 855786745484361882) (lf 837765193034842158) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040960235) (lf 8781713105571002810380) (lf 16040960235) (lf 16040960235)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 107212987531294) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1143997876692123672) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 8121147447) (lf 8560145024297365651492) (lf 8121147447) (lf 8121147447))) (node (node (lf 94567463469188) (lf 83567715745808) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015105904783) (lf 864777997927317534) (lf 105015105904783) (lf 105015105904783)) (node (lf 2023641) (lf 1099008065611399276) (lf 2023641) (lf 2023641)) (node (lf 2105473) (lf 1099005860212703292) (lf 2105473) (lf 2105473))) (node (node (lf 10671546503) (lf 1135006070465789968) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 9297942734051098345516) (lf 16443154597) (lf 16443154597)) (node (lf 7852597349) (lf 666609714691473420) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 8412526040113757855906) (lf 7084306412609045069848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723839311925) (lf 7084387492795500675124) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980484269) (lf 765690006005432334) (lf 16980484269) (lf 16980484269)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 837765192699297838) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 6641584558137745408030) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 950340894631034892) (lf 40136939708425) (lf 40136939708425)) (node (lf 13872528070710125199448) (lf 1098969576328626214) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 95667109314694) (lf 86866653331472) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416622097) (lf 6641602578033813061672) (lf 35737416622097) (lf 35737416622097)) (node (lf 778333) (lf 8707502788712033533960) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 10671579275) (lf 102262634922000) (lf 10671579275) (lf 10671579275)) (node (lf 16577388711) (lf 864785691690139692) (lf 16577388711) (lf 16577388711)) (node (lf 16443547813) (lf 747674507984289804) (lf 16443547813) (lf 16443547813)) (lf 3375433)) (node (node (lf 8486322024707295297670) (lf 7822194189957278826520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956079) (lf 9298113875234985246772) (lf 69823350956079) (lf 69823350956079)) (node (lf 17248936169) (lf 7231862348601457147924) (lf 17248936169) (lf 17248936169)) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 107214866595898) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707655931444491223180) (lf 9297933719155262193694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423038629232654) (lf 1062965520469164052) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926889558077) (lf 1044928579018129450) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3422724115) (lf 1144006672784883728) (lf 3422724115) (lf 3422724115)) (node (lf 12953460905) (lf 7084360464600666636328) (lf 12953460905) (lf 12953460905)) (node (lf 1126020867216195738) (lf 8560036922513145774088) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3522841)) (node (node (lf 104464276177038) (lf 8053686288) (lf 104464276177038) (lf 104464276177038)) (node (lf 100067639099544) (lf 1144008871808450604) (lf 100067639099544) (lf 100067639099544)) (node (lf 1908841) (lf 8560090967907697573900) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 128104984289447) (lf 7084360455804573614104) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117051) (lf 954863182198439990) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577896691) (lf 7231979442191768993812) (lf 16577896691) (lf 16577896691)) (lf 107215269134352)))) (node (node (node (node (lf 1335431) (lf 83570937323544) (lf 1335431) (lf 1335431)) (node (lf 96218878664843) (lf 9297996766251510611992) (lf 96218878664843) (lf 96218878664843)) (node (lf 1581121) (lf 1135012667535720512) (lf 1581121) (lf 1581121)) (node (lf 139104664461493) (lf 8707655926492527198244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403029131) (lf 138551552344142) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 819742001653530654) (lf 97318524510375) (lf 97318524510375)) (node (lf 9003002017000365523092) (lf 950367285460631602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457138711704186634616894) (lf 855781789896507442) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954862087049461892) (lf 954858784151683088) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 92364077596712) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876163) (lf 9445795890026731372552) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 88253503491431971867082756) (lf 711652308840333336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126002723126591642) (lf 864786790799114286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040943787) (lf 666610814203101198) (lf 16040943787) (lf 16040943787)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 1135014319085289502) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 1143997876692156440) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734143692805) (lf 9372081002112122585152) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114783987) (lf 8781713118765142343716) (lf 17114783987) (lf 17114783987))) (node (node (lf 94567463469188) (lf 83570936971280) (lf 94567463469188) (lf 94567463469188)) (node (lf 131404458746023) (lf 1144001175227007006) (lf 131404458746023) (lf 131404458746023)) (node (lf 2023575) (lf 6272523563778688778248) (lf 2023575) (lf 2023575)) (node (lf 70926889590849) (lf 1153051255569743932) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 13745439023113) (lf 100060390408208) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 7315693605) (lf 9445399575458545303564) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 1368103) (lf 7822176175558769311768) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 9297996781644673400884) (lf 4094074925) (lf 4094074925)) (node (lf 69826438324303) (lf 9445525677347623534606) (lf 69826438324303) (lf 69826438324303)) (lf 3539321))) (node (node (node (lf 2617368583) (lf 837768497676632116) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 756691603649003550) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101460469257547055112) (lf 76971384471564) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523833403) (lf 8781695105466144456742) (lf 8523833403) (lf 8523833403))) (node (node (lf 9346855575561) (lf 1144001175226662928) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 7822194198753371848744) (lf 35737416572945) (lf 35737416572945)) (node (lf 679963) (lf 8559955857719852957704) (lf 679963) (lf 679963)) (lf 3318163)) (node (node (lf 4093861909) (lf 105558217064464) (lf 4093861909) (lf 4093861909)) (node (lf 12953510069) (lf 9371810775139363586092) (lf 12953510069) (lf 12953510069)) (node (lf 7047274535) (lf 7010528436916257636364) (lf 7047274535) (lf 7047274535)) (lf 3375437)) (node (node (lf 57727112241189) (lf 6641611576436974796824) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705591) (lf 9372080995515052818484) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248936113) (lf 765693304540315668) (lf 17248936113) (lf 17248936113)) (lf 83565232717840))) (node (node (node (lf 79790579942186610048679940) (lf 1144021520219095098) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 6862972508620426952734) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 950352990869733412) (lf 696403) (lf 696403)) (node (lf 114852675792889672658288700) (lf 1153014971685634090) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3556974613) (lf 837764092583575568) (lf 3556974613) (lf 3556974613)) (node (lf 63225610018867) (lf 9297969753449839362088) (lf 63225610018867) (lf 63225610018867)) (node (lf 761941) (lf 765686707470549000) (lf 761941) (lf 761941)) (lf 3522845)) (node (node (lf 532511) (lf 8053702672) (lf 532511) (lf 532511)) (node (lf 34638710399027) (lf 1135001672419835948) (lf 34638710399027) (lf 34638710399027)) (node (lf 13282128667113555558440) (lf 1062926485121630220) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539285)) (node (node (lf 11879653541) (lf 7822230218754297856024) (lf 11879653541) (lf 11879653541)) (node (lf 106115691307167) (lf 9372080996614564446262) (lf 106115691307167) (lf 106115691307167)) (node (lf 16846315699) (lf 9445804903823055896596) (lf 16846315699) (lf 16846315699)) (lf 8053612560)))) (node (node (node (node (lf 1597579) (lf 878297595452440606) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 864774696573861912) (lf 102816082649227) (lf 102816082649227)) (node (lf 8657575997) (lf 105561169952832) (lf 8657575997) (lf 8657575997)) (node (lf 1135041812513980596) (lf 9002812838871671652388) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624270987) (lf 711652306021711888) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 7822257243650597011486) (lf 105015240155303) (lf 105015240155303)) (node (lf 729111) (lf 134148203896892) (lf 729111) (lf 729111)) (node (lf 141304358985967) (lf 8707718984583891894322) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3691175955) (lf 819754091852234768) (lf 3691175955) (lf 3691175955)) (node (lf 11363716799950764785700) (lf 954855488033030184) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1892547) (lf 639588116927201292) (lf 1892547) (lf 1892547)) (lf 3178801)) (node (node (lf 99517413531813) (lf 711652312061558808) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311931) (lf 864786794020339758) (lf 68723839311931) (lf 68723839311931)) (node (lf 68726792233005) (lf 738668408241160206) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 810740302842593320) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 1143997876692172824) (lf 33538124898317) (lf 33538124898317)) (node (lf 125358554259650) (lf 116556286296140) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577781943) (lf 792724797909237798) (lf 16577781943) (lf 16577781943))) (node (node (lf 43432789811215) (lf 774706000279355408) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 86869472296990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8120901717) (lf 8559919828922833928200) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 9445804930211334963268) (lf 2105599) (lf 2105599))) (node (node (lf 10268876937) (lf 100063611633680) (lf 10268876937) (lf 10268876937)) (node (lf 11437512780695877238806) (lf 819749698234925100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15906709733) (lf 738667308729532428) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 100617059377319) (lf 6420241640352802766872) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 864790089736650804) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040943791) (lf 1062927584633257998) (lf 16040943791) (lf 16040943791)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1135006073083625524) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 6715389548831227346974) (lf 95119232770189) (lf 95119232770189)) (node (lf 128656485138570) (lf 1098994316951322636) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980598971) (lf 8560081977201117233194) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175854089) (lf 819747494782369808) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132681310224) (lf 6715398561528040243240) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810643) (lf 738665109706276872) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 4093812749) (lf 1135012667535654928) (lf 4093812749) (lf 4093812749)) (node (lf 12953510041) (lf 94566053642284) (lf 12953510041) (lf 12953510041)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863)) (lf 3490125)) (node (node (lf 26940786647049) (lf 783709903146827800) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638307647519) (lf 9371783759039157452854) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941681) (lf 9445525680646158417940) (lf 1941681) (lf 1941681)) (lf 98959536447504))) (node (node (node (lf 756688309476966532) (lf 107215269249088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060971) (lf 9297942726354516951070) (lf 61026184060971) (lf 61026184060971)) (node (lf 1990867) (lf 950356289807319082) (lf 1990867) (lf 1990867)) (node (lf 139105067245805) (lf 855780690384879664) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801122309) (lf 94563234840592) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 9297978760649094119464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810645) (lf 8560081958509419560968) (lf 1810645) (lf 1810645)) (lf 3522847)) (node (node (lf 532505) (lf 1135023662652096528) (lf 532505) (lf 532505)) (node (lf 94905178124558541550665754) (lf 7084360467899201519662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108541542568) (lf 8707718963693170966540) (lf 128108541542568) (lf 128108541542568)) (lf 3490135)) (node (node (lf 15637749925) (lf 7084369463003828371480) (lf 15637749925) (lf 15637749925)) (node (lf 105015911309471) (lf 7822284280641524072506) (lf 105015911309471) (lf 105015911309471)) (node (lf 66528306159669) (lf 7010510435711887654948) (lf 66528306159669) (lf 66528306159669)) (lf 878288798956634136))))) (node (node (node (node (node (lf 1106053) (lf 864780748853870616) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 9371765728147973521432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015642808479) (lf 1135009369000869946) (lf 105015642808479) (lf 105015642808479)) (node (lf 66528305913909) (lf 765702100633337892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 92369178402948) (lf 1144019869408149568) (lf 92369178402948) (lf 92369178402948)) (node (lf 34637770743847) (lf 7822230222052832739358) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762089264516544363790356) (lf 1044951123436044330) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153060609606975708) (lf 1098975073886765104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108257235077) (lf 810743593928343568) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 864783492264230952) (lf 1482805) (lf 1482805)) (node (lf 778271) (lf 1062924286098374664) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 417827) (lf 6198817661073102192664) (lf 417827) (lf 417827)) (node (lf 138001528610987) (lf 6863008546213539004462) (lf 138001528610987) (lf 138001528610987)) (node (lf 7449960491) (lf 9445615748240659480588) (lf 7449960491) (lf 7449960491)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 878304192522305566) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 954846689523990552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140750441922736) (lf 1135012667535769664) (lf 140750441922736) (lf 140750441922736)) (node (lf 2023543) (lf 1098968476816998436) (lf 2023543) (lf 2023543))) (node (node (lf 5167521805) (lf 819738698689216528) (lf 5167521805) (lf 5167521805)) (node (lf 105015105904807) (lf 864777994974527518) (lf 105015105904807) (lf 105015105904807)) (node (lf 103367511432038938879508502) (lf 1153037515835310142) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153061709118554302) (lf 1098986069003108412) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10268893319) (lf 98961281417232) (lf 10268893319) (lf 10268893319)) (node (lf 16443154611) (lf 783720898397323308) (lf 16443154611) (lf 16443154611)) (node (lf 1990819) (lf 6124985642184786214924) (lf 1990819) (lf 1990819)) (lf 3506485)) (node (node (lf 125906229502117) (lf 6641584554839210524696) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 6863008549512073887796) (lf 68723570860077) (lf 68723570860077)) (node (lf 139104127639725) (lf 747675607495917582) (lf 139104127639725) (lf 139104127639725)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 878307491996762156) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1143997876692516888) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 13872528070710259515480) (lf 9002812839971183280166) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 96217938911367) (lf 864777994168942608) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 1134993975838441502) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777877) (lf 6493893499862860808200) (lf 1777877) (lf 1777877)) (lf 17249050817)) (node (node (lf 483355) (lf 102259682131984) (lf 483355) (lf 483355)) (node (lf 12819292327) (lf 9297996777246626889772) (lf 12819292327) (lf 12819292327)) (node (lf 15906676933) (lf 8781388846397831544844) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 8486322024707362447522) (lf 774702703623634968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211743) (lf 1135006070465953844) (lf 35738356211743) (lf 35738356211743)) (node (lf 140203773452463) (lf 9445831922122285285390) (lf 140203773452463) (lf 140203773452463)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 102265520717882) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 774706002561171486) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 950352989795991572) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250171) (lf 8707664936990316838954) (lf 16846250171) (lf 16846250171))) (node (node (lf 3288473609) (lf 954855485616750608) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766697) (lf 9371729708147047514152) (lf 106114751766697) (lf 106114751766697)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (lf 3293461)) (node (node (lf 87421510402190) (lf 138546787188752) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953395353) (lf 1144008871808434220) (lf 12953395353) (lf 12953395353)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 11342766245) (lf 9371729699350954491928) (lf 11342766245) (lf 11342766245)) (node (lf 106115691405495) (lf 864791192066850870) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153052362330144944) (lf 1062930883168141332) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 107214866432016)))) (node (node (node (node (lf 1597573) (lf 107212584894488) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 837753098809589784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9371810785588751548590) (lf 105558351347776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 139104664576213) (lf 7010555471708161441828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2885804043) (lf 116561319460940) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 6863008537417445982238) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117540287063797563540) (lf 1153037514493132842) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 9445615768031868780592) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 95662343831568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 864783495485456424) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 8707908112678497615880) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 1466531) (lf 6715326495137909162008) (lf 1466531) (lf 1466531)) (node (lf 1126004372998078634) (lf 837765193303277614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726059) (lf 9003074034455920082956) (lf 15906726059) (lf 15906726059)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 107212987547678) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 954846689524023320) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 7986896951) (lf 8707718976887310499876) (lf 7986896951) (lf 7986896951))) (node (node (lf 9463480452) (lf 83567984181264) (lf 9463480452) (lf 9463480452)) (node (lf 131404458746027) (lf 9298023791147809767454) (lf 131404458746027) (lf 131404458746027)) (node (lf 1777815) (lf 5239505895649074839560) (lf 1777815) (lf 1777815)) (node (lf 70927023841401) (lf 1153049056546455612) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12282224791) (lf 1144013269854748688) (lf 12282224791) (lf 12282224791)) (node (lf 16443154581) (lf 6862999537914772619308) (lf 16443154581) (lf 16443154581)) (node (lf 7047258181) (lf 7231790286609372577804) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 756688305114120216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 837768491569725492) (lf 4362575917) (lf 4362575917)) (node (lf 139104127590573) (lf 792711603769704462) (lf 139104127590573) (lf 139104127590573)) (lf 3449251))) (node (node (node (lf 1105927) (lf 107214061289518) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 6715371534432717832222) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 950349690724188172) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056315) (lf 1153012772662378534) (lf 2056315) (lf 2056315))) (node (node (lf 95668115988618) (lf 954849988058529808) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737416605737) (lf 6715389554328785485864) (lf 35737416605737) (lf 35737416605737)) (node (lf 1007709) (lf 9002650693891923230728) (lf 1007709) (lf 1007709)) (lf 3227907)) (node (node (lf 12550660251) (lf 1135009369000722448) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369543845) (lf 6494019602851450667020) (lf 15369543845) (lf 15369543845)) (lf 3408201)) (node (node (lf 1384489) (lf 774702706844860440) (lf 1384489) (lf 1384489)) (node (lf 69823350956063) (lf 9371900851529957670964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1958121) (lf 9002749779680795328532) (lf 1958121) (lf 1958121)) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 954870335869190202) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693907596) (lf 9371720695450234617886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339945998) (lf 1098959680724164628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926889492541) (lf 1062942977796046890) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013707411) (lf 783720896249823248) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544936) (lf 810740296735686696) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 8781397851398063046664) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 855771350710796430) (lf 138546787221520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105565331456152) (lf 954857687056285740) (lf 105565331456152) (lf 105565331456152)) (node (lf 66527500755017) (lf 855760899175579660) (lf 66527500755017) (lf 66527500755017)) (lf 3424597)) (node (node (lf 11342766217) (lf 810731500642664472) (lf 11342766217) (lf 11342766217)) (node (lf 106115691372719) (lf 1135007169977614390) (lf 106115691372719) (lf 106115691372719)) (node (lf 16846332147) (lf 9002866873271107174420) (lf 16846332147) (lf 16846332147)) (lf 13086818320)))) (node (node (node (node (lf 1597575) (lf 107212585238552) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 9371783742546483036184) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356260913) (lf 1144019866924679232) (lf 35738356260913) (lf 35738356260913)) (node (lf 139104664330421) (lf 9002803831672416895012) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11476770955) (lf 139651063988302) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 9297978755151535980574) (lf 105015240155307) (lf 105015240155307)) (node (lf 729171) (lf 116011630624828) (lf 729171) (lf 729171)) (node (lf 115457138711704186097745982) (lf 1062947375842558002) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087250813060) (lf 95665565057040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299813) (lf 954855485617012776) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876131) (lf 9445831918823750402056) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 88255274414894044227608610) (lf 711652309108768792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9224227823600260169882) (lf 864786791067549742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 9002677718788222386190) (lf 16846250155) (lf 16846250155)) (lf 3178861))) (node (node (node (lf 4630814725) (lf 1144001175226703902) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 954846689524039704) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 116553870311496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577880247) (lf 9003074047650059616292) (lf 16577880247) (lf 16577880247))) (node (node (lf 11543879812) (lf 1134990677302771728) (lf 11543879812) (lf 11543879812)) (node (lf 131403384938639) (lf 954849988058906654) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108004269683425430) (lf 6493884492663606050824) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249067261) (lf 1153052355081388092) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677893641) (lf 100060658843664) (lf 1677893641) (lf 1677893641)) (node (lf 11437260579116744491030) (lf 810742498980167724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 30239724216359) (lf 756688308335345688) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107765) (lf 9371783757939645825076) (lf 8389107765) (lf 8389107765)) (node (lf 69826438094895) (lf 801718803024461838) (lf 69826438094895) (lf 69826438094895)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 756691606870229022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532535098123534344) (lf 116007872462860) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 17114833147) (lf 9445831935316424818726) (lf 17114833147) (lf 17114833147))) (node (node (lf 1140973581) (lf 774711497837576208) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 774711502937882664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 614427) (lf 9445399573259522048008) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 172045) (lf 105558351282192) (lf 172045) (lf 172045)) (node (lf 12282405033) (lf 94563100852268) (lf 12282405033) (lf 12282405033)) (node (lf 7449927719) (lf 7231889365801174908940) (lf 7449927719) (lf 7449927719)) (lf 3391821)) (node (node (lf 26940786663433) (lf 6862972505321892069400) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 7084387493895012302902) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958065) (lf 792714902304587796) (lf 1958065) (lf 1958065)) (lf 83567380201488))) (node (node (node (lf 79791760605864921497911300) (lf 107215269199936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189349415) (lf 7084333437505344225310) (lf 26941189349415) (lf 26941189349415)) (node (lf 942163) (lf 950356289404665892) (lf 942163) (lf 942163)) (node (lf 114852675792889672121417788) (lf 8707718980185845383210) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704458261) (lf 864785690750451728) (lf 5704458261) (lf 5704458261)) (node (lf 102816619602099) (lf 9371756729744811786280) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369933) (lf 7010528434717234380808) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 2080579601) (lf 138546787237904) (lf 2080579601) (lf 2080579601)) (node (lf 34638710399019) (lf 1144008871808794668) (lf 34638710399019) (lf 34638710399019)) (node (lf 108807751456828358694338600) (lf 1071933684510588940) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 97318121808009) (lf 810731503863889944) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200686117039) (lf 864793387868880954) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224480056519836713138) (lf 9445831925420820168724) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087211536)))) (node (node (node (node (lf 1335443) (lf 810737553727979550) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 7822284261949826400280) (lf 129205167055019) (lf 129205167055019)) (node (lf 11806492703664705601584) (lf 1135012667535753280) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1135041812513849524) (lf 855774093315112996) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11476885643) (lf 756688302966505488) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 837756400163045406) (lf 97318524477583) (lf 97318524477583)) (node (lf 680007) (lf 134154579509308) (lf 680007) (lf 680007)) (node (lf 141304358985919) (lf 882809985133166652) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 3691241495) (lf 837768490630152208) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764785684) (lf 1134999473396580392) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1892515) (lf 7231763265011608305676) (lf 1892515) (lf 1892515)) (lf 3211569)) (node (node (lf 95119098552453) (lf 9297870665461944008728) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064504365) (lf 9298023799943902789678) (lf 33539064504365) (lf 33539064504365)) (node (lf 13429788191944845590572) (lf 7010501416418004992014) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 864783498371137576) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 954846691940007960) (lf 59927477723179) (lf 59927477723179)) (node (lf 116561454579844) (lf 1135023662652096588) (lf 116561454579844) (lf 116561454579844)) (node (lf 1144050111280365750) (lf 7010555472807673069606) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 43433863553039) (lf 783713199668314128) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1134993975838097438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973385241) (lf 8707493781512778776584) (lf 5973385241) (lf 5973385241)) (node (lf 17249067201) (lf 9445831951809099235396) (lf 17249067201) (lf 17249067201))) (node (node (lf 14563877001) (lf 1135007169977434128) (lf 14563877001) (lf 14563877001)) (node (lf 11437512784544503480342) (lf 9297978762848117375020) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443580645) (lf 7010501415318493364236) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 127005338443943) (lf 6641602569237720039448) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244527) (lf 7822284277342989189172) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114718439) (lf 1071934784022216718) (lf 17114718439) (lf 17114718439)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 107214598144054) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 6862963501421172195358) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 950352989393338382) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114816755) (lf 8707655929791062081578) (lf 17114816755) (lf 17114816755))) (node (node (lf 3288473615) (lf 837761893560287248) (lf 3288473615) (lf 3288473615)) (node (lf 106114751783085) (lf 6862972514117985091624) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056413) (lf 7010501413119470108680) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 10478164998019837231116) (lf 1144019866924613648) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12282306713) (lf 1135001672419442732) (lf 12282306713) (lf 12282306713)) (node (lf 15638257831) (lf 792710504258076684) (lf 15638257831) (lf 15638257831)) (lf 3539277)) (node (node (lf 57727649128485) (lf 783709903281045528) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672815) (lf 864791188845625398) (lf 69823216672815) (lf 69823216672815)) (node (lf 2105577) (lf 801722101559345172) (lf 2105577) (lf 2105577)) (lf 98966985670672))) (node (node (node (lf 83572078723204) (lf 954870336271843392) (lf 83572078723204) (lf 83572078723204)) (node (lf 34637904994343) (lf 9371729702649489375262) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 950357389318963242) (lf 1728659) (lf 1728659)) (node (lf 141304224719085) (lf 882802288551755824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840614172431630340) (lf 954857684640038928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061901273753084066) (lf 9371765736944066543656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2072797) (lf 9445525674049088651272) (lf 2072797) (lf 2072797)) (lf 3178789)) (node (node (lf 532497) (lf 1144030862041055248) (lf 532497) (lf 532497)) (node (lf 94905178124558541550600218) (lf 7822230230848925761582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449976939) (lf 9002866868873060663308) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 128104447385737) (lf 819738700165857304) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866551) (lf 864793391090106426) (lf 140200551866551) (lf 140200551866551)) (node (lf 64329148440629) (lf 8560036937906308562980) (lf 64329148440629) (lf 64329148440629)) (lf 774708756306296856))))))
set_option maxRecDepth 524288 in
private def p24998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db63d587bf0eda1ef456746f7908e142c27e8b4f169602cc47b8b490c0610cc0538d870dee364a39fc73f083d3dae0c48f6a9fa705f44e94fd1880e05b277bc4c10ae2192a3b0cef70ec13f3e32d86590a511d463d787509f8f16a47e34fc39f863f3c7b746f58e861bd27e7c4cb1f9b05fc0be88a09f9701cc47c4fc982fa273a7e3c5a30a513ea632b840d1f511f1e32587a90f9214143e386949e43195428283d50c621a52399cf210e653f1632a83d51ef53f0e7d789c5938a05ec47b4fc18d723ee27dfc62d0c953ef620585729f773ed43a6448788ea121a7dcc4ff1f6d1b8e7da86e28da700143c386d28ee71e243b94fb78996142a677c0630199338e6888ce303aa33ba7dac7c90ec13ece01d807c9f6301b403889c69e7b063479e4fa587be3e927d7c4ff09963db27d6c475097a03ec30384f509113eae2b884c100e2115e22384569f531adc7d3c5c30d4d38fe2028f1899f733ec71f81d31c1d3e960db833e892311e42484fa38c8e3e667cc87bc9f43131427d847501ee180c2448f9f9346191a7c5c47501ee3e2a7cec12f1f37053c0b74f1587ce1b0478a4f998f7e1eaa7cbc6f30f121f0a7cac6530c0a3e4e1d186749f231aec5664f8f89be13841c84f8d88ea3e2e30184889eef0ffc78a4ad389c23d024d1ced90f55235e4d188d71eee0d745694f898c563c927c3c33b1f0b0df4396c72d1f071efc3994f378ca23cda7c0c03901611cae3e4872a8b8b17147674f7f9e761ea27bcc4470eef1f243bb84a69d9f18d431c85288e831d0c3a04adb8f9e1d9e3d08766959b195c3524a4b8c2e140434348d7959a235c5254ad98c0a191a56bc62d1d9d2b561f6842691af05cc46b4acf89f611d4301867502b21222566cacd0996268e4d1817b11ad2b365678f79159a2b6c1fc86c10a16137c27086a515a312d40b44acd95ae18b42828f7d15b2194427d86af11ae05ec4d181251ece2b441ea83a90d2a1f1c3e587c90f7e1eec39986751ef617e43018ad515993df63638f709ef70bcc1c74f7995a63dde0bf88d69eeb10147694f738d723dc627f850a95ab2b5423c84fd092304242484f6f89fe3db6361850a9ed7150c0d64f69896a3d9e1f58ed29e0311e478046fd8e861bf27b2c4eb0d0d3d8e19d872f8f5e1cba7b0c4ff1ebf19743434f5d87f21a9427581689eb7198432f85289eb311f432f85f69d0b0a3c7424f578cc610143554f5588f21242246c47909193d4e07782fc9ea31034043c5c30d5102160428007010d3d3e27f86869e9b136c23687810f7e1d8a2e3c5c50b8e14a27a5c2f707193d26329839d0ce93d1e1798e949e8b16ec2df85289e870fc47a0c12f02d13cfe790876c9e7b163c1134f3b8f921f1a78ec3b31e393ce6282863107921a5279bc5050c620f8434a4f358c620f247924f338f7e1ef2798c7c11e5212223b7c76f0cea1ebc3e04f2f85e60c7a796c4591e571db43a7c7bf0e9d3ca63d7876e9e4f0ff40978ed29e4b141432886b11e3a1a54791c7bd1e431efc3e54f1f8eda1efc37545598ab21a8a37dc7890df51bbe3df86ee9e3b1ac478dc6510ce93c660928ed29e2f05340b44199806e0662384c0770ad31c243db86da8acf15a42b384b69e2b198c2b9c63b0d4914b629686410ae53c4e02080b49e230cbc30e4f0f842e14a2786c09701593c2e275816e84c3163c04b8261045102de04f84ec816702cc00480b69dd315942ca8ee903993c262a5861c9e0f161c147808f041d07b614f855f03da3bca782c17b11d13c0e0478289041d3c0627e84909dff026c14c82269dfb3bbc37f4efb8d2216e20cbc1810a720c5c0cb42d98e021ee438f82d88b4b169429447918f4e1e4277cc15302a2008a77bc7c90f51339638b86d119c91b2e36580048f4b0aa403082270a320732366c6cd00091bb620a836a85bb3bac16e46d98db21bb236ac6d50f491a1634284df0d193bd603184b6888b10ac222406780ce12da2d0c583030a022c23085a09de701840e44ef1838a071c008851904551e662a68189065a06b22d0c5a1041d1b5e36b87989ddf1edc384470d8312012c2a781b08da31b44386478f8a1a1b5c3c74563885a018c2b184489ddb0b64775c7090f6e1c7238ac7b90e2907960f28189052a3bb40d7850f0a223baa776c0070012072428c82268dcf10ac025854f0881110e215804b0a9e110a36ac6d50dcd1c4e3db87129dd70724774c011044d33de0c4804b0a9e06ba675c04301591c0e3d387028f2f166405082288b43168438987b70f2d33960c28055051206ea37bc54b0879034625386f70f5e1dea067c0cf00220342143c92b12f618244c0427f80a615540dd427984f23394679827f19ed09e61438ceb04f2339a143c28704ee33ea773c09b0b1e08aa39fc7ad0f5e1cfa772c4790922123c2fc84310c9a11643d8c7b10ea71e843a94ee388f2131c25b4ee183b207446704edf8b2e089a76ec6670cca14a276dc14d0045164e13a80bb1db516462c9859109d93b6e4c580bf13313b663df876c8de31dbc3d786f088cb116c2324ed78cc61a9a76ac59504550e3e0a383a106f90e361c784eb071916be15b81cc8b4f169c2d785289da7053c0b44ed1877a3b3e179833a9d9b0bcc1cc831e9d97131432344cd88ea126426684889d93025404c84ec9d8f03bc1804ec583020662761c041015d) (q (ReplayFast.packedGroup 6 0x411460550479f463e52822cf2107aa046c1798f638c623d8c3e65043947e1abc5215041823640fe17983d50c6240f67e2872d067540ee38a871ea07305ec49550378c2a1a12791c65107b61f247918694a06b16cc2f341178de61cda088c11700160442819c6030c8d4046004807e9fc712ec7f1478b81361e2a7fec53d0d093b963288ee49f273ff42384f6d8caa0f6434a4e8f812e089a6eec42f09d92d561f68b538b863b5a5a8c44b0c912d3e25a816e969b3d6c3514b4b808606ca5a4c6531f2527163318390843f087c1c9474b8e961c1a47bce8f09063772312c9c509961894356850b1ee213f45a98b4f169623dc5a48b4d014e12ec2199011205d2cc62a3844094c318b432447b18f621922312ca61138a132c31284fd1ed929864e2862514c22d2c27c81091662132c27e850b16a60edc35e85e516a22d245a68b5511ee02cc302845b088e194405386751abe1eec06f8fb508d929864e2862509fa132c2478f550a9611043d28141024a29840b988f68def112425b4625938a132c5a786251ee22d4c37b8b310c120edc818c61f1d713f8607d8dea8c4b2d3c3128b51138a132c7b98b550c5612f437b8b310c0e3e7c7d6462596a62d3c37b8b310c4a12f45a846259dca19443124469890a3f84234502f89e211947f08484a05b1214321c9a30c8540ae3be8754a053194c3be46f7938a0d9437b50278c3e4096304902381f640861db8de8a03f152c21e501d86fa1ce43e2501b814e364a80cc5a90881168e2d485a2a02f116c3be5015808a10fa3d6c4470f59404e06280c7004516be03085ae9f7f15c47df50118c062d42781c6311e053e2e35c8f8aa01f102c0b44f2d886613c47968486a01b3e7c244500b808a11027facff50f9d40262358adb0d2516062c0850ca00f166c2f350058c76102c3555003880a3ffa800c07f002604327ffc6630d493ff63b386f89ff712943234ff98f963ccc3e44ff7898a211a7fac76708dd3fce328862b0d253fc61c584ec9fdf00640864fed8a36186a22cc4591e573cac24245918b2211727f5c44708d93fa601f843e816b024c05a4fe78ca219ca7f2cadb08d53f8e219848708c63f863ad8770968713c42198b43090d3f7e3bf87d09f4b131c7b94f1d8c563c0e32886949df7059c0a7840e9de3152c22046258d7a2d5230fc6250a26187a774c45b08d93b862988ec48da715940e6450d8da614323dcc6b90f7115062a084408f9313ec32983a90ce91efe025854f03651ee631d8acc8f6f195c35147af9faa1a8a3d6c45b08d51e9e02484408f4b00ec01f848e8f47017425b47a18c623e923cfc5531df5168612085a08f3b1aec56a41998a7606623cac4fb1e391e360c68ef08f1706343d2478983063c0a3c3c18d1dd11d0e0eb8ee084ff076c13f45af831616ba0ddc183037506e60c181b8841f0614107420d830a0832108c185042110de2148436887310a421c443b885210ea245c475091511b6281846c891311d4244448588ea121234ac5050d29059628381648d2f141434b46938a0a1a4a34dc5050d3511ce281847288e3140c238446b8a0611aa237c50308dd066e0c0819a832b06040ca471b8e861c6a39cc7430e711ca63a187288eff1e243bf47798f121de2379c7890de500163d380048f031ee43c046cd8f721b323a3c7b90e8d1c063dc87008eb71e843ad44a78f5e129a3c2c7af0f591c963d787248ef71efc3bd47578f7e1d5a2f5c7c90bd51df63e4877c8e631f24398473d8e7a1e7a3c1c73d0f291d2e39e874a8dbf1e1c36f46e58f3a1b92365c7b70d9517ae3d185ea8a1b1e3428647818f16143226dc78309b51dfe3c284da8efb1dfc26d477b8f02136a253c77b094d1de63be84a68d9f1de425340058d9e00127eec01906053e7609281688d33141434c4ecb8c5a3b2a7a9c18f1ea53c1e0c28f069dff063477f4ef383163bca773c18d1dcd3b7e0c68ede9dab063476a41b3831206ca0d8c189036110f6215843c8bef11f42fb41ad831206b20d7c189035d06ae0c481aa8397062c0e541cd83160732111c18d044507260c581c8838f062c0e341c58316071224ac4790929123e23c848e892711e4249445d885e117221fc42b087d11062158440889310b4224422b831a08aa112c18d044908a60c68228844f06341134303831e0c0a182c18f06090c060c7830085fb063c17e42ff831e0bfa763c18f1d8d0ff61fe8f9c9eb318d47ac4261831a09820f6c18b03d91e5e0c6879683cb09640f24fdb824605027ecc14f080205aa7ebcf7f0c8d156631c85589fab184c3078f449f17195c7de45a38b463b3a346c5a90c2a1a32772c6091dc91d763e187890eb93b9623a84fb076e3b92798c7730f851d3e223846508aa1d3c3ab4ee58cea03ec7984b439e56114a37bc6f713892b3e4d186488e9b131427d8f8a8def132c37b8b511f862d4c27d88d70d7a142c27e8b4f169611d45678b43028e194c47b8b4d1692140c22d8fab09b61d343e4877e959f1bdc47b81731c7e29823b6c62d0c8d1bde4e28b5116aa18ac7e18b530d5e194446b86f7097213245a78b490c0615c43b686428def3f0c5a98b5116aa1bdc46b48478c561abc32884fb076e18147d186748def1abc37b87bd169e13f42ef88f7169602cc5a48071014e13042b88ee5027a32f23dec62b0d5e194425e86030c8e) (ReplayFast.packedGroup 6 0x260c31886ce82430d6c1b0836720ba03cc090808c81230d6c1b0836720ba03cc0468091024305ec4bd409186b60d841b3905d01e6023481c860906b60d84079836720ba0234048817b13010246048811d82f624f2048c5f9207213fc37d809102f6260a048c4ff1ebe02441ea811c8123046c048811d82f62532048c63105e640f2046ca3f13ee0234048811d0bf218247b08a44823b04747be84af1ece26740b988b4823b27dc51f80fb0c3e4084522409193ee28fc07d86c70c3e29143049020811b27dc07d8a031426023435686c10d8e41145238609209d023650982f30742051c07d84f508ea204c40a80910bf218242ff860b148a13fc7be84b914521bec52385050c623f1432a83d50e721cd439b877f0fa61dd439786f30d36121c19c833b02be155c2c28435023a0484046850c8123284c17983a101f613d418f87230e4e1cc43b98fc50912291c25c862f1efa0242235c6a30b961a220b1c173115103ce2ae835b06ce11ac0b180f301f613d425e86071f5a1dd437a87290eb6051c1d0815f063e0bcc4ff80a7114d1d6e5058a0d1152283c173c433014e40ba079ca011422051c07985f9175613fc36386fb0eb6290a079c14714020b9c52086c71efa12b43ce8a430cae3e4431786a307ee266c2d980f28f3b051c3adc5050caa3f1439a87370e5e412c5178a37094213e484042e78742051c32980fd13360b9c3e587531486410c79042e79f063ccc7e287c914861ab431740fd85e60f4c7c280fc82c711ac2ae836702c60b9c4cd8f67095e3df45208753148631bc42342e786b60d9c235855d0c0e13d407d875b097a058c82e82e709fe3df432e86891ebe12bc2cd85451ece26544cb843d14c10b9e07d860706ce41741b0861f1bd20edc1da899f13a20fac17384268eb712f435686c120c640320b1c14502c211ac2ae905d06ce0d841ad82ed0d922b5c6378acf0eb61e741f68ed70c3e16cc2e180cf01e603ec6cb81631bdd03ce5008a27146e278408f844707ba03ca637c4bd0982289a567c6c915ae211c5674ad78bf23d845d54acf8d921ecc27f865d0d12166c2d4843d159e05cc4594acf81f62b3c530817311592b3e0b988ae94c310cc234815b1bc91ece0b988b68eb7418c2838a07148628b408f8475097a3eb43b58777088e28f23a9c6c10c5d1bee32b86868c5f18bc28586e9895a12bc7ae462f89c2137c1fc8ad10eb511ae262855d20ba0d841ad82ed0d9203d437486071f5a1dac395846b0c5a046c0b8817b0ea63dc4285861f09be31cc317844d0df6259c25a884712d21d6e1fc86a48ea73eb40bd8171023618b43b587310c0e03d436484c5095a12bc3178f5d1ece1cb422689691f8a2512396c5050a0625e2317c4c5119218bc46646fb8d923d9c21383bb15ae37a41db8c0488d73eb43b8875b0ea61dac7da84c509ea1b240bd8935126e24e4219844708b6114c231846b0ada2b3a374c35b0dd205ec49d46e98aba1b24176905d06c20d6c797872d0c3e05ec4b1817b0dd2111c4b946e981ea31bc639811b0c5a13143bc87770f661ba453081390ada11446f886fb12fa211c4bf472d823615743648f7d095a12bc0bd8171119e3d747b3897f1296412c3968fc49e5f157407a86c920ba0d841ad85f91e5e13fc0bd8f5f12960bcc1d086871bbe196417f4f2f8aba18140bd897c959f166c81a462f8a0611322aec55d06c20d6c317817b124603dc27a84bd08ea2b3c492876b20d12b3e48e8923124e18b408d89f58a063de2317c55d06ce0d8431746fb887e1b9c21e8007007e081c2878547039a18ce2e185e68c5f27bc4f8843309ea12f445289f3014e111c232845b0e9e1d547da80db08d9160625e8acf091115761b0836713ea05ec49440fd823e4222079c0c11f260592048c4750aba20544098a13133a2914179814907a6141c27986090ca60e8c1be87350e6e1cc4392872f0df61dfc3dd8f2f063a0cdc19d81650cf203f4079862f0c66024402a85350b0111a6278843308d142261e98ad6a10f1dfc3e1508589124136826831ea107167433b508188b61dfa5fac62d0c562fd283fc4af0a15411e3029046a0fb16b41395077a0ee41fc83e8e59049e353a83fc22f048a090c6a9507d846e08e46af5077a0ee383469c823d1c0541de83b8d370492381a83dc22f048e090c7375079846e08ec7415077846608c469e50758a361882730ce871ace08f47304b51808e29d62a681b294e729cc1f183d9151d29ce53983db170d133622783d507c229d2227c3dd07a20f7c551444d88ea11343b587751db21ddc36c87ab0272113c324448b8c62280a226c475099a122c22681390dd21b643bb87b516a1113622684510eee1ea4324455d823e046c4ce455b8aba156c25b50738a9a18827fec53f1ff941c611b82431cc541be2d680b0a0db152413381b2a0d718ac3168940a0b327dc82c8a88a0b7416c54550698866121a833cf311e354196303892c9faf19447eb869497e318ac3168bf0a0c718ac3168a06a0c30e4476f838ca0bf0024113505d86ce0d84088505b82ee24b282cc1771255046608c8a94a0af10cc817505587d2414e1098392a08b2f448228a44a0a312f430184f32019413e7978f211e761c8a826c7730e4d412e1ea8ad69e5f0e8c7974bab8c0e18145204ba99752180c5d550499e763c82822cbf3188a))) (q (q (ReplayFast.packedGroup 6 0x375a88bcde31d3e120c7515079878241e288ac057222700e404051118cae170c35b86a28733441432a839905e63cae3e58f8306f9193623a84f10ef5114e79584528c8b191424d864ca21f18ac27b8605075a3c92814c699104b2b6c19d4149829240a2411c823104a008a886c4011da5442e0b5816d09c241fa85ac63b0c6a0c027cfc4f708663e7a7e8c12f1fa141a62789068a0f30ef41e18a989dd707647754acf8c562b3a07ec14901f93cb625d8f2c968712ec5a141c38316070a539c3c921691436202850c8bd708bc83c44cd94e61a3c266447788ee17aa882c6b32209438e32890e2856b019415a4ceb812e33aa81ec03d2079403e097900e833306040cc478785561e1a884c1251ecd439e26390e6a20f132c7be4b5186622d42882c6550786440a525c65d14953b8e2b18ee2a20718ac34a51018c7218d47ad8f450d4d3e7e3018f9f09091646276809d0b2143fe3158fa31e3543f60a78166a1f71b1c7e2476f8c121dbc24450f98f963ccc3394e018f963ccc78d4d11898e13f42464ce39a22338c0ed81e11c01395621585250a2a1324247848d02121872719c1730fed384e0fb81ae9bff13fc3638fb719d934466888e5503a638ca676c17102e61f623a1ccd91c261d0c6ff81dd19d933560c8908104a242421c2c38509d91bd637a815e810715f4041857100e6335287bc3ef084d43d66fc826aa1e7197434450eb88f610b431d90eaa1e3197427650ef9b0a19046c04e418b5a1a12709ccd919fa384c0e98e40a1db07e486b50eb825212da874c3e9084d439e27e848ea1cb084c0d38268a1c71ac479c50e1817e22f286fd0df164e02ec47e50df818202f447750a18136165485045c1802202b22dec5c10b7a14a286dcb0f161a180c5884abf8446089400490da8bef02fc55f427f8bee14a20c1c18304fd437628c82269a5f010c69750db8a2206ba86cc0970445435e2a190d5808606ba869c34721a3157c0e350cf8a8607fc862c03d035d07ce0f990c4a19b0cb434345658aca072a0e1c51d0386008a865c55f0395432646a83c112a1431e0b9895ea16342c45584bd787b62f5a2d0c5330b4143162af805b0395430e5cf8c350b6e309a860c565038d42fe1918390a17b01840e250bb973202f4486508780b6072233cc05b0389162e06a805100e916262c4858b210e19e285ccefd215542de1e783c907862a3a85ac3e107aa2a6a859c053215142c61e98c02a15f0ab406750ad8aa615d2855c055052242a22cfc57f0cde167a854c557037540ee047903aa14f05cc47450a5915605c446350a381363b52252c05701950ce62b28ef2866f0ce425283368e67154c2988733005e3b1281dc58704fa0b6c81d820e9dd7015477550a18562089a775c55505020b6c77581ba8d2f16dc34b42b5896a1a8c3528565056a0d3c0e64f7980723de278ec6af1e3911a625d8468a13f04bc1f8816ca13b18b42b88648a137357c70682531d0537e6112822b012e09ca675c25d19d529863158a6099cf151c2a5868499b3339c0ef81d903c63362673cdf903c207546734df99bf2336a84cce19049e35a284bce17049e359a84ac54d065a1882849c00b015d38166b58e231ae609147404d6b9ad6358c1218d429ad7093c1248e129a7734ec6b58e65049e35426b5c237047235aa69dce051c3608f469d5081a12642046a9823b1a7942061209080a12735d471282391cdd4246848823d049e3822848cd5b046e3512847c5490d093a2e0048019021d39a60038013021d35567348d551cee08f46be4d55847e09546aa4e699d4239a41208d6e9c1f383c7458e2f0496387a745c243048e3a82707ce0f1d16094473e508d807a34be2a481ae806700cc01b802f1a5d422e2a681aca11302ac05289468e53064c3038728a103094c703506d808606aa82ec08d06d9413e797836ca09b2cdc1798b44a09700340564f919f2212b47be47299f5a03ec3ba8729064141162ca82249bf3076c6fc503d83ee06aa379ca890de62a5281cc019022940d63038580a04315240d64fe589f202ac0af45af8aca16ba7e2c4fd098e142a245c68f20c6122a7c9c5010b52184c3414f7f9af219046b94f79812602ba7b4c097015d3d86023804b091d1ebe34487af0d0d3d760c7818d071a2152797c08d1d8f131c27e86c90a1537be26384fd01de17c47638dee9db70f7c5464df18a8a1872637c48d18de3d522f9c2ff0bea17cc3524def8c3a152c24740ef9eaa12340778c6f8092043256bc4df09c20e4a567c6af0ca229863238f7f0d25283e00380ae941b0f7c4ff4a0b8082011424749ff8b6e111c22d8fe50d351ebe32b85a30f5d2056095816d02d604b476d48139d9e1aa23cec04320d91e4e1ee8dc48eb7194c33a4739812603322e2c6a50b8a1a9a39bc51305fd1cce2ba87830e0d1c9e0a7816a8257052c09581688df71ab421346f385e62a7a367c1490746194c07e462f87d605aa305c12b1ecd17fe3038fad01f60e84179904c8b0b15d403b855d8dbe1e4a286c6631ed21a92237cfc50e663c8221ac039015d0cee22d846e863f16b4344412181f637a208ec2130719046632e839081e7046c08c408d8d920232048c5f5060102361ad836106ce4174079808d0122048408e831f02f625d218fc503097e03dc27a848902e23b6423a811b02f623444b28753088e) (ReplayFast.packedGroup 6 0x295e35891d08bd317a478289b68c1b0fe47c845e99f5e18342f490a714ad18363068b1e8dcb0d7457d460d89fa2c7458d84ef09c223a40bf80a702e62c3c52b91090ea63d0c7ce8b0122862bec1dd814707520d8c57980fb1ef6045e08b815e8bd32c7c306812502d23edc21185e9161d1b5602b87388c1b053c58083a902963edc474817f161e1d4c211836306ba2c845798afb05fa0f547a345e982fe23a207fc0ed090617a407f86d50c1910ee07f86e50875481e1a082fca097006c82552058026006406651ff801247fa901c6f50ee948063048120a3ff026c8ea51fd813608aa8fdc405029e3ffc76b84b5214205ba8a5d14b04de06aa8fccf2f107947de3e491f58f821e1481951f3807a47c62a181b0a16f026c11141078992041c85b515b8662456a21bc051004a035403b41838a5e060c21b87470e1547be02b807f23a70024066509ba136474a5a7c591169d12462648490a3db0f543e345978b2e08a26e6c6c11f8900ce19691388063015414081ba805b00cc0168d25006a3502016c02d0062373284dd1ed2136090c1228d74a13747b46b2824f213547b61288253048e357a8e9d1ed23a634e412a909aa3a7092c8e951ed9c2a35141248e24a3d7159c37b51e98cae13fc35c8686a3cf18c419f51e58b2e08928f1c2e10b7a179a77dc47908fa188a26ac1251df6477a269d04f06d5059626a816481a3136426980d102c9478634c8adb08e5477e092816ca3bb198c351420d8b0e0a3410642b3868e0aca8edc3831da90ace15981e70389476607d83b51a5942760bd88eea0f3126c79245998b32089a82ed05d06d50f061e09078a0d3130484e4fa787ee3e9a2c4c4bb20d11136261844c8b07160c2c44a0d8c62283222cc4bb08b12e8e05e80bb1745475e1e58908a3ab09bc8a58268a3a7093469e4b1791ce01bc58b51d18ca219da58cc8e900de2c628e7c47f08fa0c027d3c6bf1f4d377623d8ddca2c3176c8b047498a2a149431046e58dca1d22169c2d305aa235a8e6c3d707a624228e5c0c112ed472631d83f30d51471e34486870b521882321c643091147161da8fe49fab2ef41d08bfa9f27195c35b8f931faa3d647a251c38caa1f1a8e0c7650ea21152080c123020205028dfc0f1090d46f607b8488a377003400f810ca3731b9c24a5101a2021a92222c547088946de0238114a36b1cf438851b3891e3bc47aa47c78c561f1a8c1c04703550a96152918287830f3c1e051b18c2e3c028cfc2f7233d46be7b984ad159946b60eb90b2a357063c0c6838c88ab111c22a440388063b5a081c103004546a62a385450919469e302876ca34b18b408f8776a347047c0b24f3f9e3a3cfc7c6476f89e61dba7cfc4c11f3d3efe2608fbea30b30148c28c06a34325f44b3843312dd2e965d280bd12313d263018f48a06712f4819519f87f60472764cec908b91dc621987710f59467650580ae9f1b13cc7c64dc5818237128cdc4f31e913c262478f091ea93d3624e8f4c9ad3084c56b4bd787c22f5a3b8c7711ad136d62198d69897a13c42424cff9ad233fc06a8db4a333151c21e51978176465a30ac6150c2214a28cbc0bd13bd40b625e902ca32b1b0c7e251938c7610248c04ffb8b3211727a6c7851ff531962238c651e992d4e20186bd16a546462018b529e03131c780518f81960ae28c6c6c3063d2f3e3028bcea3171af47e25189898e282c8a951878d7a3dda2d3cfcf0b4d46162198c08a30718ec20486aa810f18ec2048086a3031af4043517f9e8a1af4351517d8c761a8a8bdc22f1c5145e632886531805193622d864ca10713dc84147098306014c38451778c0619d28bac6570d6e0c7a7efc6551fbe44122d3c6890d0e183c2d347718ece1dc28b9c5170a4e18728b8c04322712d2680e8b48a2df1454292861ca2db159c0e5516b8a3a149431f842c979f180c5e7516980e2459e2b88f2ca01b12f48065165800e02c28b1c9b500e222ca8b0c5cb0d45136e22d8447094e136a8afcce708794576195915b808e06c289dc0472275456604980c8a2af1b9c68851558bda1874287863e80cb07140e380650acd454e2638f011de2439a8a8c1771205453e2c78228a29b06240c682688d771aec34451298d820fb4894850a9f1b12f47c6514b8a9206c28a4c05700f943e632890f8a28f1b042b9c3f30ae5451628885210c35450e3298651160943562a6826321a9450631d86a8a1f343e478e513f8be2448a0a4c50702910cee2db80bf067544f62c78224a27715240d94b558d7e2d5210cc219072544e62a681b09cc7151430d4e0b9cea398c1218e0aa26f195c344513584d6196c6fc51338d7e109a898c2130575401e2b69006a25f0fb476b50838ca60e9c8414fe78c0616747f3512d85ca109a895c3ed1ffd02a62ce80a908cd44a62568ffea24f07ac892c05b0101447e7998ed909ee12f43018485223e1932891c54d0c3944861c683430575447e22f8672a16f1e940a04f999f3219121e0c3c707822f7283cd0b720f22a8a88ec3ad0c0a19d2566c6b915993f6e2bc857b1eb53a7670a85eb1cbd39de316862b17d5399e73386050c062efa733cbc30c0e30b21bbc3771cee3a741bc8ea086ef0ddc73783751ccd0dde1bd83771d2d10b6216847b096d040e26481031fb5359e6b384831a55446e28885190af9446673f8e870906)) (q (ReplayFast.packedGroup 6 0x256456386091581256630286071585252e06d80d7196d24ee3018a868f47049c3d149299d9213b2473c2411c050a1e14388e701a111267338c31185618245e0405d80ba112248accc701c2346a47fc6030c0a2a1a477c28b1b55239e301906485cf0b9c84e89bc85cf2cac26582e70a161b2447788cf82fe1892173c4cb1ede2cb427e8b290c0612f45928b23164e0b9c47748b39eee479482286a28bd722cc83d85eb1cb122ce7068e25046a381a3d8c6030f923cc47c6479380ca393a0fcc1f91ed508660118ef90431116621984588d9f16a481b468d83e2432a325c13d007608048a445f1824a43f2286c5b7017e3fd434942a58cae13fc8f486890d1a18442d1917e81a30344494897b054a25640b2849f12fe0fb47c8897d0c0a187c3258f771276198c7d38753122a25cc06788cf01821e4a24fc49f01a224a4325897b0be213fc28645f192fa187c30283b71d71143628686cf12f91436152895902ca14341f380d10c963edc459865d1ebe1a242a286210be20e440a78dc88d9f0344494897b0c963edc7fb88b28a1b03443258fb720b9127e068864b12f6059415289590d5e25f432e910709fe1a248c691c70b52146c04688ff12c60344494897b11ce021418d90210afa15c40c98ce081a325ec0b282a512b21b3c45984c5093e0eec1f483e707da0fac48a893b12fe2fc4467811b12c625ac0688972893f0a944ac808d0f620d5424f8dc5119d127e473893b122a06dc325897b02ca0a944ac814f02d21434257897f07be127c3578f7d12f91ec615289590c9605942138dc5119e053c0b58169053212bc56b850a8d9f0a941b189588c970a9436489588a0f0ee422bc59d1ae905964bd85070d5a335c52b897f054a25640b286af0c56252c4be91071efa390425c8963063625cc2fc87b108ad141e4bd894b0d9e1f343c28a5712fe18ac32582a512b2141c2628ca69297335c473857112c51b3e52b897f12960a944ac86cf0a0d335e152808d12b1295e15289590a0e1d4c66b88ce8dfb12b42854165854a2564283816512fa1bf4356894b12c6295c467860d06aa25fc49d865512e625ac506891518d30fd489646bb89fe1aea52bc2a512b20594634897c8d77195c8b086ba82cb0a944ac86fd12f61abc4bf8753119e05942658a5682cb0a944ac86fd12f61abc4bf8753119e1ab44a5896b0a16137c4b191471f4e25cc260893b122a111c22d83d30c5a047c060816508d91bf647f894b054a256437e897d0d8e25ac05983a51b951bf637e88cf0a0e3716152895919af05c4653c36311651bf647f894b0a0e0a944ac875312fe25ac84187bb1e761b3e79083551275141e283892912960a944ac897b0d9e233c37e86ad194e25f430f86050d5e25fc1f98087122a25cc06783d71b89329e4bd82a512b21b3c4678c69a20e295a37ec97b0d9e233c283894b12f624a437e8a5782e222ca37ec2a512b21bf44bf86c1228e1da626f8fb68dfb0a944ac910712fa18143158f228d9f141c4a582a512b21b3c3a9897f06ba24a41528959116604447fb80f512fa1b1c046831b010a335a367c6ad12520a944ac83a1028e0fc43a9910b12fe2b4c05c85050caa3edc459811112c603d44b5897309f2116c223846d0ec631a43bd45079252252c152895912761bf436788cf028e0e844bd91070ea625f44bf865307aa1abc28346cf9276252c37e8929054a256488386cf12f91bf64598dc9127622cc494894b054a2564820875312fd1b3e367897a8a0f0bcc7958f20893f329c0328e5288e73ef4275900e867f1dec3b3849f08e50a961528175119d03462838447018203444ff41658a0e1d943b484a70dfa0592152c2a512fa1b0c7dc8dde854b25ec152893b0d6a0ecc0be88b3024a25ac19f897f14ae0f24871894b221e1f4c88689290e82245420f82c906ca239a19fc17d116625ac09283b309f625ec35a82a5127618b435e8e3f1f6e252c2708963028e0ef4329816902ce25cc223840d0172140c22d891508da1d8c3b287691f061dec397874106fe128419f8277083d16462c886aa854b377c26582a51ede25f2152cddf1e4e252c1cd812f12f619a46f08915080e3f440b484eb06b224a430f86051d460f0c20c897f054a3a1a6f0c4fb12f6377c793894b073609d41df8cef12fe18ac792860506b224a2677c4cb025e18ec205900f23be3c5c2728cef096d295e49d897b077a0e74329897f1e061f2c3e687cf0fa63e0c79987850ece1d0420f814709f60dfc52b8235127625ac4b98963088e116c7df87ad207611b26efc17d11650826104826c9b9f194c80e86749693194c17983a31691372e0558d7a9b9305c44674d2789fa1e948a94ce587b2470a590c22707d208a23c4cce50f112c5e154855f1de50c6e18d8b1700e601b44b1431ba2c6289a08ec3e90239066e85c819a863302b404a8166862f00440048080862b0c5418d815702b235340e88d5e862b0c54692815b1b950c5618a815b1bae07446e843159a560744693431186320c5418883170612378218dc15702b234f218cc31b0632389c1898e1a86330c2c18c8e1c863737246e5830d1b9d0c4618a8ddf062237a218ac31b062a0c3c74d4b1f8022002403e4b1d87360ecc5a34b1ba102424412a823f1a6d2bee01a843a95e704fc04247198a62066a107c7110e32000e0dd8003041d) (ReplayFast.packedGroup 6 0x2742421c3710f7220043568fc502ee05e4357884316e61d4c53488fd82e60342421c60311ae210c20e48ef8a7e186c422c51b0af9107647988fb083a23e2421c17310861d4c5b083b116cd210e5328a63076301c41d8480182f2235c2b88b5f0d5e2d843a98a6302e623e2365c0fb0d951ee65ba84fb0d5a05e446b8b631f8a2dbc5ae84bb08661ee23ffc11b00e603dc1e384868f73240422c8b6886e31ab47e2817702f2235c3128fc306de3edc27783710ffe2dbc5ae8b63120212ec3dc47ff8d6a2d7c5b88b65120613043dcc43308b3029c038874e883b41a44d18db4876313c422c43a3a042422c342417787620d741aa8177074605e4356841c8d9713d481a441d8d963f143dc88d7083a05ec06888f922ce23ea3dcc0f5168d1b2e46b89bf1efa228404284c7139202cc7d88111139a029c07d8cb08be7176465e43cb82e622821d8cfc302ed0e8e0bb8fc306ba09e61a489ce82ef09e4312817705ce0fbc356912c82ef09e4312835d06aa09d40bb89cf137e274435789d31e2a0fcc3a989c313120e8c1eb80cf21be36e20bbc349076209e431283cb14ce05dc47e441d9f623f2a1e5c75316da1abc5b543c79e3e04e21d8c2790c4a0d241e383b1018243821e3c75302f60f1a1d8c27506ba0d540bc88d7019e0f2c1d883f31f26107452d88bd14be01b41d180851991107646b817711ea0f5c04288f900e6332a1e5c6ad1eee0ec61d88a6f0d5e29b21e3c9050d5e240a1d8c3b10d5e45421d8c17712090d260bd890084f30f1c31d86ad010e22cc20a817911ae0b9c1648279068e102c20e834905de033c86f8da511de36ca1a4c6ad078e3ddc13c840b083a05e446b808705ce0b2431d86a106e2030477c80cf163a36ba13cc17911ae1ab41e3808705ce0b2420a8279083a0f2c1a4437196d61ad45b44349819e0bbc86f8db084f318ec35284eb2282235c04382e7059222cc7bb8415025e05bc1778cef23de0ce41b8835304f20c8c7d88cfb077e23d20bcc6ad06920ec41ad835706be18940bc85f3083a0f1c0978fbd228218ec7bb808709d6197c0b78ee3240a187c088830306a6079c1888b370d6a2ce22f9c7b90d961acc0bf8904878f200435886b316e905e61a483b106b60d7c2f98625078e1ad40bc89d08be718942f987b902f2274a2f9c6250d663e421e3c171139d0ec635687ff06ce132c31283b10d621acc7b88b7487631ffc1b3862506ca0d241d88f190be6210c20e83c710032ddc35a8b78883b29ac35a8a6c878f1ab41a48f1923220d9c31283c70692033c86f841d1b7117ce79587fe87631ffc1b386250d5a132c1b2834910860ec45bb86b51ee220021d8c3490ffe0d941b386250d5a210c2f98fb910021ad41d88b45209a0ef474a48438d5a211459e884316821ad459f84ff0f5e2b3432b8635238d2d1e07b8b3490032de45a38b39163a17cc1de8f468fff20043ff86ad1b8a3e245bc86b31e993e2635686b51e9b3c8c3124dc59b8a37340464dc590021ffc31286b502fa2742400c9cf1b8a02347c447ff8d5a1ffc7e2905c8fff0d8431287ff10021acc7e9480186c23d323ffd1af06931ab479186ad0c4a0d241b28f4d0d6a1acc312817d13a2274c3ff880105493e4e0b88a6c9e9b3f2431243498c4a0d24365c17f12010d26356834906d6189435a86251f7205fc48143498c4a1b2c356835f06820d247a686b50d663e244df87ff100227444e987b7138e272c2d98f93139a181c3b889c89f1305f43124f4d8c4a2cdc4e78dc516de03e47a68b771f122d727a6c40b1e993e265b48b630b6e37223d7c5010cae1eba7c3c4df0a151b2e17386cb0d5a3c8c3128f8706ca3f2431286ad0d663f4c27f86fd22213e1e3568f230c4a13fc7c386b31f1229ac7db8f9182f2273a7c4c4071f720daa7c3c4151e560dac203840913a605e45374f2b89fe1ab47db46cb85ce1b2c1b386251e561ac435a8b77081a05d45354f2b96ea1acc5bc840d02ea29b2365cf2b0d960d8431286b10d6a273c5bb840d1e9b05e45354f2b93a22dd479586250d662de4206817914d93cae3568f228d971ab43658f239f8a0232365c62506d61ac435a840916ed14ce0c2808f00a21b2a21dc4830a6603b407f859d087504ee02c813b00f9384e01e8e129e0b029405588ae8bfb02942fe4ef98d46170c352842105dd17f6055896c88ef14842d842f58c5a17f417a84769d9305fc4b8474b8a7610e43a581989b9337242c4431f8d8a0c7a729d00f09d64012238c44708e102a622d80a89c3716dc223845b23c13786301862b1fad377e2008f18890f03dc2434dcb8d5e3e826e4c76b1f6a1eb26e2c6ad1f8916467ba84050cc612d42c8816a8ebb1d7433b4dab829e13b21c4c3891fe1346e27a91bc99c310047cd4cd7807201fc663c011015d1a6e2db869a994f13e4053846497e314042764b2d9f2e057a595c4c10c06415a594c65308ea180c3bf87c323352c9e22380b90ec611b2592c3d90b6e195434d4b238a9a456a4dec14f0cc610141c940038aae161c145800292ff1acc315869892fb13cc3018f8892f7181c80647978f2e163c05b822892b3185c36391b11a221a140858b30812b025405743b1873a0ec45a2493b92b224ea1cbc18f031a0e5a4b9c47d060525ae0ba88c286fb18b41be8f871e9a1cd24b1c959151124ee49d8a8a92b3)))) (q (q (ReplayFast.packedGroup 6 0x116c0a3850302fe0dcc52b87f90d6a2ca23d6cfc102fa1eb2448c88b02fe05f43ec84cb1ede1d24448489382fe1fc2448c7fb0ff203441e188ce911705fc3fb48818c0647da43bc8770fd921863f688770fda020c2658f6f110a0ea4430487d81ee1ec243dd0e716a2344243bc17b101121b68158ca690c321ec053800f003a02bc4428881002e21dc595887f0e92202403f806f1971216e2058fbd025e3c2a427c2b70199212666a8b1a905f05ec3f8480f89fa3eda0a4c4f708ea10cc25d814908c71d543b584630cd612123d6c17f0fb110b621984bf1b921eb409b91c08107020c43e842d02fa203a216c82f10922184449884f112210b444b808310fa3c9c43691050f963b647d6835910b5213e7e286c30e9121262658125085a0cd48b5442d8996020c43e882f024a3dd47b9842d10da225444987490c4e1ad444890330c061eac799919a905f020c43e8175105d1326264848e8107020c42488950cba213c40789dd1bba053c44549dd909213fc44a484f810621244ef8894909319a4041842b1092203c427916f02e234444178f2720b9213e424880f0106213c4308f27111705c4417484f88562104424880f0236224c31689dd0cd2003c29280210a2a224430d810f0c0631cc226888a90930d8c33487490a4a145430d88931122180c007802110b60454811474989fa3952041c083105e05c4407874906c6216a041c083112a224c42486af109d21263a4885b14c6020c44a889310922184316874910b610ac7d088911083439c1978d108107224c883880f0d8e0084007851d0a2a005c4ee8fc5021e222c04680831081298e1b1880e909f1d4c44b48498e920d5442d47498a4a145418387491122212487d861c909310ac688474980421494183830310da224c007851d0a2a005c24086070e92298c43082f3011a21040e581b11c8e38740db81d10326213c73d82df1091298e0108525060e0c0c2408749001e1454046835d0362044c18841ff83fe47ca4efd1091bfe20ba4eec42b01e203dc873889093b719747c7868893af14042464971815602944b845a58b561692489c29f1de524467548df302ba361a47cc1fb006519ce8fa867291eb140c22d877d11f1136e3648f2309b60fac1fa8adf11ea24444eb48f587d60fd426d890b0d922e340388fc517222e3c1f88b87023603dc1e3c4bb078e162226dc6c91e460fd448884211f8a0fac1f883f90776136c27084eb029a0db447a918d0d0e0b9c0598223065a41da26dc6c91e460fd44888fc507f20eec26d8167095e244a4d2ccf91347037c66448f38126283c39c44db8d923c8c1fa891107e20fe41dd80b91f8a23cc4d184b909b605ec4ed89dd13c211544ef49a39f8a244e7be88f591ea05ec48d80d112321ef448b48f391e60c6c45184bf09b524463648fc5024a3edc265836309c2059c90289010282243e08a800723a5240602b8317019911b604991650e711156223843308b611547dd846c89b7242448d88a301a2243c488872d1226046c32a8631028e11d427a84da91eb279c4f189e1119e2792479c8f3134a01bc57148f380da01c44ed48cf8d5e3c743018ff8917b0cb484781ae91431abc6f047798982211a39bc73703611aee83082270a420c022e4c5210b9111ae3e787670f5909e623586bb120609e47e1849f9efa12bc7b3444b880a46ba13cc7b91f861d4c36391071efa127c7e284b904f2112c0bd81771386274c1ea86550f8e15c445e444b82ee23d448288a101a20f5428286551e42046c23a84f50f8e1f2c3e887791db2112c243449f8c6218b45bb446b88d6127c312817f11e5127e2358903220e127a45ec08d11ad1aee48186bb220e18940bf89008d771aec4c4817b11791aee0b989a2893f23cc0bd89c088d7240c24f86bb09fe1ae432b863b08d51aee7e191070d75127e48188cf0692233c7d78a6714c618ac0bb8f7d06aa131c4788a65093d299e0bd88ce94cb03d427a897a919f3ebc45088cf1f5e05dc36383551f8a26fc4e789cd13a303ec4e84a639f9a18924e8c4f50c5625ea481ca6313a205ec4814a639206233c53183631671298e5ba8177060e240c3648b651f8a2dc430f80b30c0e406a1ccc3c9073123e63aa84668f731ee4312817f11f11ee65ae87b902ee441c5af86c916ae3edc27088f916b205cc22d8a630ea604940b48b6107ea18ac328850d05cd297e20591408eef1ddc3b58db49397029c59549c79ec229d24d1c17111410ad615a806780ce47aa229c4bb0866111c229490182ea22f23d1c7a3010123ee08d87a090871cac76848018076400222cc5c3081a3d4422c86a6851338f46d782891cb11bae219874e8d97012421f46bb93a605ec482445989d62b4220ecf85066d0dc639a872f066d05e617290e882ef05dc0bc88d70d5a3f141b886cb1ee2441c25c841d167a2dbc4e78b5d023603dc03981390dd63b642c48b62883b1ab43658371220e3f140bb817911ae11642b8864116b6271c0bd841c88b30dc436591070d5a3dc42568fc508b2273435d8b7302f6127a3ffc17b01a11166365837102f21ab47b884b9220e235c22c88fb02f6272222cc4590f7323e40bd89c688b313d421987b9114211644e547b980e603dc79646cb86e21ab47e2817702f2235c3dc880110862cfc5af8b7116ca18b4260843309ea1b2c59c83630ffe) (q (ReplayFast.packedGroup 6 0x77407388e28b9b31f40738c7d0b9a173c64545cd805207740ca87010e3e1bfc7778197045a167c63d81f10abe0b6c13a82851de6317a2cfc283235914d629a8c468a7311e42289199190914d601485e3190e07840ca87070dae17942ee8c890a6a065c1168c8f0bae322c2cf8c80832b065c1168ec5032a14e42988307191a0e1c64341978b9a17940cb486588f221922e6c4dd0952142a0c1c45103050e1e23e8479070d065e0cb8c7c8a57120c63344178c1218145b741f3966e180c59a4197832e321c0ef8c81048611e446b808d083618920cbcc81048605dc647847d08f207cc63d81d111ae081462380290b9a322c14191ad0e161c040ca8ec5032e0c1c295862119190c26334827883e7320412184e509c607c446b81dd188e07cc1a3834319060e4c63f841706120dd43128355165d21962289015190901de02880dd00ed218e25484ec90c308c46ba4247848e21846a7823f1abd218612a82411cb1091e6b28e5f047a3a0a117c22f048a09341198e08845f091c6a2822f1ab5091e11a82471a6d217e3738b23091921661d98f2490a305cc561484f9d923082420c1a704e120ee4c086b1130520d635a9050906730542198c2c90632f342198bc6870f14fc3104385870e0e12417cd671ac120b60a789c490572e9405d91ca9053180c6da443988a210e2413c09300c2213a0c1c02b03051fe604991fe8e971abc3fc458b804a162a054c4f70151114e278845282f31b140bc44bf806e1d2a243c4bf090d208e2638d26904318ec459481d88463c8a40dc4bf1a3520661028af2902f1abc7f9481183e2434a157c2af23b5203601e88f89017098c876426784ce34ba402c0a11ff5166605085988ffb0b3416386248c8712f432147f989ee3f9a3f8c3fb22411fbe35a8ad88fdb1abc87c47e78d6a44723f1c4ff23191f6e27e91888eef0f3c5eb47498d2618be56d84708a4b00e405a451581ee27ea209c047065606aa19cc40f09b6104a15bc2b70671129e0bd8a44891f23dc749442d831a002400e809b102910ae0d681ab02d714440048228810742dc111814d02d5008615890a2802f005c010817502e61fb2010c52500421454041861b0e9233b400b40838042005c21680830a0610ac68881730ff233b43f780d10fe20d7422384c108ea180c6da87e3234a1daa0b2c4bd08ea140c2238776829334b469582431a49008600b802102e637fc3f640d389fe19748c6402182ea005e0a48083091e005c06984a710ca003c0108891021e20140b2886a894f123c0a4801702fa2012069c017029210b4069848f094e21d4402800f0a4a008428a88730d5e1f6c437861b021e180c07b817d0c5e37da3edc149002e10b4069848f094e21d440284c50856131c68884fd0bf2142c28e862f8d922192253c8050ea605f4432401781a63c9c00b442f8c062b3a00bc0d3091e053c217801d002e21dc31786c902f20332217c42d091e034c253842e8f6b3b043da8ebc885f10ac20a836b1082053c21784150ffa1f6c0be87bd1031129e06984a7096a101435e8ffe894f034c7ba80d3029e10bc216916b0972131c2538f671da6221443f888907762282253c42d01a645ac26384b9029e10bc2478083221a3b4c1dd84a7077610543fe86b51bc21f6e0be8810894f140c40c889910c621445fa888d113611d408d85b7088e129c3e6897e891f034c092848f0fb6132c40547db81a638fc247c149085a132c0418f6f10e61d24435886f0fce21a43ed8b2a86631234198848e90173c9c8b546998b6e0f3434c47fd911622223dac4831be91dc63b88f568f2b400c3b8c4b51ee9034e06988350d86034c41a84ff0ee220a40be8fb70ff9034e3b888290cd2034c3a4817d0ff9147635a862b1f461e520e6c3cd12f9034e3b88829106210b435a8149104e05f43fe84cb0766180c25e86690a4a145430d800f0042007428e80170ff620ec87588230eda1ed43a086bd16a6034c40e81cd1b8e0f1472b8281083d1fee30186b50c5647d43ca47718ee220c43fd8835220e22423fdc771106210ac68890e70a4a14543348f108ee30524413842d010620b43fd882b0ee2372430180f7106a441c3fe47fb8b66202c41d87fb1055202e360912e8ff7111c2d9845b09ea16dc40e86c905ca1fec07b80fb0ffa0d8c41047fb9fc6401c5a1447b87663cd2217c42f08f613fc87847db814e21aa216c7f7085a05ec40b47ad829e18ba216c7f7085a05cc419442d829221c400e80170be2377c0664149829210b440b817b0fed10b63d686c902923edc26584e10fb638cc41943f987f23e720a4c7ad0d9210b42658fc51f6e13843fd814901a205cc41887db8ea63d0c43041498f5a3f1488384cb01060d740a487db0ea621820a4c08308b6149428a861b085605cc3f787f90866180c0a48ebe8fb71f6c41589cb10691fee3d68fc5111e0d7442f85ff06c62162216cced0f5a1b240418503085a1ff4406880b0fb2051c27c875308b6206c7e28655102211d4219886c885b003c67687ad0d920dcc04180211f8a043c41781658d923f14215817b0fb61fbc0b28753086610b407b87fb1be616dc34884db1bd927763648fb6912f07f48ae4895a3ea3d22449c17f01a12246215800f0042439c68886170219222e0be881a90c304948b547ad90c2020c44588910d7a224c3d68fc509f2) (ReplayFast.packedGroup 6 0x42ca26bc53103c23b12157c0250e1109fe0c682af04fd119e26b84d90eba119a30cc6191ea9198632f86610b8e204a376c085063634243358d0a8dd33424685866b1a0d1b5e2638c6e87e7062c0c682ba8683197c3308f45102503f61f9834120ba373407e42098146082220ec2f308390fce07e86bf2392175c07e83f322651a7e0b8853582e62292269c98d02f62302254c17b11a110761e881b708390d0626f861d01f90cde7cc87c885230d0467440fd852213ac19b80fd13da05c4542900f09a504867e2811081fb0cdc07e812107520a4432f865709be12a48c58110895314d4254864581f603d450f453980123fba20dd0a502f605cc4c94337a3160cda1b8d12322ad0cde19b865701fa04841488449075213ec27584df1f6e1ab434f875b1f3a1f0c3b9837107f32ab41c7c17312b50dc67d688fd15550cde14884eb09be3edc34f8f9d05ff2a140b1c17312410486331829102c62eb407e8bff0c0a0edc32b84df0d7a2eb47e28fb717fa187c088812082c7058c0b886630ea605ec46241638cc60eb40b1875313210a2e3c7820e81fb13ac07e864507f203f4322812509d60cdc1b882910cae198c60083a10c8a14e432f86610c9e297c17f8be905e63a6420d83bb081a0e3c1458b9e8837191420d80fc8c8b03f432b82910c8a0eb434ec17312b9191632b84df155e18763608fb681fb03f429c86c12392373482e40fd8c3a03f4148865702e22aba30ec75309d6403c1b540fd8a720dc41488657144603f43a9899e81fb195c3318a150742193c36091c9140a03f452245398a721a74148865709be18747db8a228c3b137c32b869d0a723edc3a9854b8f66267a29cc2910cae198c29c8c010ea605c455045398d3a3f14099811106e20e8407a869d0522195c26f850b09521ba4295c17b097f05c446944a98c3e11246f443718522195c5e183710ea62a2a1b8c65706e2195c1488bc3075b1b043b44387801602021b8c17113f10a4629586ed09d6403c148817502fe2302148c29109d6403c26f83870dd90a2e1458370852312a414883ad0c9e13ec0ba85cd0d6a18143f387c30f821f143b987850e823eb4322841f02fa12fc8c5899a897f0b0c32f865709be3edc265869f1d46187c30e91230a72152c8d48e1f1c1e04f474f81df097e114468145cd82ea05fc468434186823922254c1750cc613ac254900f0a5618ec0be83bb13220efc8c0898a8a73197c32b84df0a6b131c784452b89be0e72259c4fb028e2cb43e444a989be0e74376441b89d63e72148c29102ea195c26f817d133e0e7635e8fb68523198c32b84eb05220e740b4812502fa28521cec6570cc6137c34f817d1f6e2852148c6630cbe13ac80782ff0cae0eac26f829105e6106c34f8169024a0e7220dcfb7073b05f4502429189d6403c32b84df02fa0a445028387824a3edc19bc69f02d10a4633086570cc6193c26f83bd1ef63a5439a869f0d4210343978e99066e0a2c7db89e485170a441458db723fa39921a0c1e11bf50c7e23f8972861b04447f0416b887e05ac21e430b855a42da089c28302250c0e14282da832f065c64d415d82ba327a0dccc6d195a120c654419782ba31b20cad08d1895044e2ab81b8807700ec63a8113065614d2089c4e509c611f423f811307260e541a08300822711f423f830318fe320401d8c7508f20c3423e847f060631fc1858c510226311c01d8c750f3a010c640819518fa138c23c84dd063e321c0f18865175e12a40cb839d178e4254345431f83fa47c20cbcc47032a31f401d8c750f3a322412584e309ba321c4328bb916660c7c0d08efb178e19c46464113990200ec63a879d032e3224640803b18ea138c23c84dd03f62034089870d191a1a2c6338c850ce2120c5e64197807631d40fd81968617065401d8c7501460c2c623803d03f6452a185c0a3032a00ec63a838718f6079c185804723aa104a185c30b19010e1e640847d08fe0c0c63f803b18ea11e41c3830d861a42546464387832a31f40eb8c81007631d423c8387095202342218c87032a31f4642845108362ee2254cc87007631d43868c8508a22bba1c3c03b18ea11e42a184a903fa0e1c8ae8c8515e214ac64644a9807631d423c8442832b00ec63a81f5007631d427284e308fa11fc0ca832306060c04136c3410725065601d8c75032a32041318c5104da0cac185c15d18cd09b601d8c75032a320463f819709c613941ca82651912098c628870d190a11845d8839b06ea2eec2108c82832f00ec63a830b061a319c5918c8c832b00ec63a81950f3200ec0fa8c74832b00ec63a8c8d032a07d401d841318e9065601d8c7518ce07d40ca8c8721ae065a0cacc67007631d40fa8cf7190a120c0ca84b3095205040ca8c47190a114423c8137144d065601d8c75007a07dc27284e308f213740198c8d0226319c0ca8e13207a33dc2a48323190a32243458c81072a120c3388c09074a240a0cac03b18ea044c6338263032d044e01e847908fe0cac09e8112807709b4633803b032900c62aa80308a6b319c136c1591901065e0ab8c50807711e423f813d0076043a0cacc470052064429a8c7d03ba065438287070dbe1e0c2e68c870a6214e403b86d718be081c0cb8827215a322a0cbc197045a0644628826d0b961ccc6454539832e0644432853904d91b5e623853518fa))) (q (q (ReplayFast.packedGroup 6 0xebc1d9827885ab2a7416682d515c92a7648b82c911d12a4e4a683bf122d17560be817f11690ffe31d866307fe1752543c227001206ba53cc0f713ed0c6607d8318948736bc7428e589483101476b4a3fa006101425a8f9a908700e418b80ae882f09ac20b826e8def004c09186f68e4709ac8b8826e893713d445288a7115203ec24d45c7802e171a24dc2f31d9a4214391849d0936210a51bc4e102cd289e0bf8a00942305f40bf88b6941f0e6c1d9894e940305d444e49e1881a204a4e6c66901a609e24dac6bd0f2920962db882491fb1af422c4825904a205a3ffc8930ffd1bf626f86fc8fff02a43ff8a1e88e302fc2384851824a33821d6d0cd040d02a605491070d9221444da80a9075a442447e8ac315822b145438779156526d61d683ed225e175c213485186c602a23b2cf6904d50eb605483ad024a139c4ee84e102ce02341b1879d12021d72274cf790eb9139e13a875b09c227721d6c0a9220e0eb447e8a9c875b03444288b1d09d20eb447e8ac50d5e2b021d6c0a901a21d241d680cf10a213e41d4865309ce05cc5598abb0a06116c05f8feb0ec631843bd44e9815213a4068835d02e602a4549846f06c62a1a274cb1d01521d2406884cb0d92142c26f84e91f4e2bba274c0d1019e214427c865309ce05cc5598abb0a06116c05f8c6489cf05cc53c43ad875a3e9a18dc4e709d24152054c74906361b243ff8af10ea6053c1f5849f0f5a3c9c5218169148202e45008651095e289c28584df01a228dc22d8feb141a1d8c4f0875720aa02a44e647518b963302376c093141e032a286c007198d0fd63608ad48637034450887490dda2bc406880a70ea614343ff8a27148628fc51b86550c560c6c59189e08637034436383f505ca2b640468177016626d418d808505a232da286c6ed15e21d4428687ff146d143606887530d8e1d2422d87ff148628fc32a862b0a1a136c89689e08ddb1d9457886ed0ea61ffc8214a1182f62842376c6ed0ecb1ffc52046ed95e22c9437687518ffe2842376c0d10ca21b243a484f907521ffc51f875114023c843e58f330f9219dc04685f90dd91d4651386c907e2442c05c8a3708b63fac3b28751011a3eac4da433f8a0a116c2db86970f960cfc3e74b2595e21d4c3ff8a4296470f644ff4b1d828a051c54e4b1b877235d22b9c35501fa15ca317cb250b6e02fc317434186824402578c0d102e605ec4cd4aef82e62b12416c355105908262cd820895cf04ac809816c95c70fd42134add88160d047de4ad985d6109a55bc5b7102d28be85f82068e931d2444986c918351cd633187348e931d2447e8ab715ba30fc5178c1b0ea631043578c3c945f1d2456e8c3f0d6a30f23a4c0d1145e2b7461f88fd156e05fc60d87531882194461b8ad910262fb426d8631187616dc05f874895bf170c20686a695bb3ebc0688a2f82f628ba39ac14f080a400c39a8ed695b30d744498c1a95a316dc3a44acf869a2b3a1a8c35115a2388c12a8d4295a309441298d7286a33624718824f1d550d3e402838480cf0d3c1a88066869b1b9c198434b869a0d2c0334acf9ec2217c89c91b8959b145c8b987328ebb132c3ae4ab5831a063c1f4838c94cf29b453345f586020bf48e785f51b55105e02191f083e7105c0f94a75831e06241884a6d87660e6c5da4a67975a0ea45e14a639af63ad41208e7494c319747af8a5789c20e52422c84514ae090c1228d7894af425c74348459c4e385c1248d488503144c422403183b20a0416e80308b0b014c2aa858494ab39c41428dac949b39746b1823d1d01277e73f8d61047a396a4e5c233049239b215dc5bd0575271670589c522f63a224e2d071046238622f5c5eb138a272c118824b1c11272e70a823f1c0527162f5907b04a23a72130c09704c2165c3444179844e05e4114497f812e3e024b9c0970451243e2bc852891f344f48f286888c1f140432c860f0d0d23de47b9099048609246a548f79af638a41228e8890c314e40048b31091916f600b85bc8c9b140c32642479cc2091c6bc82331ce5091e12482311ab908d6123823511ee08cc43048f7846a39bc1248d5a846b092c12682351aa5239e1408e3a91b711e45f848d7801a007c08a48b381f63eb437891c4913703ec27a92031f5920568098814913305ec497431996fe03dc4ea42398072149418c422f845e08e2448c223216e027c0b3488f87aa0f84541448d8a02125211dc9c7091908e611c823b04a6239a11dcd390476353a446c6591fba165a445c55b0af902b600c800b015921fe004903890ef15345a54875807a06aa439c3d5119d21c62878fec8d5701bc52a42b79ca60adc0b645ed8cbe17b435545678ace421a437c019212521b67e2811487271944700910281230e34048839290d7144c0d8486991b605cc5264865828e373a416c0fd228d0f461e88add15be0f5457343d1905a0f641e88afe905b2be41ef8b04904f05ec47648139f3a13847db47e790261f9c4c3481382e6227c3f3c17102f622ea3e2c50f0a32204a3d9c3631e5e02123ced205121d133e2678a608ed31794139475d824a05023adc4db1f3908e61178e151cbe08e46b24153844e1664112815309d91cd62588b4e8e6734443d38f008e1b101441647098562015c382c09b0199175635585d50d4902f64b48c39017a2ad22b4c0750ad2) (ReplayFast.packedGroup 6 0x126c28e83ab060e187c3a085d501f637a43e3830701fa049435e8adf0f3a1f5651b8fb68f8f0b547d68f290f8213d44c289510d6a3e523a0c2d5041e05fc3a080d1097a3eb476c87ab0f8e234c35a91a7230e230a3e3c17f11a91d0616a817f093638fc79385d501f6261483588348bab05fc10780d08a3b0c1c143449b82fe175428e817d083e0b5410787ff0c0e0eac18388b91f16126a28ec20f060e147482e45d585aa083c3ff80fb0c0e0eac18381110c3e37a228ec17d1e4e461c4d0410389ea03ec4bd405d88f2146429185210c7e12dc031805d0205083e8ca820e89232004411422f898e13f450580af0a721f6a107c49109fa083c094810706b208bc7e284c70bb617948d985d516720d7c42f4491942208be11784910e8108be107874106b214740bf82d502de28bc3e3822f0982248c4b089690786443a117c74109fa083c0948107098e46cc1ac8a2f1f8a17942ed816f0a3a05fc16a835f098e13f442f8b39112202cc11788f1108e24123e3c91f12a2242c4a383cd221d1d0620f8fc50d5a083c28e817f05aa05bc57786530e8205f445c88ad078613043e3857106ae227a3c7c8bd03551d8602280ae879313cc1e4472d9276258a07fc03501fd180628790748bf70eac536438b8716223221cc52f087116d63fd82d4877b13cc1de456f897a228226bc02909ad0ca6194913e890f13d424342b380c20aca2a0c0450a8112862df85bb08f7005c29443c98d6a2252152c6b7054903fe29b80fe877b1ad47a4439981f225ea107c20f02fe05d4469817d10b228021bfc3651175083e28e817f141e13f42508125020e3f1435684c705aa1af48d980f10212083c49f894f130a24b40a38398841f0b54107893512821de448e420f85aa083c4b4892307922582107c4fb05aa41ac39684c10ec21f540a38653077a411c3ee87e1124e24bc58e844708b611ec4ff87c70f961f3480485fb0c0215c42b786ef1f061dec39785b50f1e3f94107837e8fab254448f83c98792443a3b0c947208e2492250c17f15b213ec28e817f141e3f1435682d50d7a1cb4577906b028e194c0be88a70fae1f5445788ad116222e41de8f3908b62834260844708f61f1c3e587cd201217ec30085710ade3e0c799877b0e5e16d43c7837f2106083e250820f23cd1d060be87408a3b1d84793817f15ca1d843f78f27092305fc7e284fd05aa05d424882d50d7a232428e88d48fdf1d84793841e8ec31d843f7817f15c91fbe0bf8fc50d5a0b545088e3f1e32377c2f88bf5077602e44b789851232259c70d89768ec31d843f7885985aa05d40bf8fc509fa1af446a896b08f612462fc8605092223023f7c41f0ec305fc7e286ad09fa131c16a890f1c7e049478c8ddf0be2041c1dd80b9236641ac0848761125e248c492892710ca241a3b0c4fb05aa181442c8ec912d225e426086770ec21fba487c17f09fa11e42c8817d117222b445888a7115e19448718a0d0f9e228c3b3890f1fb12ce627e84c704e609ac596c0972339175605985d4859b25441668b928a3b130428e4ac18ece19da55ec0d919a12aee55d8175078a22fa55dd1d711852a76195832d1e011d0616a88a511721de445645d584f2426c2e6c7bf10f50b562e682d5112517362e684c709fa05fc7e287411ede1af42ea893d12da26044c1849109f20ecc55d47419f8a1ab40ba817f098e17347b786bd0baa24f4468892b12da26044ba898312ca11bc1e48651129a11ac3a04a93942627dc2378a468fef10342e247f3974629ec05f8abc8e83377c48b4591829e16422e6c2d5112613f43a085cd025e101c0bf85d51fa204ac08387f30fee404a517c407002e04bc27e84c723be04ac1ac81071ede2b348094a27820e2b9a487c0b90ced1d0616a889302fe245c27e84c70a161ab40ba817f11a23c9c0b7896d129a2a4c4c189650e8225d20b7c12f0c76102c35e8fbd14be13ac771816e90cb194423547af8252101c57344718b6e11c233bc45b1fd50e5e1cb8a2f0af6243a330c6b70f5d08261bf82090ced171633085c48fa73f1406847418caa11aa358cfcf0fc51a5e27d886488f713ec23d446b8b6e11ac34b4481974e2dec0db8aea85ab0b543568a9d02fe260c35885d51f72260220fc17d144d0b562ea84cb083e0b540bf8b391ede2604240894c883f0b540bf8b390baa132c59f8b2d15823dbc4c042d582fe24ac16a841f1f5e175222ac4bb08a9107e2ea817f167226044a6896d06b219440a3893d21c61f2c326897485ab05fc0be82d51f5e22d216ac17f0baa260459f817502fe234459c83b3165a05fc793893d21c61f4c3a0836505aa107a596c3bb1e322cb259fc17502fe05f445a8ddf11a12cf62d687e305d244d253cc0fb14f12ce654e817f13052cd63dd8b338a06405a596c3cd079e29ea594c17f11a52c9e5938bdd077e2e22593c3c5077a2e4a592c3cd0792242234cc919127e25dc3188698964712ec772448187862b0218cc48106312c7648e8f21125d2bc60ba88c495df05f44544ae582ea234a56cc17d116d2b560bf817d11712b160a7840120a5145607d85149587101c7a04ac18d620ecc27a860920f23b92244d06709112aee2fc8f34953b17540bf81751f822a744684ab3888e3ed47744a9d9c7e04944a68981028e194c35e8fb712ea25b4270896508b619345938166875f)) (q (ReplayFast.packedGroup 6 0xe4c78e85f908921f2c78086ef01e2057c053892080c70d740ba8063153629dc5578ab107b20f34556406382ea0cfc0318c01173e307c32a83d9182a11ac6134063867e018c3288175173a2ffc60e83d9182611ac61240638252132c1e683bb23be3e745698f1709ca3edc2f285db019a001c0318057012a12dc3ae82730c6e0dc43ce433f82ea2e846018c33059305d461a817d0f7630847da8c1712be30a40b6c0bf0ced052e16a817502da27b44c689d513d627ec4fc8f4307b213840a589f70792128c1c9416d85aa10ec1648f43025e0fc40a1816d09360cfc50a89e5148a19541ec91030f963b64227433f817213ec32884891426278c1ec833e894717e436b80a8867f28c419f8a38891313ec30284891e35126e5248a17148e123e0be84898f861dcc227cfad08973b1c054443b82ea282451189d9144a0f641e68a2085ab05d416a8f2708760d74542443b86ba3c9c0ba8a7715622ab40ba8f27155e13ec3028f1b0f763cec55b8aa885ab0b54793898c85ab3c9c164c99f1342262c4ce84fb0c0a3c6c3dd8f3b156e266202ec05d05aa10ec164844b089e2a54164844b089e2a242378a9e889f13342448a97089e2a2a244c393075623fa227c46f079a2a82225cacb153229fc5468aa309f6113c0a38b490c0a2b22164c12509961b2417589dd1f8a204c26e84e101520e6c30f84db02ce0b243ce87b5091e0a0c1b387928877017482782d4883f263c4d0898d08de264220aca931405103e1ec83cd8c0a0e4a1e4c9eb119e27e216ac175059a0b541d9ca9115362ac42378a8485ab103c8ef8f9d099613847db814d09ca04942f285df019a0184031805706d212dc3ae820722aa455c3ce42cd82ea28244f689fd08de289202ec05d059a442416a8ac9158e2a5453d84fb0ca218c41ef86950f963ccc78d872d075713f44ee42d58d923f1449d9030859b017416682d513390c3618680a8859b0fac0a787ad1ece182c048812d0e0901760ba805d07662ab202ec3ab07923c641dd81250be2053c0ba805d18662f9c61881cd08920b321e4c3ab02ea28821d5c14f07563c642f88125077601741e2c1751cee399c1df8393185a040c5e1439389f60e4a1dfc1751cee2f140818c2e80bb11e47e2805d0bca176c332837116710b564cf898f1342263416a898a876705d45488a77155e2ac416a8a84813b05d44ae892112be13ec30282cc80bb132c8b584fd020e13b404e805d08b90ebe0538b08875705d451189ed13b227f451282d589f618141ef82cd9c023c0a12bccf901aa36ba0ddc1bb236a16e2107c035087505f627d8f9482eb05d40be41cd89ea13e43a4417d84ae07347d7817c82ff02e48f0417d841e1ffc27a847505aa1acc282817f02fa22bc45882cd08b622a40a38fde859b073433480d304f20ebc78282cc87373fa4365875c84af07341d583b31f8205fc12b817d039a3ea444e4257877e0e6c0bf820f0ffe13d416a84bd039a05f432b86b909fe19a445188ad116245d4457827908663c14162820b08ca40bc3af85f90e361a0c2cd8256877f05fc57743b3839a3ebc56a43ab839a3ebc0be817f039a107c22588b8859b1b0c15bc0b31af507360ba82cd165205fc16a820f056e0b340e683ab1bbe224c4a7896f028e195488287cb0c9a25da15dc1bf05750eae50882cd856e083c1664397897a180c24442cd8b6a224a0e6c1cd072e0b340e683b3075605fc1ac892c87670b340e68b2905aa0adc31586b30d1e0eac20a84d5017205fc496896f127e0f344bb86990b6e116c3e691e10e5e128c1b287a111d50e5e0bf8918859b073450842c98ac612dc2b085c90c7d073615b83b3041e0b540e6817f01a225f41e683c31215073616483b3041e0b54793817f01a2073445f42c98766083c16a817f01a22c944be42b782ea0b2415b817f0baa13d416a84bd041e261446986bd024a25dc7db896f09c2116c4b391a102ce02e47f584550ec601a476c91bf0eb90b2650882b782ea17540bf82b705920b348c982d506fe230c31683c916a623121bfc6bd13c10b3616482b70baa05f416a817f23262d4c1bf42c9856e0b542ea817f07562b5439f88d520d6377c1e48950856f17540bf82cd05920e5c15b8cef07560d6446042b78baa05fc16682c9072e0eac15b43bd8d7a11ca15bc63b076605f416a86b50c06229444e88a3115204bc20583bf0d2e0bc41a98357056d0e5e1cb82d5077a2bc428e88c2877b049427a847505aa1af47db84e102ce02e41e28931127224dc0a38653166a0ef21e2c6b50c0612f4316876d07921ea44a38949156625121cbc17d05aa0dfe453851d11510b2616685d502fe461c16a83ab02fa0ecc1cb8e3f0d6a180c25e88bf11862aec46085af05920dfa1cbc6b50c0612f43ec88a5113a229c45183c50b5e0b0c164889f0d7a0e5a166c17f0baa0eac24d82cd15aa1cfe1ac892e859b0ecc16a86b50c0612f459389410c5a16bc1e482cc893717540bf849b05aa12f430186b512821db43d58ed91d9220a44b4449b8756126c79383591519126e793849a8b5f1cfc3b643978cc6400c5208a3f1eee10140a789bd0c6a16ec2d78709072d147631683c8893705f44d043ab82ea0eac0bf82d5041e1acc315810301a10eae1d58faf09350eae0bf820f05aa1d041d580d11f5a3ca43e088c5077a234a1d5c20f02fe) (ReplayFast.packedGroup 6 0x1ee03d82cd013a058a083c59d08d1027618d83ab02e60b9a03dc05d00f627ec5468175178a44245db822d220e2f540928bd3125e029404e80a90c3e2f3c3d88d7901e208e43ae409d82ea0eac5e2407b80ba041c03d809d01520834883861f220e06440be420d948e285c0a388b31469041e03d820d020e027405480fb0592442456484bd0ede13644598ab8859326845238f2720c6040a106d107093e2682083cacb2212292204ecec700f705d451281751562132c7b781751866027460181471112221c1648c21174222cc16a807b185d02762f88f27024a08b40ba8c331f5e0efc61a84fd1f8a041c61080b5015616742ed8d7480bb01740b8809c837b3f140ba86c30419027602e809d01de1b1c88390fb061a14d2077cfaf02ea05cc455409d80ba02740de80ef00ba0eac0b982fb8c3e1b241438eb881df1a7c04e83cb02e603bc054861f022203ec9008a45175637a2077c4fd098e22d445b83cd07760f6c1f183e11152228c45382df04260e3417d80ef065237c413541bd80ba06f418dc173125d06f602e809d02c606f41d582e786ba02a44c1906b020506f60b9805c82c705cc45c409d813a05d40b1409d82ea0274166869d037a05d40b9895b12860f6c1e641bd82ea18940b9817512b618ac1e6860507760f8c18d890d0f761f041708f3b0f0a205c2d99131037a238477b8952813b0b340ba817312660f8404e42cd82ea431a02ec05d05ce0b3436390fb063b04cc19042cd80ba0a2c173805d232a0b3217ac2f511c201cc4a942f580de01b458342cd82661ffc0ba8063063a0b32173c05d05ea0b9a190c0a9022203dc6f542f585ea0c840bd892c86430bd444c84fb02f63b1c05480f7072e24aa17ac2f502f6261476380a913020c763158a64863324fc237894e85eb04cc76380a90222187c90042e780ba0b9c145c17505150b9e173817505990b9e0318ff702ea0832166c17b12b50a2e0bd8920813b05d404e895a841b05ec4ae406382ea05ec4af405d80c601720a1c5b7017e40a2031c66904f23ebc03181430d8e0b7c571820d21ee107a106c6c705be43a20a1c175144227b4512862b232a04a60818a1e80c705d40318993131626744d0898d0c56034c4c88f6d0f963b647d690fb0151018e03186c71efa127c25c84c7015204440468deb0632145407d8a7913d627bc4d3857119c9018e0ba89d9144227b4512862b00c628247b687cb1db23eb48ca8a1e80c73c9c1b5405d80ba018c48181750c4a050c3dc820d075604a2106c1750c4a377c1ae828a8287273c4e989bf0ef21ee2031c05d00c60b9a094ca5b14de2c8c53440639206018c09481750c4a240c0a1861f03e605f63648eb8828705d41d586248253273c4e189d3081e26fa031c1750c4a018c88487b914d6296c53784c11dca112a031c9cf13a626244df83cd1e4e0f7c4e0405d80c6017203dc407024a2b4c08387ae80c7018c03d812902860d744c8899f131a123c4ce414385be0d74561814302fa3b1c05481110c3e083427a89f9148a22dc07d8bab1f5a376c3ba80e50de9083623a84fb0ca208344fb89f322ee1eec59989f0841b182477280fb1bb612f450988b501ca12ca0bec35d093627ea094c1750252264c54d8a85155e2ab4265817d0f861dcc7d682e1155613f428585db16720d7c567412982ea04bc2038129110a220c61a8c311786288c3158ad30f5e040c0838c2c8253101c0ba84fb22f204a42658f9d15a6142c0a185db145e0e6c224861f1d4e19d464e8ca11d661eec3be845f183a2eec42789d10e9104a6203812f02ea282440489ed100e28840be87c30ee63eb450f84fd098e2b9c7e28a0b1ec2176c3b4407b80c601ec16f8f2706ba267c4d0899d131a18ac32883fb04260e3417d8373066a09d40ba83cd0c0a0f9418d873b0f761c5479d86930b6608348988e73037a37c4391407b87f605d47938a85155e2ac455686510c56181418d87bb0f823cec3c286930b660b8489881bd14a63bdc552406380c601ec094828b8516139c17a8a8115062a24545888f119e0b3217ac2f5152e2a54547817d0f861dcc7d682cc85eb18c42378a9f02060b361d580a8851709d42738aa315962a6441b8839151a2b240a3865305e605f427d862d0c0a1eec3e09047066e1cac39882f50e4a126424e849707020c7419e85830a6207542aa828a832318243038c4482531054094819109f6194476380a9097a45dc77287bb13d241244f54191942a281423789f8825327ec52390630206112a03dc063059a04a409284cb02ea45ac16a8191089240c403d83bb078a2f045ff846f17cd01ee170812523be177c2ed85d307e62b9c1b4807b033e081c154826a83230b54265812522d605d427e8fc5020e17942ed8b3922a62b340c88acf034203c45738733077617e41908bc307262f02190c17506421c943e0831b180211bc5f4431b89f63c6a16ac4cb024a45ac0ba8bc5186a221c5f58c03186645e40a382f3077e18141be84fd0776289a094c1750765018e031812905be0fa40a5c6c9084d04a66ef8175150a05d46ef8aaf15622ab442384c11549018e109806306360fa456b838d0252263c4d08631131a26746f78103015104a630585f480c705d45118a2513da288442384c11431017602e82d50296018c1ae8175175a2f0c5e28b7d028e0f6427d8bc11776))))) (q (q (q (ReplayFast.packedGroup 6 0x98447b474b87423002302c60507251a6e31883df0d351d064f583a913f11cfe52483b713f51aee35d80908e7705d45ff83a90d311ce60ba8bf707523052398c4e11ec916be20285ae8e5705d41dc83a518011bde2d590f48ba7430486885e68293052412184831a810efe3c683be8b5f1dc42e989bc88bf47ec22f42c9859216ba1e2c1d7078912c635b84b0875707bc1d5431381a62cf2107c313041d107e27e841e85a708b416944098556102203bc1e300ed03fe18980fe8d1b02a4346406185520182244c29f0911161623f86f689a3076c2c2446789a2119a333c0bf10490abe0ed82ae843f199c10f4727a0ee453c84d472582ea30d225acdd91d1a120c748445fa08a224425a845e820718b4081471b925a253c2ff893e8e2b05ec4f6471382e6254a2dac4330976029c2da8ca701b61bd655987548de31d4465f46ef82ea05cc54246eb8cea1b5e0bd8a18883705d420d46cb897616d2359c4bb00e216d2355cabd1989041e05581068d4b2ccc3aa84648d433edc4554487886603dc24386f11fc91a7e59989568a6b1abc29a469d96661d54653469982ea30c21edc175184d0f061e083da87271abc1c9462f9f8a02a22d1c62b0c5d133e27985a2898b131431583990c0e133a34bc56312b91a560b988e08d2705d443c468d82ea2aaa341c175128519d60ba89528a9714ac2a5466582e22b2a32fc4a7130119360b989a08c6f05c446845f582e62b1a2efc5df129624522efc0e701be039465743c780e60f1a1edc3db21622faa2eac95f0b5f16bc46343db8eee0f6a1e7c3cf1339174e85087268b9305ec50445c186b224ca2dbc12b10290f6e5398a90879f291c1ed8a1285930f3c16445b589e21baa2d7c3db1285168e27b87488b0715844ae456b82e62ab22b1c173155d15860bd8a228abb13cc8bb455582f62882036c55500da01c4514455592ca01cc45a4547963226da29ac4f30c0612f487f451d86ba01f212fc58f04be1524543451599ba334c1878d00887300ac21c419183222efa273c17511c1128e23e865f0d4a1a84251427784ee126a0a9c58f02a644f226cc0112021135600582fc844b0f9c1f782248583129416044cd98f232441228c5682a719740a944b7a2320394259cd2d1ae2120c6bc44b18b461eda206c2531af50efe85e90c1077e290a0e4c50f0a2210340e444ad865a1a121e6c0070b81095e1e6825685bb0a0c16e859e89572c8421344a98706481a251c4ed070a027c76a43c3934a0f0c06d8dae893705d44864289903204ec2ad427784ee0a2224cc95d00e23052225c44b1a3a036c65c4497835a06ac288905e848333d46838241197101860308704891f239458a806f1361122603087388897035c0708cc88523112c14844779b7a34741298d9c88df387c750846b84a635ba234c1c5038e004486e445f8d4647748f2429d9dae479435341cb87ca0a743e281ca8897112c0ea81db19b9113e4158a7c8897388c68281d31c9110ee1f991410d5212b403244378f46021220fc4c7159d0f2e1e5883b0d6a1acc4c2425784ae357a002c0ed000908ae43f822a882b3f14310440f845a0892169c2d30ffa0b44570427f802e16fc2dd8ecf04fe0d02206c011044d10264108786856b005c2df85bb09423b3c7ad847d056909ee0679003004109de13d8dad04ee369a13dc27b11cd0f2e4af895d0d5e256a0ddc5570375032e06583cb1de90fce25884e30d450f96204914087b312ac256856b16990f361e68cb901b233221e6c0dd01c634721e5c05f01950f2664f8c97090631aa001c71300050f162cf82831dd90f0e07389a2877f295413e827b1b7d0ece15384268757016c8894397850642a21c0c7010e3e037c16d437d854e204203bc45100ed0dc612d8e8e86bf015c0404077805614bc03b855d21590c0e06e8302867f10dc2ae8574867b151c80543378086331c346432981c2342a190c40d22150c7609287d4863722ac50c807113590bee17d899500e2261a186c8a3018222c217dc06d0d550b9e17390bb017603044ab42e7918e2aa405f8a7685ab0fdc21342cd932e266c219899485930f0c46242b7814a02ac4b7423982e62672104c173133d06f60ba84f909f6307a0afc14709f63c841ea87cb0dde3e0c799820902bd01ee0ba88c7014e2a9a031c07b0266018c09081bd00c601ec6f580f71f8a05d418e8bbe837b018c03d81330379018e361805d8472018c02e822d056e0294055892485170fc4213423980f604cc03181bd81ea04846f5406380f61b24145813301ea018c088861f1bd205ec14340638d92018c0ba817b037a3fdc4ad420d82e212a2094c8d31fee2342077c51308ed02761ef8f0280f701ec02e822d013a03bc88386c7025227c405582b682531b1c88390fb0152044407d822d1e0a02cc69a40ef81de0eac11686c905f602cc0528d7a81df3b1c30f811101521b2407789f913ee27c44f7874b1e6220a2077c0fb1bee18245d58a44813b017409480ef013904a603d805d0252132c7b7809c83232eec2198bb882fb05d40be409d813a05d4224861f045a05d40598d7902fb02940558954813b08b42e68fc50bb6179404e412982ea264c51089ed0c5604a48ca817513da28841168a2309f619441e686050cea0eec3e187731f5a287c27e84c702563f1436b85e50bb6271c04ec0b32135) (q (ReplayFast.packedGroup 6 0x1bec031414b87de109c1ae83550d5a01741db817b13d5050618a81410752018c356828b0361049e09481230022052c093815f0d922b8c0bd83630c9a0ea47e280a90a6a08e20afc1270022048c094814b06c61b2457182b8824f0044091812902960d8c3648ae31f8a109c05483bb024d052e27d814b02be0ea403186ad1f8a2b8c21380a90776058c2b78173152a2a2439686f3207e03ec24e908482c705cc54c8a8d0bfe2b220afc6c91f8a2b8c21380a90776057c2b78173153d057e0b98aa2829705041d480630d5a3f1421380a90c3e0a1c1dd86050ef20bcc8128f531d35050648f8951129a0edc1f64129824600440a5835506ba057c1d480630d5a0a2c106817b0752018c35682d507763f1405481630252050216ac2f10d5e0f3c16a89e285e326844f383d705ab0b2c73e420d862a06c60b286af0c6d05960b888d482bf1b247e28427015212541dd8bb70ade2eca0a5c123039e00440a583630d92057c0b283a9084e0eec19c8fc505960efc0548e3d02f606dc50388cf1405059621383bb1f8a02a40bd8a170ade284a0afc6c902960d8c0e7815f0752109c1dd83391f8a0efc05481b101ee1dc40db8e3d1ba20cac7348dfb03ba3ecc674415f915224c44a8894d02be242a0a5c1cf06da132c3648fb71f8a109c26e80a90c3e0eec19c806502960ea43298165059638f474381b70c122ea20b2c1470c0a1074106414b8ed206dc0a582cb1c8a390c3368e3c8297247c07d876c82471b042b982d502460d8c0a587530a95052e09183630d821d4c00880cf02960ea47e280a90f660f0c17888c3113a234446688cb1192046c316860302c90bc60e781711146229c18683bf036e369a16fc01b001a02bc8a6414b8ea6052c15cc17b02e626420a5c8c502e222a2091c6c10ea600447e280a9024608640a585f5045605cc545422b828e0e842ff889b014e2fba10cc71b1301052e4a781731541048e0e7836d09961b047db84dd00ca3f1430f80a90ea60044067812302960ea410683c3027a3fa442184b6841b187c48e8907050e1dba0a5ca83176612045bd891f0c0602ec6d44123839e0db41c190250bb2446c1158416823f19bc68940d38d8e109a008c0d30021047619591b88197010c21a8742806700cc3b2401182460fa4109838d05be2ad400882f9064609a4135811f0d922b8c376401182960474008812307d2084c1c682df1e5e0db479387f1068a0d0c2d982b90ff2032c05484270d5a0834332865f098a416a106ca45149227444fc411d82460b7c08e86c915c5058e24a89fa823f0afc2d585bc823b052c008812307d2084c1c682df1e5e109c356811d06aa1fc41a283430b660ae43fc80cb023e058c24a905882c702a40b1849509e5047e054811f02c612544fb4163897a10ba065c479098e032a08fc73f00b90476091814b00223cbc1b6811f041a047405483e905be109c356817b0a55047e797836d07d20b7c21386ad04260e341788163133a291c08f8a0282c70fa4109838d064a058c4d0414b82460fa41098ad713b9004609183e904262b5c16f8ab51e5e1d4c33186c11e2a18747ff86a700220db431a85c704324392091c2eb02460fac0a5452ba0d63e82279c17115190f8e3158dca825302a424a89d5025227da1c1c3b70c12409464f8e871d5a04f403281d903c633c2094c3e30add048e1c1817b0706048c78a835502e2235409488c087070bac091835506ba3c541f38382892b02a40889026862b22e445b88b5062a0fb635780628707109c356805d062a05cc4c683b7133d0c5645283b7116d07162ec8742836322dc24a88b482b326dc4dd856f1371048e2b283bb07da108c7e280a902460d8c093817b08463f1405483bb02e605064d0899f0ade2672093c12702e214ac46a87bd11a1049e45c88b70ade22d2091c56508460fb4797836d09960564091915d008e143c289886d0c7e1612091cf2f0aca0fb41b684cb08463edc26e81590362138426f8fc50c3e02a42108141024e048c27981c50bbe0a1c18a41c584ba010c0e28394862b1de481280fb12ee246446980c11b2d06c61b6803d0362143c289863f0f450566797836d099615942118fb709ba01942778fc50c3e02a421083ed0776033c18a815910fe3b0c2ef8273050e166c2ec874311d623a43f688ec82b3033c30f8159019e17a44348607204a03ec6cb882b14b1056630f87430bb2105c1c183110c3e1de43bb83c302e60b2c0ac872d1bb50c5609e884304d20e0c188831510d119ce7678ffe8acb0bac0a544f38ff203220e2c86b0601004e0e381c50a36004c1804495914e22e445180d107be15ba19ec90907c6230a192c2df0426047419180a904d613cc2cd862b0ca21abc3018672823f047c1f08f631e6d057e47d83df0e5e1f3478e401d876e0172008c01d0022002400c815e843314342b2918e823b0b7c1f48213023a35a4193832506461254135833d04d1057e8d5821881e303c4195815e8f0b09cc13781a71e1d0e1e00983868abb05542ae40b3845a02ca3becf2712651d963b282728ef324bc49587bd12591dde5c08b850f7a2e0a302c91d127e24f430289408ed31da407d8ba68ee324fc49e88cf12811dbe0db8e4c8edb25344a88f3f129d1da65ec8bdb1e7e2f72275c4eb09c2422c810868a8ebf05640ad8d3486330c644c24751938a) (ReplayFast.packedGroup 6 0x6de2ed850a817719fc05d40c9831a06248a6907700b902c613585eb00b901fe29385170c4100562938189003e003428b818f0162005403f8fc510da188c188407f802a1094007805d0a4606340c485170b6217aa00ac07f002902ee2938517082901fe007805d031a0624006801b08420ae200ac0b1001e01740c68189001a063c00a838d01761f948838867100601fc8dd806f076a145205dc18d031e0e34007805d0312006c82587271a7602ec058800f00ba0e7c0c4801f001a0dec70f8425061e21b46f140bb8162003c02e839f031a062400f800d031e3994703830f1baa109443640b1816209e43ef88551eba0fac0b9881e81632174007805d003600543ef80b110960b3442a8f5d07ce0fac429881f019202ec11b81b723f108de0c681890316368c6d382371b310b363ef800f00ba02c442582c7031a0624006818b002a0e9c1058e3b1c0e3964176883d036e074c429851d19e902c6007805d031a0624006801b05ca02c483b4279801e01740c68189001a006c13c884b05ca0ae683b906f0bd509e6007805d04161f7c007805d031a412c1d280a51aa504c6318813084e305d45be426fa04206ac0218176847719748f24235876a018a0f9c3eb15ad05de11a826f00b9040e138884900bb05dc15c805d0612240c081801d02e623c2081c30900ba0ae40ba86251b9a05d431286c1120605dc30f81f31d7205cc1db88f080bb0c2415c81771206040c02e801d04f20ea452d8f27165d040e08182b902ea189407e823b228e297211dc1750ea61892081c2b902ea189419a830904f20b5418481750c4a0ae419a8279059a05dc081823a859b1d4c52d4279920605d4312817700ba00741d48b2f166e296c884827885730ae40ba8625059a0b7c1b1827885d70f842b7427982ea189417589c1167609e4313862b16821b04895427984f208ec0bb8fa085d708ec3dc827905d61eac76c88290e9a2722175c62d04f208ec30184bd02ee191a16fc17504761ee413c86030c4a05dc43e87c90f861dcc414836313910b563a98a6a859b05d4312834906c6273a15cc17506aa1892155c6c918d108ee11d81751d8e189211dc1750152189211cc17517fd08ae0ba8856843305d441f420d82ea294a104c2091a3209546d0420984a2093c69041b1846234a42418d5682cb092411e8dd30906396a0b1d09b21b217aa0afc9711af1056684d8f0d0bd5052e67b8330828b1efc11d4143828a468a08bc5010b4d03ce079811682733d84505827282630f7c0a1412999fe1aac06e80e31a45049e35686c100b903ce07988bf07be0cf208bc94111aa0f7448d40fb81fa3e9a079c3e1067903c628881a10ded00ce8b98a748023135439b400f9e5e03c40078011220e00cc1aa88dd02f626a2019c0110d8e441c007811706d90046078800f002200cc09380f301f60d5409440fb801e03c40088033024e04e403186ad1f8a049c007801101e200cc09c80630d5a03cc09980a9022203dc0b880fa825305ec46e40fb8c3e0db46f480fb0e5903ce079836306aa26a2079c13900c61ab47e280f3015204a424a89b882530d743728afd0a6a2bfa093c00f01e21d4c4168a4f02e62372019cb0315f200cc1aa882d15d62c047fb8b0481e33cbc07890fb0252049c07886c7001e02a4098811b104e18c428280f70bd205ec471844d0bf23902098c6c7220e227c4dd89b70fce0bac21389af09b6168c4d9412981e2441c007860d0fcd049e078800f0022237c008910702f626aa078c00f024e04a40988363029602a40ac815f02b2209c07885e882b30d8c4dc89bb136e03c632983a907aa0e4c35785f91e020bac078414b829605640afc17b11d505662f4817b07c623b20a5c9bb07aa0562098c13900c61ab4098862e82730ea41d08af4826317a42ff813107aa2bda098c5ff15ea233c57b41298ea6003c09483630fcd04a63608753024e003c7e280a910d217fc2f44127801e004446f812702f62c1458189ab16020d8c357801d15d5049e007801111be1d4c0b98a50822f1f9c07dc2eb051503ce4d3835d15d1032e1d0806280672be41ae89aa801f00440e780fb01960d8c1aa84ff0d8e0bac2d687e305be045c36791751c8200cc271865b0cb202a42fc832d000e002c007852921ea478c571856d0262156c25c8129029603dc40d87751db21b643d5812700da03cc09c414b891605040a586490471052e0e687ab1db205cc1668484828322b44588453115d04a6094817b145a28d42298a3c8253059445c41278c561922065c2eb01f6073c00886c70b5a1f8c34287230cb6196408b90950c4200cc83e8df91ffa002406581238556179a08bc5ad083e2ce207dc2eb0022048c09380fb06aa0d7408b817b06ba04a4145820882530d741aa86ad00ba04a41d0817b0e81045e45b892d129e0e8403186ad051612fa07dc12701f60d8c08b86c902f60d8c7e280a9146628ac05380710d9628ea094c17b1429045e49f88b702361b247e280a912de259c07b83c681f7049c09181cf00220db409486c91f6e3f1421384ef01520eec0a08147029619540af8bd117e6310c1d080fb1ef6029c08b415f8caa051c23a822b1792029c41886a51795052e622822b17a905065da8c0b180e03ec8b48c04825324b418c82190d5a18ba093c123002204a4093835506ba0fbc0a0814b0752))) (q (q (ReplayFast.packedGroup 6 0x72a158c63509450a26102828884f70ac413d42b583160ad22e8d1990886405413940e38866174407180dd0dea11922ffc65905bd17de16f827984f21a222e8c45501b21b2a2a8c5d10aa117d617085dd031d09ce84d82728bd71fcc4ba88d10182245a19ec2f105c20cf22e6c4df14ad0ece1d98f18869b131c27e85db0bca0d340588525165a426a2e3cc17182a304c79f8c108b8b05d460745af8b5e1c922dbcbeb13fa2f9c1f18be885eb05d417a42bb8a36143c17182ba8b6305d4609401d860e00722d7c175003a2f122c9c1751829113e2c9844e8b5b28944ec8a1d14321abc328862b15a1164e41585f68637164c8cb898a85eb0bd418d43fb87f63d2a08fc6e90b5a047c68b45ad8cda19c468a45ab84a235222aec55d1f19052641781490965169e490895d079600722d2ce511c5e074c68645a383f614522ccc3b5074a16122cbc0d112a610cc4aa40138686004a1a3c0fd1f790afe1a382be81b738ac66f8e2d1bfa367c06d84d0868f0d1c15e458582ea2eb225ac54303f212d40bb457383f614a208cc14f08020462297c61706d50dee1bd800e89a314bc22884d08663101c198422d845a1e622b2c22d12e508ee116823a839308b40e4455b845a16ba077c22d01dd09be116826e829708b48364139845a052a02ec13900b9005e00b805c828b08b40a24159845a0562078c0f100b9152e3b2805c801f003c02e4547845a1d4229ac22d0d75117e116845e892f08b424b429d845a0a721e6c22d0799054e11681528a5708b44bf4529845a4312204c22d0811149e1169182861b0c3402e452596720172189c31300b91476562805c8a2f08b479e4417882e017228ac22d10e9098611682608a0308b447c4179845a05e21c5c22d071513ce116887a89df08b443b44eb845a1492056c22d0159020e116808289ab08b43cb416b845a05aa0cac22d03290c2e116830a898b210402e44bf845a453a215c22d0855104e116841285e30bc402e44b9845a3daa236c22d08d90e8e11683a283f308b40fc44b7845a422a25ac22d169512c61168b20895708b48fd449d845a165a249c22d23c90ae615c805c891f08b485b448d845a1662245d19f00b912063f1805c88d345d402e4467845a44ea229c22d227910d61168f0c885f390402e4425845a433a211c22d21ad10761168abe882b08b4822440d845a428205ac22d01690fbe116902087db08b45a843e9a0fa01721f3c22d0f150f861168efe87b308b478943d7845a33da1e7c22d1dbd0996132805c833f067c02e41a5834a01720d9c22d0365097612e805c84c7098c02e425984b2017212dc25b00b9085e10b805c8437086c02e4215842a01720cec19d00b906b611681ac835f08b40d741ab845a06aa177c22d05dd088e116822285d30ba402e42e185c201721e3c22d0b6108a61168228844f08b4113427384e601720d0c1a100b90efe2d5805c834f069c02e426984d20172109c21300b90ece1dd856e874f339c3098d10867b0cf402e4135886613c423a86cb08ca1d543ac89f51e5204d42c44041807201046838137826e379a1cfc6bd05f10e0e195832d09250dee1b08375811a089611685cc838b363c6c486411b21034e069800f00ba071412782490016441c1ba837b19b5034e007805d0016028c83b909b0b1e0e0c11280d287071b1c0058383073e1d0c883800f00ba002c051909b20ee163c58f84aa873f002c007805d014641dc1d984688707003c02e800b0146176484d437b8156123a0e2c6c7038a028c007805d001641dc84d84cd09fe054c57191070fcd0dd68838084838b003c02e80a30016133483b909b09fe054c007805d001641dc84d9107084e0a9c04281c4868b0d14124823119690d1665b823d19e501b603685468683244469a84831b25092e05481b1868206c4124824b1b06363c2418d328017003c3cc800f07060dd4007800b0012453c1bd41b1896a0954417400b8362002c1918f8f0d8e3d7a005c1b1068a003c0d681ab09d6144c005830102310e0e363878e86eb0dd41bdc6c70d090dd6007841319ee123405481b100ba099c1ba842502c90dd62ee84268363003c2098cf700ba108c21083a30f1e0cb419180090086123434280a906f6453c0b2c24706ea05940d8882e86f7003c1f48f3d14c10dd688c84b30466055c6ea4349847e09541ba8d50868b0d5400786c70745000e7778002822b035408a4341a23212cc1268de71d4a120c75941178d7e003c8978b550b76089a00bc017022d0cf600b87848673005c3394331802e16da0e5c01703950c9600b84b08633005c1ec430f802e1fda186c0170d610c2600b8adc85f3005c1a042f3802e1712178c0170b490b7e00b8fc685ab005c33042cd802e1852152c01705490ae600b91e2855f005c7ed4279802e3f3a135c0171d9d08de00b8f5a846b005c76e4023802e008a0e4c2a70391058e007816300b908ae1838234836f05d4553418f831e38a46a582551c71063e0c7840d1d69063e128824f1b21045622882ae817716b402e407f88ce23d2019c63b0316063c205812f06a5007e2ee8102802b00cc00a822b003e17947e2401f8312007c006818f022a01fc1884033802a06340c4818f045602c401981b701760c420dbc033003e0034361886c806706240c680b10066235c26384fd036d00ce00a80330455) (ReplayFast.packedGroup 6 0x234c8d082b702e2361445b8363050d045e30183b90ade057a079c5dd1d8e0234172816902c600b40b28421001e02cc05e812d01e60e3456b82ff0646277425a87e7010612540a040f39d8e0234172816902c600b40b28421001e02cc05e812d01521b2408b8413092e0d541918f8f2252178c079911702b61d7c1dc91a121dd045e05e8163005a0594210800f025a3b1c054808d0d92045c1aa835d01061f9c1da8728822f003c059818f05ca033c0b491ab0152045c11081ab01e605ac30188d3234220ac6e1416b81e605ac75141aba25e154419c416b81e6056c6bf4117801e089c08b911b01e60d443208d7f1d7609547514169801e0f5c21e9199087e144417f8009044d058e01681651d8e0234007816307ae46640b582fe82cb1b242ee868482c71084172800f016602f40968ec7015200b40b18355105a0d740418111050e0c5407c83b51bd1058e0b191a1129e0adc13841638c060ee47518d79211202ac8e688ca817b04b476380a9005a0234364800f05561d4c0598165010a058c210805f036205a4257812f1ede17742f182ff1aaa110c05e41698d921d4c016800f016605940b1842100be06c48858ec7011a0214155812d01523c5c0b48731019a178c2ee800705fe355421f81ab06aa02f61e881410f7a02f44b4414192ce468415b85711b0104b63648141005a003c059816502c6108402f81b122160aac76380a9011a07cc257812f025a3dbc2ee836d019a178c17f8d5506463a2c22181c683e71b240a0802d001e02cc0b281630842017c0d8910b05563b1c054808d1e2e05a40668731000e39a421f85e30bba0bfc6aa81ab0646071e0528341038a43bc259866f069246120d8c1f320fe3d9a02fc2ab0d92017a0b1c2ab0d92109c14583eb0572058a0b2c2ab001e02cc76380a90d920c74409839b22120d8c3ce8421061605920a0c00f01663b1c054802d011a05044ee835d06c613840418607038e1744422841307de06c20e3c083001e02cc763808d05ca10842ee81c70b460c5c1c382ff0a6a088a0e3c0cf076a112a0a0cec7011a02140e382e5041205040bd831a82830b94067800f01663b1c054802d199e180c0a0420982e60bea0e3cec7011a021400780b30d92109c14590af0bbd0506364800f05ca033c22585dd019e1a142278ccd04aa32ba06dc57119f902f62b88603023e01cc0a0402d9d8e407c116808d0d92003c1308871228a23bc30f8355064e0cbc1b180ef05fe0c24016827306a2063c172842107c2103c0e3808522163e3c3f391290ae2175c67180db01e61a4422580bd0411036e2d280db04a609446b743098166003a17fc00f0166040a077c0ef1cc5098600780b304c20bb600f826884c33dbc27f86c9018220141308427032219f404f88628573003c09c87ff0886023400584130362163c2a483c68273003c26384fd044a0d8409c428b84d205dc2a4822d0e6609a400787ff088602342098164845b003c1968375045908be1188d62818313fc17286c9001e14042ee90f2816f123424980b70445020e00b800f0106030479781ab035a052c00485110946108411740c1802e003c059801701060304210826904e63cbc0c8809b062e177a0c8c58f0945020e00b86c90106109a048c20908ed020e060801703221b2417280911d8e020c88389dd1026137c2eb86a7051605cc76d8a808517187c0608017001e02cc05281730e5a35fa041c01703220bb41b6405f801e442c0418f6700be1c120b1c00f08a6058a137c24f1b36035466d422f84de09a20c8c017032204bc1f8800f0d920aac79380b305160d6c84f80831e2e03342ee80070356040a0c8c22f03210a862f185d904e5064600b835d09a5005e0ba82ff018205d400b86c31f721c5200bc1750182005c0488bbd17762f045e18667178a1af41a38191063a0daa0c8c175177a03045dd801701222f045e18667178a1af4053920505422eb453381470ca623cc62a81cb1f8a0642150c70d216a400a00bc0170d5a03040ba82b902f627b435e86c31bbe0a8215cc6ef01810a865338062802f005c270817501823edc38a401782ea2ef45dd80c11772005c7db84fd0b6a2efa117c1730181005e0ba8bb9177a03045dd80a709f200544f6806f098605cc365874f150a2efc218847909fa08bc24890e7198a32e429c82a114ce166430783a701760b842928017057215e420f42a1997205d45a98401178a087c65d845d0d2213b4378865d0cde2f0a060c1751242003c06088c10d923b1c49280b301a202ac4918433054224b42ce83b91aea46646b842a181a224944918433001e02ac24f915f123e09c61d28d708183030449681751242441c0b888a484c3003c879826104e5049e28c812681f716f42f340c182ea248406080fb125e003c1dc827100c5030649281751242003c05983b901560302138c6af125503060488161124e033c0608d1c846b1a1c2ff8684828b051411a41278a4217da048c9070122003c138409184e202445bd83a5024e05ec4ea8fb709c21d6c150409181220a860b98a708123053c13884db1e4e182c29a842d012104d6261813481e30ba4078418b8542062a0bcc179001d0aee6fc80b0828b147c15d402b8056134209cc1390289049e3638126806700cc18444a38962003a134d07704d109fe0c6827e839713e434e418b8316)) (q (ReplayFast.packedGroup 6 0x6a61da808282b70b2486485d48283197424e40f3864e0d4a00fc1f30bca05d400f8295052e0a6c17282e102fa0b8c0d4814107720e941da80830bba00d414b829b05ca03cc61a8c0305ee276a0a0cd7b1a7a35bc6a68d770bba178c348835103aa2c4a079c2e10bba063c0a0869102b603ca0b3c2e105ca059a0c5c01712bd059e1f2840303161caa023c03505c20b940c58b530e5602cc35e85c3008e0b8c13a85dd0bc606a42a683d709e606e426f86a7052e298c05ec0bd02ea059a0dcc39d006906a62ee81b882cf02cc86d817d1efe08c201ac0350442059c270822e82cf04940b382a31f3905360a680c502cd041e0ba8c1c817b3acc7538d790b4239ca01ac1c90316011c17082e505c617742f185e506d20dbc0598035041e17d41a88175079602f411940358bca0dbc05984cb0a1e144c31f83690bc6177401a8413035210dc08342318462256a0e4c2e505c60dbc0f982e505c60da41728411052e072419185cd045f17947db41c9852e007a0c5c04705ca0b8c36186cf06d1011e17082e30bba17940e481ad095a072417082e3035e011c00381ad07ae06242f285e30bae07cc2ee82e5045e100c17c818b06320a5c196838302ea1cac531817d1efe12cc615422f83920b8417181af008e14a42f285e303e6177411082e5020f0f5c279875d044e041c0ba817d198a35ec1dc8498820f05d45868b0716222c2486d8106844f0f2c1198175079608c411380710ae232f468282551a1d089e2c986af182d07262f285e303e6177411082e105ca0b8c0818351031e072414b829902820c741e08227079605d41198369017b08bc7e280bc846705cc10640bd846219042b880bd0b26167460642318bfa304c60e8c250d6630aa117c3271f1e3eda113c5dd05c207cc17285e5031e072408182970282088414c831d07820b8c34289db064e0da2110c2e505c60dba104c3b90d3105060a0820904aa094469f420f8e560f04237420988d6387a0f9c0b305c1072635681b98b86040c14b811683073aac0c18ea4827306e400781c9027202342098443045a0284184824a839302840dc830904e506e621085d7022d06c62f58090832b05d40ca40c181821334124824f18ed06ae15d85950b1a02c20cbc17505cd065634183a912b905e60bd89fc82d705d4455802d1169059602b802282bb05d44ad40f589ee118a00bc0730d5a1a3c1e584ff02ea1a84099868f00e60f2c356817512b618ac33a813509022734341814702ba005c1d080f51f8a165c8af81111bc90576327895509f21b3c0b480d108ea03dc2c4869f0ed504d633a895502fa05740b283a5076a250c00b8a4b01a204d44ab41658b5205f4059867502ca005c0b491990b2e35c20b4c6170e6505960598133060e03d469687a708ce20046b882a1197217742288e0482bb255433a84ff0d12197434183a5028e121c3e94073801e01cc01680ab9302028405985fd0a0e25b2039c0a10d5a1a140b28260807700ec0ba87ea807700b43fa403580e607d4131814b0646010c0d785110156099c27184dd21aa1a2c2098479088602d401a8c9b037202a4395403580e6098c0fa8043035e14440a583230156159401d841321aa202c23c8443047e0f2464f8c9318d6326463180ed192e083c01a8133010a312a01ac429006a10e4299874481571394271839507220a5c1b8407380e611e423f815d236e02aa0aec47d08f241ca055c479088607d403980ab09ca138c23e847f02d605a418f830104b209b2055c3ef04c901ce0fa847908861394271830706560c8c196816b04ca05e401d839502ea05740cb8c970792315c6498c6b032a14dc0548b0d015603b4608807315f5065e0ba8479047a0e9462c8c4d090606460548bfc82f3152413281af00121394271825f097e0a5c1c8416b89ba139423c844309c61a2c0b4800f04b200ec1ca819102f205ac0ae419188f2110c0ba8c1f185a300441983c906f232520b5c47902d619c41e4874882f3065c62d416b82d611846558671192d05ae62b867118b905a627184dd0d1611e40ae816b015205a43a4416b879206e412a8c4d090631620b4c47902ea02ac61683b918ad0576638815d18b9030606084cc8293277c11982491cd5043e4ef82311aad034e6ac822f1ae503066298243189d0286364816b0b1e003c05083c7061217747e2802d0a7a152400784271c0a02340c881c9062e33642f440a182d6163c0bc85a9001205a4130816b018206c41b1816b0b1e05e400485a902d2028404f81ab00320c2400780d3108a25640548445021e05220e3c2431a8106c63628fc50362020c0b5858f02f200242d481690d8a003c43f831107163d3a0d8c16b0b1e05e400485a902d209820d5c36706c20234430867d11b505ae007816b06f60fbc1b183090bba0a2a0b5c3090bba09a20b4c00f03660d840d7416586f6002a0b1c3330622020a0afc1090991056e6a382511aed05067178d7d049e3a82096c44f1056234a08bc6a90dfa1a9a079cd8d1d62093c71a40bd9c6e363c1278eb2816f12341c280b6805b02f40968ec7015200b404686c9001e02cc07984270ba20eec0a0811707ea0fdc0ad8603108a1074123415b819e02cc46991a1056e20ac68f414181e6003c059802d1d8e023436484ff0d0a3d7c00585470bb221143208e04822f003c05980a9022e) (ReplayFast.packedGroup 6 0x2b40548ea50a7601dc725819b07b2379c07c90e701a101de0758e831b7a013c683802f016202a475280771d56157c0f882090a7e15f2056ce8303ba00fc380871f060500fe26b8199007e3aaa027ce2501d63a0c056805b1c96074402783970e161c0401780390162025c08640ad805e00e407580b1012e36f47418285026a389401181591d56077c3b08ea5015a04da0acc205222504de1c08198821b05640cc87611d4903ae01780eb1a0e043409b41938756392a09bc2e9108504360758d0701c60722075c02f1b7a3894059825b1cde3c1c38b870309ae01262f18eaa807f1504752402f9b7a09cc2f1810304e6389464d8eab005e073c0f081d51a0e0124725402f807e3a9475585531c4a14c46ba802f1a0e114419f402f820609cc64d802f03d6012614a867915e60d2a017ce251d5614c46ba802f04e6392c855819b0e160c1c3808ee1011a072201fceab04e635d471280491a0e00fc10091271c96035c0ea80e309cd01267128d75005e09cc0f080490db61b74777870121561c6426b8e4b060e07a40c940499aea38940f0858b026e38940f08d750b1604cc06a8051005e00ec29880890302012411e8e4b2156066c38583070d9a03ac086423d9c4a07846ba858b02660354081827303d20a5446c82931d42108417a40138646004a119c1d700a60a0c2b4423183c6077475584231c4908ae0eb81e31c962c5c75540e3801e00b405985fd1ae900c607186bd1f0e02cc0ba817d0d7a0894115872b058600c40bb8273045e1a9c2f3830b0dce10942798d7104ae165a117c5c3082900c6059822504561cac0ba817d0d7a35ec34785cb0bb21a9c6b9822f08a60c2c1538d1d00623532117c5cb1aee17646b9855305da354c2a486e70b0e09f41e384f31ae216e48a285970f3635e416887910a5908ae0718f72824313fc02386b90cae3d3c090817d016603248ec82a50105038e0ba84cb098e1ffc27a822b02f6287450d80e3143108ae0ba810a844b156c059822516a605d411542258ab608940ba83b90d2d08ae067817d05ce3472113c1f50205089627f80470166172c2ee80c90649080e1f680b304d2163c2a283c702431a0433f832f1f6e0482096c2e7040604b20f9ca670bf607ca032c34b00c908860ba8fd4841302cc0e242038d6a17aa0e2c2730bca059c139805f02de080c0ba817d038a082434c8457183907161a8818f1efe19042d581c480bf0c241398421020600b402f81b0841f040c01681b107d6017a0d8c273003e033c0d84165803e18ca049c039012605920f9c3b70e95064e046816e8153011421a408d8106003c1da86c91f8a02a400781f30d923f14046800f061200b42f481930bfa34f20fcc0a5163507ce04681ac829713fc13c40a983e6003c112802d0106003c0468527029602a42fe91d883e70284288800f061209cc08183e1012200b400f840f0f5a17aa018c0df0061034e06989cb14990726100816e82731b0409c419582ea30aa0c6c3af11c105c6277817681f7007c07d416f803e0bba0a4c5cf055e45f209ac189031a02c208ac0e70055032e05e80ca821702f420d40cb8836132c7b780cb01a207cc7e240cb92ba257c05e88c712b60bac0e48932817b02f408584cb01963dbc08a40cb821604d44af80bd12861704065410b817a250c09a816b02e2042a05ec149026a062c05e89cd0d8605f4059859722be361a0a4c13512be02f4068895d12b60ecc1f1816a826b02f4068895b026a25740a486031c7e05ac3a68ed90f561e543568ecb0ef904d64ad86b91f7204d20a4c943017a03444ad84bd0292257205ec4c7017a257c0b7895b02d638fc7b981b8817b06544a180bd019506560ca80bd817a083a0cac0170d1e2484031822b076e27344ae416f832a05bc4994195826607e427e84790b21042e09981950215083e347801712ba00740878920822b04544ad41f992b60cd408a852f23d107ce0c5895d003a24844af895b0372072449981f3069a03420f9c3b305d6231a0cac1f301a2062c1b98195069a018a0f9c18b12ba21f44ad41718d86042e0c5895f02e2256c08580ca82e3062c4ae816b12b621f43e9413582d605c44638f8b09fe1ae449980470c5a04d405d410b817a07cc06840bd898e185c8d889d7021602f20f9c1f312be07e40b580f709ea07cc4af862b201a17e405d816683f305ac31586c3026907ce3f482a4837306e4087918b0b4d06e64ae81b9128507261ac85a6822b250c4ae81150373034425e81498c06034423a865309f6051c4aa895716661dac2cb8484822b250c4ae862d09f63f14356810f1242411c2608674821f0d347e240cb802e1a3c0658920817b40640b340478d7244da01ac149021d007e2ee801f008e33ac01a4047817a00d417182e1003e04542158359008e02f208ac0bd008e00d414c80bd10a20d641ff82e1003e0b8c28a81f9096e020c01a829505320b9413a8167076a04543568062822b0f5c27982271d52393c6e08d0b1d5e04546bd40bd817a08820b3c6c30d0902f6172803505323f4420d40358bae0b840598167006a179417182e1003e0b9413a804714c60f5c27981b90392153434280bc83930d640d641b986b212e20b3c03505c60b84172808505ea02cc12040358bca007c17082e302ce00d40dc8685065a0e8a0dcc2e105ca0ed439583fb0105)))) (q (q (ReplayFast.packedGroup 6 0x85c05981fd0541008601286bd027200040108031004e059400f8087005600bc01d8ce91c7a0bd40ee84cb1bf6150c01b857c8077157c865857d0a1a150c150402f827200bc67c81d119ba150c1b7857d099600de7c385588057021442184cb005500be17a81d703a604cc70683690dce0cb4191832b1cfe3a1c73c8dd70cd603fa013c021019e04e40128017025a009c6648c6300620bd4265802f1b76076c0328da6806308340ba8694805f04e401080cf004a005c096802719920bd426586bd18c6173c2f18dbf1b5e00c40ba83c51b4e174c033843a80571af42e1816507e60a8401e854301020164445402780420c5c25280851086347409e81571b29008635e813900420c7442d836e804323f435e813911e6009c0b7802b06de00cc1a38021098900ae47986bd02723edc6778fb909fa42f42f189010eba0da4197832b052205d486d818d1af1009e47e88f3027205dc139870500ae00841b7875d06560da2010c6bd230e008452f40258d7a04e401280270052059400f808715be278409a82af06dd00a64798d7b005200ac017870500ae0ca2017c17714c60ba2015c8f31af603844808d0a804f009435e81391b820c7442d836f004e00a60ba80bc804f009c74482e9016635ec0c780d503ee342a013c0dd01b2342c66b8d7a804b1af409c8025019e065c6e040258d7a059400f8135004a000c1cf85430dda09ca012c01f0d7a170c0008eb70afe04d404381651b82004c0128e4f054e045a012c01f1d12170c75b8275194a1a3c02a81bb039e075c0e882811a1638a44218425007a07fc144833c802702c40bb83370579000e15686ed02ed000600180011d62038c0ba80cb0b86004a00bc4ff008d004e00180bd019e0b9c6de401182ea032a002c0bd058a126a001c0031d06001400880131ef236f2009c00301be3a0a008c0031d0600047588d7502ee03643848dbc800b039c68340038002175c75840018022341c0028e8301ce004c00184e70022341c0028e8301ce000c00081fd03ce3aac72582830b3e00ac7778ea50e3a012c2a7844305b62a740d940138022341c0028e8300061b240738eb5084e04e400b881d11d90046071800103f600bc002801102ee064c6de8e831cde09f42c38003000216cc0da8557057a1e240fd8024802300147418001002609746ba81fb004e36f406c8010804f00f40fd835e802700040fd8012804b0b4c46c4013800a3a0c00880e501be35d42758dbc8023000c2734005800a341c00081f501c6000c000816f04c635d407084e6800b000c000803d03ee038c0148d7506be36f406b84e68007073c00180e3002636f400080291aea035c0b782591cde0a3c00f849a8007004c6de81cf00023a0c00180111a0e014406e81e3046200ec755825d082e150c44b8e6f0646379c0c2808f1e0e3a5c01380048023073c0428001000633ac09f81cf0002000c021813b1d06004c2d98c9b00223aac0ec8e4b00b6159c15f916c802304fc0e780010006010c09d8c9b0a86222a001c0011aea073c008915d0005004600080131b7a3a0c6ba80d90022341c027803d039e150c7558eeb224a392a008c0131b7a3a0c6ba80d902ee0a140e7800100a2078c0eb80251d56392c2a1855f06fa225c00881af035a0b3c00390cb06aa0d6408540119bce073c0098dbd1aea022400081890b66003c24d8213042e11ec01b83230686004201bcea100763a5c0c380ed0d9a1b84061816102b617b47ac4013839e000401b8d07007e004c741822b02ed004e2f180371a0e000401f8d75004a073c75581db1c960a7c0f289130566004c737850f1d423a5c1c68377030a161c045915d051a242c108884d1bce01ac002c0050e2d00fe0e7803f1d06098c184816e807f073c0f181d71d56392c2a1855f0af900de0e7802f8002015c01e80808053038c0b782628007055c6f340019c4a00bc00080031a0e015c01482730206026c14c80cc8053073c889400383c207740e980748003000c058802f000201847254001805200dc0008d06806f000c1398e831c4a167c77e803e8003000c000802f0daa09ca000c029000609cc0588e83026a00bc712827505520ab41098e4b1d4210641e28d07012604ac7768e83083200dc1e28d07001e0e5c000817314a6081475582d91dc100de00782d7118e250c39083d30da2044a014c02f000609cc0588e8300520aa41568e4b1d4210642758d0701ce0b72014ce25005e09cc0228ea5006e02c4741848f079a456479383e7016a14ac72580411a0e039c1194003805e000c0248029009f038c0be8d748093155c2a9804e8053012403b8d071c4a135c38387830a6200bc0018103013600a42f285751d6a0334228852d000e3a947788eb2800700a403b8d07005e3894236803f04b61bfc73780030912392a014ce2504ea01dc683802f053e392c859870b0e020a64081803f008a1c4439e87830e1e1b7c73785870aae0a8c75080291d6a1e7c02440299d4a10a43a3870100a600a40c086ad0bc23aac29887190306114421c84f10f0201e42bb86290731011602280b480ef00bc3258de7040244540ab8d7480eb3a0c027ceab03da392a017cdbd01d63a0c0278d0701ba38940ee802900a200bc0548133046601d472586dd0e0201dc01f40a99b7a03ac741804f1a0e037471281dd005200bc058809702d6) (q (ReplayFast.packedGroup 6 0x2f9a01dc00b08ea0d340ca4039801600e40ba8c330a0a1a6427d802d0472051c39d8653006e00fc612818b014e00ec23a8c55032a131c27e919d00563edc26c8a2100de312201dc00b08b61dec3b1817b14420c7405c803a807f002c01b81751866141434c84fb005a08e40a3873b0ca6328c00f8e89184a032c22d877b0ec6037c01dc677005500e60ba800b07f100de0058106805b002c0ba802d001605d41c7402d955a002c0ba84011e3200b2018c6ad0039000e35e8fc50016000c0158005155a2a9c03d8aa9155600dc5958aae800b05cc0084003801605d401c803100561af40de8003000a0ea40148fc50067002c3ff8033143a21f4612402980161af418e89e111e600a405e8d7b0bba0394744403380160ea432981470ffe00cc60e887d143500ce0058ca3166610cc3b581cb1052256a002c00b007205d460f80050055000e0058175007200ac0018c1f000b0f6c0028c2d0b6a02f2002c00b0d7a13f47db85610179000e0058031028e00e40de86bd02ea00ac3298003184a3074002819509fa3edc016c5550179001622d8475097610cc59980f48007002c01883a90d7a05d4002802d098e13f47db80bd000646a40198178805b002c00280310752194c0a386bd02ea00e4015802d08e62f82016c00b037a1af401687ff08ea20a43b58b3308e62f8a002c00b00620ea43298147007206f40ba802b2316001401687ff08ea20a43b58b33143a05ec05e402d80161af47db831d13c2137c47980bd0006458405385d90c6a398c7bf400580160ea435e83730d261d2460c86030a0600b450d8fb7063a278426f8b97000645842ee8ee70c6a18e4178800b04163964163800480731adc7dc8fa5006e1ffa018c175001602f40188039080a3c6400586bd0e6a13fc2b040398016300427f86b91f6e1722018c00b136a1a0c11c8175001600ac35e8bf917f63f140538b2b17f900be0388016805b03dc08d862d089900ae0ba800b0cea002c0158c17005a00c42d886af005e3052018c00b0b6200ac60b862b007230440b98aa5006230540bd8a19076622045fb402d80161ab401c8c110056305c2828173154a00b43618c0d182a16c4328862b00762f7c01f87cb1eda3c9c5fb403f9db23ccc2ae911e8077002c01c8c110b623054301802b182e1944282802d07be02742e383930f96055488f4039801600ac0188c151f8a1ab400e834d177100c67d78030805f3ee436b402b801605cc5528c0d005613e4053802f182211d401b8c1502f6286471f8bf70e72051c32980030b3623d201bc00b09fe011c23485dd024100be00586bd09fa00ba016c02d1f5e00da016c00b172a00e400586eb00161ab40168aa5182a278460b86af182500e60058b95005a2a9447e800b005a2a9401b8ddf0e722fdc60a8c1700c60d640878bdf18220f544678c12806f002c375403180161b5a017cfb70dad00b600587128057002c2e24017801605d4470817b001605d44d684cb002e3dbc588401782ea005c015800b02ea19a45838b09002e1a3c00e8aed021e2c34587862b1f3d00ae00586af161d005e0058175160e2c245898b0f04321af45858017054a2c440c6802a802f002c0ba8b1301fa0864016801705aa12042ee8121161900b60058175031a2c4c58586bd160e2c245878b1100572cac7e28b0c804f00e401e8272804b09cc2b280b08043100410981450a390066005817c8027002c861400f86de002e364800b001e004c634802d014202cc0d84013801e02cc05080130016083c00740138026002c007845300bd004e05082ff00170284016822d1e5e1b24046801100160d8c3d984a700da047a008c01300221af4010801702ea172c00c40138d9200b4009802180420574055800e804300b40088175005a06e405e88c712ae25548c8918709360b9c49983dd02861be456086748033006401680cb0fd20c9400b401992b6004e27f800f014243cc2fe80b3129a01cc1d28d7a800704e435e8025002e008400180270032004c139810300560ba2009c019004e004c0018021002e009435e8139016623cc174854b035600e451f812d1991006601385bf0b76004c0018021002e009435e8139031200bc17481a1033a067c25082f9046e11f400c817711e621bc04a892909fa187c7ac8031025a101420582fc806307ec66440198d7a201415884fd0c3e09fc7ac8019095100be01380030042005c01286bd0272000405981f502ee103411784ab025a34741268dae805710341178091095604b2009c0690006008435e80270bae04d40158013081200bc07881a1230e09cc28686d2805f201435e84a1056a1424158401380d2009c01585d7026a004c0018021002e04e410386e719d600bc112822e805f01a410388050b761af40d0819d094209ac158827b09fa177c30f82871c9a3a9c74381151d5900ae2eb81350b7e000c01086bd027205dc05880b311e621bc28680430342008c04a84a1046e026423e84ed0a120f0c15a8276804f004c0018021004a1af42f382e9016607d435e83f3002e04e408181c5053a02dc27e914508be0f8409680908027008400b86bd0af6173c2f18135055e0524351863504d6004c13980b1016621bc04b821b0a4a0c14761861b02c5004e0fe80208007008435e85c302ca007c04385790af604d4179830f046e000c351801304d6) (ReplayFast.packedGroup 6 0x59a029c0091399014600480ba808705d4028403b82ea010a01cc17500d500c60ba8052805f05d401d402d82ea02e2005c0f7019d000e0088003005a00e2001c02d02ea016400583590005002e0ba802d00b200b4001827502ea33bc2658f270016018c3568f6f1f8a0c7403d88f3002201d430f839b0f3a029c259402d802200ac01480f5005e00b40098031014e02fc35786ad04ea05d400c8b2b016e203c030402f805a03d40098029000609d40ba801d0106004405f817b06b202da016c02d002e00c400880bf014e0b2c017402d801209d4016402f802200bc01580e90dc619da018c0110062004c3618fb902f6033a018c1750062022401584710ece1f3c55b80288063000c1de804c800705d400180550062004426581751ede004c03280770116199c0144065806200440ba8065011201bc34d87cf0ece03b2032c05509963dbc04c8031002205d4032807300c2026c04b8762813705b40154097814e1d5c2328433005501ce2658f6f1f8a043c35680b480cb01bc19d8adb0d3500c601880f500e500c60ba868f00ca0f7c02a84cb1ede004c04b810f1f8a00c4041409789963dbc009817500ea15bc014408d8d5e00a202ac01901ea05d402a8053019e01ac0378a0d005501be32786510026016e004848080b30064035402d817612044e686c30626059c32c80f11f8a00b2026c173015900e60b980d4806b3dc400940258772001a00cc17b0021002636180190012016c34284ff0d12196c32e880d0049006601a80190166002402d84ff007219ec26a8059018100e627f8009003200d42c782290a16132c26c40358166016c13485490ae6002200cc00900b202cc02d826909fe035c10e85d91c0a030400485cb005200ac402834f0ae20e2400b811903de0b02004c05b09fe006400486c30d121a1432d865d0aca009419681708013006402d84ff02ee002411d80388013006402d817704e604d427f86c30d121a1432c81410a9a17dc00481af0af203ea00cc0b30b52032c0b4919900561b0c00c80070022016c27f8269011a00d43438141013617646b58451012e09bc65b403580b6032427f86c3019602a416f801904d2201406b80c10b5205a48cc82030cfa013427684d5013e05440e185d9006d006600381a90d8602cc2ec800700b602f40d1802b01c6006401a80d2803302f40d185d9031213fc05482df01c6004402d80a1013604a401580110cd20c8c196832b00520064877806f1986190465e406f88a201bc6c58d6d01fe34c2050c05b09fe145c0a080a0817b1764008805b0056005c01482d100e2036a054c51b0c2208d2050c1bf0759025e0038243049232ca046c08d01d6071c6b0408d9ae238841228e7e80b702340fa801f09fe016c11d85e50bba1a2202dc0b305d901662a48572802705d407a80590152116c05e80290c56004406180d90d5a016c050810f00c6025c0158ddf1e3217c42238013077605fa02dc01102ea016a06cc1750022036427e805b80b600ac0ba80590b6a02a206cc17501b103d60ba8002814305d405040c382ea030a076c471005503ae124824f1c21039e00f80bb033a15e407382cc8163069c1df80b081cf02c410b80e1816609ca065c1a9000f02cc003406d82ea01b2003c0e10196001c075800105420d4401584511ae2094c71040e181ce07d404640cb81ce1774073808d000203b4073400781ce03ac000808d016603b405980e7011a03ac11380e10166039c00880eb01ea123462b80e30dce001c00481c50e0a0f3c111901f1a3a13f4276814f019503d614c844a81db32e412981f519b90386070801081d71774073c0b3002203b407380eb002103b60528cb881d703846af40e5865a0472071c6e716623bc410440dd82ea012a06ccfb70141035e13480c102a503560ba8066819f05d402b407382ea01ca04ec7ff0052034404e84cf0c0618ac35780ce80471d740808105004503460bd8052819f40b4321843301ee015a017c011005e00aa066c59d00ad002e00582208197002c0cb40c38016158a05ec00b0e4902e600585b6816f002c2d640b5801616ba056c00b036d02ae00585848153002c1ed40a18016160a04ec00b0ac1026600581bc812f002c0f9409580161912049c00b109d02460058448811f002c73b408d801605ba045c00b17d502260058c2080f7002c60c407980162a9a03bc00b17c101d60058c2280e7002c614406d80162e62035c00b1439019e0058aa880cb002c5f14061801630ba02fc00b17c9016e0058c2c80b3002c60f40578016286a02ac00b13f9014e0058a2480a3002c504404f80162e2a025c00b172d01260058b9a808f002c4ec404580162aaa021c00b153501060058a76807f002c4c9403b8016300a01cc6c30d1100de3a18207002d00d61a28451006900b60ce8620805305d4005895b00521ab401b800b1f8a00ec0ca4029801605cc556817b1442132c0168b9d005200fc6198f6f006e1cec7938be7026200e201fc00b1c7e3f0439d4029801605cc556817b144200a4031810f0016065401b803b805616d401c402d805a1af4005817512b615ac22c802d801600b400886c302ea3ee42aa4039801605d4612402d801605d44ad800b02ea30940058039006e00b40ba873b0d5a018c61985050d3213ec11c81470ca6116c01d877f0fa205ec7908a2106b2))) (q (q (ReplayFast.packedGroup 5 0xa426384fd02be042430c8365002e15c4008807100f211040538a0b00ba1e942f940058022002c0ba8005008a019c2da8078800f010c003400b8022009c0ba800b0996043c7b78013001e377c00e865306ca00ac00b8029098215c400686ad0d7a023c440806123da017a006c00b001e007c00684cb06ca04940a6831d1026031c15680231ef2020401e82ec801f002c087800302ea012c02480a7005200ec0ba80030096132c7b7801b0025002e087800302ea01b400f800d0016003c0128021002500963678073006615e404240218ffe00a40ba817b00ae00e4053801b965600aa007c01f039a1ffc01486ad0d86004c03a801d001e006c10980b080371b0c00986bd0d5a11d40ba8043014a05ec0188057007201bc2ce807e801f00a435687ff0d86004c03a801d029e100410f801f001a009c0ba800f02f602cc02c80cd03f1003e010800e8017007c3ff802900161ab435e86c30026009403a801d042602c400d802a8017007c006800b0066004c012802d034a00dc02383bf024602c2023c01f001a002c0198013004a011a016c01f001a002c0198013004a00b40278047808e00aa027c50f0a260cf2023c01f001a0c3c00d403389fe014405486cf01f500b600f800d001602cc05780c5042a0c84058802b003613fc02880a901f5006e009801f001a1ffc0148175013a03442b886af002e01d4010801c801b006c00680af0191002e2b6802702ea002c02a802b013a2b7c157800e801715b40e687ff0052009c0ba85f90a7e0c3c047802d002601ec01580170762002c2c0402d8a7e1ffc0148669004a186c2f7851d005a006400e88730061009e0238407025e009c00986c300c9009e023801f00ee00440148359006604d4013801d00ea1ffc26384fd009e0174198404f89fa007c07280e0804f0d641fe848b06ae031c012802700f900ce03b801100520d64019804f0ffe022403ac60308ea13ec0ba814702f6194c3e48039166a015a027c4c709fa46a439940338bb613ec03b804706b205d40158fc5006601d4027407786b205d435680470022101c0438029025e019400986af01a1019600f84ff00ca1b3c0288077026a0b3431e81c101e5011e0ba83590006006402340899e4e0072036c17b008d013e245801c808700241dc80128077000c036402f8006037200ec01102f6010c00e802f0022000c0b9804f06fe00ea00ec08b00261a3c01486af012e0224087801d0155025e04580130f7a00a2045cfaf008502260ba8190809f05d4027407b8012039a03bc523024d01d600480ee80e70024186401d8cd20072035c00907d10196004842e80b300241e3405580a2) (ReplayFast.packedGroup 3 0x14000817501fa016c048861f1af2002c00880a7005e2784006400b800203f402d861f0026020c08890250ffd0026003800102ea018c07e805b012240c2003c0010d5a1af40314005814600040418175000a044404a87ff0052226c30381471bd20074029861e800b00440038009000a13a418e4009800e132c01a8001010619a48134007800221fc761400582e61a32000c02b000a001c0348009002600440528043001605d405980170b3a00042ee85db1abe05cc06f8fc500ce11540224005800a00aa00bc01100160132007c01f005d00360b98078800b00440b9800b000605d4020801f000a002c00c8175007e)) (q (ReplayFast.packedGroup 2 0x13f4263800101060edc003850a80070004041800307420edc00e80530025000e0008015000605d400380050012002c009802b00a218040a5854d00d6004400f800f007616d4024400b80120004334861e8013002c0048007000a0154009800d002e35e40538010802f00040ba8090801b0234049400b800e) (ReplayFast.packedGroup 0 0x1232a000a000c0130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24998 : (runProg 6 (evenMask 217) (s24998,get4 s24998 0) p24998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h104 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s24998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1032 92),Z4996,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1612,Z5715,Z1612,Z1612⟩,⟨Z2957,Z7408,Z2957,Z2957⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4580 u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1154,Z5235,Z1154,Z1154⟩,⟨Z2155,(R Z6414 u94 94),Z2155,Z2155⟩,⟨Z3201,(R Z7655 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z488,(R (R Z4810 u72 72) u124 124),Z488,Z488⟩,⟨Z1304,(R Z5370 u124 124),Z1304,Z1304⟩,⟨(R u109 Z2361 109),(R Z6830 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4901 u72 72) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1491,(R Z5518 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2687 49),Z7017,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5018 u124 124),Z1088,Z1088⟩,⟨(R u92 Z1656 92),(R Z5767 u102 102),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2996 u124 124),(R Z7454 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4736 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨(R u43 Z2218 43),(R Z6595 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3252,(R Z7772 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u43 Z532 43),(R Z4828 u72 72),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1333 u28 28),(R Z5416 u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u113 Z2515 113),Z6897,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩,⟨⟨Z922,Z4936,Z922,Z922⟩,⟨(R u14 Z1525 14),Z5550,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R Z2757 u56 56),Z7078,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z5827 u102 102),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨Z3063,Z7507,Z3063,Z3063⟩⟩,⟨⟨Z320,(R Z4771 u72 72),Z320,Z320⟩,⟨Z1199,(R Z5300 u124 124),Z1199,Z1199⟩,⟨(R u43 Z2250 43),Z6728,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u112 Z3300 112),Z7852,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4848 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1387 92),Z5453,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2551 113),Z6939,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨Z980,Z4954,Z980,Z980⟩,⟨Z1575,(R Z5614 u124 124),Z1575,Z1575⟩,⟨(R u120 Z2820 120),(R Z7144 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4488 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨Z1962,(R Z6133 u94 94),Z1962,Z1962⟩,⟨(R u109 Z3145 109),Z7576,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4789 u72 72),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u120 Z1231 120),Z5330,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3384⟩,⟨⟨Z724,(R (R (R Z4868 u72 72) u100 100) u102 102),Z724,Z724⟩,⟨(R u92 Z1450 92),(R Z5480 u100 100),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2612 113),Z6975,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3680⟩,⟨⟨Z1005,Z4973,Z1005,Z1005⟩,⟨Z1591,(R Z5664 u102 102),Z1591,Z1591⟩,⟨(R u120 Z2884 120),Z7246,(R u120 Z2884 120),(R u120 Z2884 120)⟩,(R Z3999 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z1616,Z5741,Z1616,Z1616⟩,⟨Z2965,Z7419,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),Z4588,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z5244 u124 124),Z1160,Z1160⟩,⟨Z2178,Z6434,Z2178,Z2178⟩,⟨(R Z3208 u94 94),(R Z7659 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z501,(R Z4814 u72 72),Z501,Z501⟩,⟨Z1312,(R Z5374 u102 102),Z1312,Z1312⟩,⟨(R u112 (R u104 Z2472 104) 112),(R Z6854 u94 94),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨(R u49 Z2699 49),Z7027,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z5026 u100 100) u124 124),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5773 u103 103),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u43 Z3002 43),(R Z7460 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z263,(R Z4740 u72 72),Z263,Z263⟩,⟨Z1186,(R Z5270 u103 103),Z1186,Z1186⟩,⟨(R u107 Z2226 107),Z6638,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3262 u111 111),(R Z7781 u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4832 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1342,Z5425,Z1342,Z1342⟩,⟨(R u113 Z2521 113),Z6904,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3570⟩,⟨⟨Z929,Z4940,Z929,Z929⟩,⟨(R u14 Z1529 14),(R Z5595 u124 124),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u120 Z2771 120),Z7093,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4344 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5056,Z1109,Z1109⟩,⟨(R (R Z1833 u100 100) u103 103),(R Z5993 u94 94),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨(R Z3076 u28 28),(R Z7534 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4775 u72 72) u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1206,(R Z5311 u124 124),Z1206,Z1206⟩,⟨(R u107 Z2272 107),(R Z6739 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u120 (R u112 Z3310 112) 120)⟩,⟨⟨(R u45 Z634 45),(R (R Z4852 u72 72) u103 103),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1393 92),(R Z5464 u100 100),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2555 113),Z6944,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩,⟨⟨Z985,(R Z4958 u102 102),Z985,Z985⟩,⟨Z1579,(R Z5630 u102 102),Z1579,Z1579⟩,⟨(R Z2839 u103 103),Z7191,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4520 u100 100),Z141,Z141⟩,⟨(R Z1142 u94 94),Z5216,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1969 u40 40),(R Z6197 u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z3158,(R Z7597 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4796 u72 72) u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u120 Z1240 120),Z5340,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 Z2326 109),(R Z6797 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3432⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4875 u72 72) u100 100),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5491 u103 103) u124 124),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u113 Z2617 113),Z6981,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩,⟨⟨(R u92 Z1020 92),Z4979,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1600,Z5670,Z1600,Z1600⟩,⟨(R u49 Z2902 49),(R Z7263 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1068,Z5006,Z1068,Z1068⟩,⟨Z1621,(R Z5755 u100 100),Z1621,Z1621⟩,⟨Z2979,Z7427,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z207 1),(R Z4652 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,Z5248,Z1167,Z1167⟩,⟨Z2204,(R Z6458 u94 94),Z2204,Z2204⟩,⟨Z3220,Z7683,Z3220,Z3220⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4818 u72 72) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1316,Z5380,Z1316,Z1316⟩,⟨(R u113 Z2507 113),Z6875,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨(R Z1515 u94 94),Z5536,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2718 113),Z7033,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1097,(R (R Z5033 u102 102) u124 124),Z1097,Z1097⟩,⟨Z1731,(R Z5786 u124 124),Z1731,Z1731⟩,⟨(R u43 Z3018 43),Z7479,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4744 u72 72) u103 103),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1190,Z5276,Z1190,Z1190⟩,⟨(R u107 Z2233 107),Z6714,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3268,(R Z7791 u94 94),Z3268,Z3268⟩⟩,⟨⟨Z559,(R Z4838 u72 72),Z559,Z559⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨(R u49 Z2526 49),Z6912,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩,⟨⟨Z933,(R Z4944 u102 102),Z933,Z933⟩,⟨Z1534,(R Z5600 u102 102),Z1534,Z1534⟩,⟨(R Z2785 u102 102),Z7110,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4416,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5197,Z1113,Z1113⟩,⟨Z1853,Z6050,Z1853,Z1853⟩,⟨(R u45 Z3108 45),Z7542,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4781 u72 72) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1213,Z5316,Z1213,Z1213⟩,⟨(R u45 Z2301 45),Z6747,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3322⟩,⟨⟨(R u109 Z663 109),(R Z4858 u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1404,(R Z5470 u124 124),Z1404,Z1404⟩,⟨Z2574,Z6960,Z2574,Z2574⟩,Z3654⟩,⟨⟨Z990,Z4964,Z990,Z990⟩,⟨Z1583,(R Z5650 u124 124),Z1583,Z1583⟩,⟨(R u120 Z2873 120),(R Z7206 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3885⟩⟩,⟨⟨⟨Z160,(R Z4544 u124 124),Z160,Z160⟩,⟨(R Z1146 u94 94),Z5222,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2021 u40 40),Z6226,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3176,(R Z7602 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z459,(R Z4800 u72 72),Z459,Z459⟩,⟨Z1254,Z5346,Z1254,Z1254⟩,⟨(R u45 Z2334 45),Z6804,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3454⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z4882 u72 72) u102 102),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R u92 Z1465 92) u124 124),Z5497,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2648,(R Z7002 u94 94),Z2648,Z2648⟩,Z3712⟩,⟨⟨(R u92 Z1024 92),(R Z4983 u102 102),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1604,Z5697,Z1604,Z1604⟩,⟨(R u113 Z2928 113),Z7276,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4020 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5012 u100 100),Z1076,Z1076⟩,⟨(R u16 Z1633 16),(R (R Z5761 u102 102) u103 103),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2992,Z7433,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,Z5257,Z1177,Z1177⟩,⟨(R u43 Z2211 43),(R Z6582 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3236,(R Z7702 u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u43 Z519 43),(R Z4824 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1326,(R (R Z5387 u100 100) u124 124),Z1326,Z1326⟩,⟨(R u113 Z2511 113),Z6886,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩,⟨⟨Z906,(R Z4930 u103 103),Z906,Z906⟩,⟨Z1520,(R Z5544 u103 103),Z1520,Z1520⟩,⟨(R u113 Z2726 113),Z7068,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R (R Z5039 u103 103) u124 124),Z1101,Z1101⟩,⟨Z1755,(R (R Z5801 u100 100) u103 103),Z1755,Z1755⟩,⟨(R u107 Z3042 107),Z7485,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z300,(R Z4750 u72 72),Z300,Z300⟩,⟨Z1195,(R Z5291 u102 102),Z1195,Z1195⟩,⟨Z2242,(R Z6722 u94 94),Z2242,Z2242⟩,⟨(R u112 Z3293 112),(R Z7796 u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4842 u72 72) u103 103),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1382 u28 28),Z5441,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3596⟩,⟨⟨Z958,Z4950,Z958,Z958⟩,⟨(R u14 Z1539 14),(R Z5608 u100 100),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R Z2809 u56 56),(R Z7137 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4440 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,Z5206,Z1122,Z1122⟩,⟨(R Z1863 u40 40),Z6074,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u109 Z3137 109),(R Z7569 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z356,(R Z4785 u72 72),Z356,Z356⟩,⟨(R Z1223 u56 56),Z5325,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3339⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4862 u72 72),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u92 Z1442 92),(R (R Z5474 u100 100) u103 103),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2602 113),Z6966,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3674⟩,⟨⟨Z996,Z4969,Z996,Z996⟩,⟨Z1587,(R Z5660 u124 124),Z1587,Z1587⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7234,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨Z165,(R Z4558 u102 102),Z165,Z165⟩,⟨Z1150,Z5229,Z1150,Z1150⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3183,(R Z7634 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z475,(R (R Z4804 u72 72) u100 100),Z475,Z475⟩,⟨Z1287,Z5352,Z1287,Z1287⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6820 u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3464⟩,⟨⟨(R u16 Z783 16),(R (R Z4888 u72 72) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,Z5508,Z1471,Z1471⟩,⟨(R u120 Z2661 120),(R Z7007 u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3718⟩,⟨⟨Z1028,Z4989,Z1028,Z1028⟩,⟨Z1608,(R Z5709 u102 102),Z1608,Z1608⟩,⟨Z2946,Z7399,Z2946,Z2946⟩,(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1033 92),(R Z4999 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1613,Z5716,Z1613,Z1613⟩,⟨Z2958,Z7411,Z2958,Z2958⟩⟩,⟨⟨(R Z191 u100 100),Z4582,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1155,Z5236,Z1155,Z1155⟩,⟨Z2175,Z6418,Z2175,Z2175⟩,⟨Z3205,(R Z7656 u94 94),Z3205,Z3205⟩⟩,⟨⟨Z489,(R Z4811 u72 72),Z489,Z489⟩,⟨Z1305,Z5371,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4902 u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1503,Z5519,Z1503,Z1503⟩,⟨(R u49 Z2688 49),Z7018,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,Z5019,Z1089,Z1089⟩,⟨(R u92 Z1658 92),(R Z5768 u103 103),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨Z2997,(R Z7456 u94 94),Z2997,Z2997⟩⟩,⟨⟨Z247,(R Z4737 u72 72),Z247,Z247⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨(R u43 Z2223 43),(R Z6597 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3258 u111 111),(R Z7774 u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4829 u72 72) u100 100),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1335 92),(R Z5422 u100 100),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u113 Z2517 113),Z6900,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩,⟨⟨Z923,Z4937,Z923,Z923⟩,⟨Z1526,(R (R Z5569 u103 103) u124 124),Z1526,Z1526⟩,⟨(R u120 Z2762 120),Z7082,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5046,Z1106,Z1106⟩,⟨(R Z1781 u100 100),(R (R Z5835 u102 102) u124 124),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z3073,Z7510,Z3073,Z3073⟩⟩,⟨⟨Z321,(R Z4772 u72 72),Z321,Z321⟩,⟨Z1201,Z5301,Z1201,Z1201⟩,⟨(R u43 Z2251 43),Z6729,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨Z618,(R Z4849 u72 72),Z618,Z618⟩,⟨(R u92 Z1388 92),Z5454,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2552 113),Z6941,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨Z981,Z4955,Z981,Z981⟩,⟨Z1576,Z5615,Z1576,Z1576⟩,⟨(R u120 Z2822 120),Z7145,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,(R Z5213 u100 100),Z1133,Z1133⟩,⟨(R Z1964 u40 40),(R Z6134 u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u109 Z3147 109),Z7577,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z365,(R (R Z4790 u72 72) u100 100),Z365,Z365⟩,⟨(R u120 Z1234 120),(R Z5331 u100 100),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 Z2323 109),Z6790,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3392⟩,⟨⟨(R u16 Z732 16),(R (R Z4870 u72 72) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1451 92),(R (R Z5485 u102 102) u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3682⟩,⟨⟨Z1008,(R Z4976 u124 124),Z1008,Z1008⟩,⟨Z1592,(R Z5665 u103 103),Z1592,Z1592⟩,⟨(R u120 (R u104 Z2885 104) 120),(R Z7257 u94 94),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5003 u100 100),Z1044,Z1044⟩,⟨Z1617,(R Z5750 u124 124),Z1617,Z1617⟩,⟨Z2966,Z7422,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4596 u100 100) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,Z5245,Z1161,Z1161⟩,⟨Z2179,Z6438,Z2179,Z2179⟩,⟨(R Z3209 u94 94),Z7663,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z505,(R Z4815 u72 72),Z505,Z505⟩,⟨Z1313,(R Z5375 u103 103),Z1313,Z1313⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z6855 u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4923,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,Z5532,Z1510,Z1510⟩,⟨(R u49 Z2700 49),Z7029,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4220 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,(R Z5027 u100 100),Z1094,Z1094⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5776 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u43 Z3005 43),Z7461,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4741 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨(R u107 Z2228 107),Z6646,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3263 u111 111),(R Z7787 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4835 u72 72) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1347 92),(R Z5428 u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2522,Z6905,Z2522,Z2522⟩,Z3572⟩,⟨⟨Z930,Z4941,Z930,Z930⟩,⟨(R u14 Z1531 14),Z5596,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u120 Z2773 120),Z7095,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5193,Z1110,Z1110⟩,⟨Z1840,(R Z5994 u94 94),Z1840,Z1840⟩,⟨(R Z3077 u28 28),(R Z7535 u94 94),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4776 u72 72) u102 102),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1207,Z5312,Z1207,Z1207⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6740,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),(R Z4853 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1394 92),(R Z5465 u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2556 113),Z6945,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩,⟨⟨Z986,(R Z4959 u103 103),Z986,Z986⟩,⟨Z1580,(R Z5636 u103 103),Z1580,Z1580⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7193 u94 94),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z3882⟩⟩,⟨⟨⟨Z147,(R Z4524 u102 102),Z147,Z147⟩,⟨(R Z1143 u94 94),(R Z5219 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2017 u40 40),(R Z6198 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3169,(R Z7598 u94 94),Z3169,Z3169⟩⟩,⟨⟨Z406,(R Z4797 u72 72),Z406,Z406⟩,⟨(R u120 Z1242 120),Z5341,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2327 109),Z6798,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3433⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4877 u72 72) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5492 u103 103),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2626,(R Z6983 u94 94),Z2626,Z2626⟩,Z3707⟩,⟨⟨Z1021,Z4980,Z1021,Z1021⟩,⟨Z1601,Z5671,Z1601,Z1601⟩,⟨Z2916,(R Z7264 u94 94),Z2916,Z2916⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z5009 u124 124),Z1070,Z1070⟩,⟨Z1624,(R (R Z5758 u100 100) u124 124),Z1624,Z1624⟩,⟨Z2989,Z7429,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4664 u103 103) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z5252,Z1168,Z1168⟩,⟨Z2205,(R Z6498 u94 94),Z2205,Z2205⟩,⟨Z3232,Z7687,Z3232,Z3232⟩⟩,⟨⟨Z509,(R (R Z4819 u72 72) u103 103),Z509,Z509⟩,⟨Z1317,Z5381,Z1317,Z1317⟩,⟨(R u113 Z2508 113),Z6879,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z894,Z4927,Z894,Z894⟩,⟨(R Z1516 u94 94),Z5541,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2719 113),Z7036,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4244 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,(R Z5034 u102 102),Z1098,Z1098⟩,⟨Z1742,(R Z5787 u124 124),Z1742,Z1742⟩,⟨(R u43 Z3019 43),Z7480,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4745 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1191,(R Z5279 u100 100),Z1191,Z1191⟩,⟨(R u107 Z2234 107),Z6716,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3271,(R Z7792 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z565,(R Z4839 u72 72),Z565,Z565⟩,⟨(R Z1358 u94 94),(R Z5434 u100 100),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u49 Z2528 49),Z6913,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩,⟨⟨Z934,(R Z4945 u103 103),Z934,Z934⟩,⟨(R u14 Z1535 14),(R Z5605 u124 124),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2787,Z7115,Z2787,Z2787⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨(R Z1858 u40 40),Z6054,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u45 Z3115 45),Z7545,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4782 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1215,Z5317,Z1215,Z1215⟩,⟨(R u45 Z2307 45),(R Z6755 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3325⟩,⟨⟨(R u109 Z664 109),(R (R Z4859 u72 72) u100 100),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1412,Z5471,Z1412,Z1412⟩,⟨(R u49 Z2576 49),(R Z6962 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨Z992,Z4965,Z992,Z992⟩,⟨Z1584,(R Z5651 u124 124),Z1584,Z1584⟩,⟨(R u120 (R u104 Z2874 104) 120),Z7215,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z3886⟩⟩,⟨⟨⟨Z161,Z4548,Z161,Z161⟩,⟨(R Z1147 u94 94),Z5223,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2022,Z6227,Z2022,Z2022⟩,⟨Z3179,(R Z7603 u94 94),Z3179,Z3179⟩⟩,⟨⟨Z469,(R Z4801 u72 72),Z469,Z469⟩,⟨Z1255,(R Z5349 u124 124),Z1255,Z1255⟩,⟨(R u45 Z2335 45),Z6806,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z4883 u72 72) u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R Z2650 u56 56),(R Z7004 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3713⟩,⟨⟨Z1025,(R Z4984 u103 103),Z1025,Z1025⟩,⟨Z1605,(R Z5705 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2934 113),Z7277,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4038 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z5013 u102 102),Z1077,Z1077⟩,⟨(R u16 Z1639 16),(R Z5762 u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2993 u124 124),(R Z7435 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1178,Z5258,Z1178,Z1178⟩,⟨(R u43 Z2213 43),(R Z6586 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3237,(R Z7703 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z522 43),(R Z4825 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,(R (R Z5394 u102 102) u124 124),Z1327,Z1327⟩,⟨(R u113 Z2512 113),Z6889,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3534⟩,⟨⟨Z907,Z4931,Z907,Z907⟩,⟨(R u14 Z1522 14),Z5545,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨Z2734,Z7070,Z2734,Z2734⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z5040 u103 103),Z1102,Z1102⟩,⟨Z1756,(R (R Z5817 u102 102) u103 103),Z1756,Z1756⟩,⟨(R u107 Z3044 107),(R Z7492 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z308,(R Z4768 u72 72),Z308,Z308⟩,⟨Z1196,(R Z5292 u103 103),Z1196,Z1196⟩,⟨(R u43 Z2244 43),Z6723,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3294,Z7813,Z3294,Z3294⟩⟩,⟨⟨(R u92 Z599 92),(R Z4843 u72 72),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1383 u28 28),Z5443,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2532 49),Z6935,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3608⟩,⟨⟨Z959,Z4951,Z959,Z959⟩,⟨Z1572,(R Z5609 u102 102),Z1572,Z1572⟩,⟨(R u120 Z2815 120),(R Z7140 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4444 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,Z5209,Z1124,Z1124⟩,⟨(R u45 Z1892 45),Z6086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u109 Z3139 109),Z7571,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4786 u72 72),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1224 u56 56),Z5326,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 Z2312 45),Z6781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z4865 u72 72) u124 124),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1444 92),(R Z5475 u100 100),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩,⟨⟨Z999,(R Z4970 u100 100),Z999,Z999⟩,⟨Z1588,Z5661,Z1588,Z1588⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7236,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨Z181,(R Z4560 u102 102),Z181,Z181⟩,⟨Z1151,(R Z5232 u124 124),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6350,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3186,Z7641,Z3186,Z3186⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4805 u72 72) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1293,(R Z5360 u124 124),Z1293,Z1293⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6821,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3465⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4891 u72 72) u124 124),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1477,Z5510,Z1477,Z1477⟩,⟨(R u120 Z2667 120),(R Z7008 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3719⟩,⟨⟨(R u92 Z1029 92),Z4990,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1609,(R Z5710 u103 103),Z1609,Z1609⟩,⟨Z2947,(R Z7402 u94 94),Z2947,Z2947⟩,(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1035 92),Z5000,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1614,(R Z5723 u100 100),Z1614,Z1614⟩,⟨Z2959,Z7412,Z2959,Z2959⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z4584,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1158,Z5237,Z1158,Z1158⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨(R Z3206 u94 94),(R Z7657 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z499,(R Z4812 u72 72),Z499,Z499⟩,⟨Z1306,Z5372,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6851 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1506,Z5520,Z1506,Z1506⟩,⟨(R u49 Z2693 49),Z7020,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1090,Z5020,Z1090,Z1090⟩,⟨(R u92 Z1669 92),(R (R Z5771 u103 103) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2998 u124 124),(R Z7457 u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4738 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1184,(R Z5268 u100 100),Z1184,Z1184⟩,⟨(R u43 Z2224 43),(R Z6598 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3260 u111 111),(R Z7778 u94 94),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4830 u72 72) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1336 92),(R Z5423 u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u113 Z2518 113),Z6902,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3566⟩,⟨⟨Z926,Z4938,Z926,Z926⟩,⟨(R u14 Z1527 14),(R Z5570 u103 103),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u120 Z2764 120),Z7083,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5054 u124 124),Z1107,Z1107⟩,⟨(R Z1782 u102 102),(R Z5872 u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z3074 u28 28),Z7511,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z340,(R Z4773 u72 72),Z340,Z340⟩,⟨Z1203,Z5302,Z1203,Z1203⟩,⟨(R u43 Z2252 43),Z6730,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4850 u72 72) u100 100),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1390 92),(R Z5461 u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u113 Z2553 113),Z6942,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨Z983,Z4956,Z983,Z983⟩,⟨Z1577,Z5616,Z1577,Z1577⟩,⟨Z2828,Z7150,Z2828,Z2828⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4516,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R Z5214 u102 102),Z1134,Z1134⟩,⟨(R Z1965 u40 40),Z6165,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u109 Z3150 109),(R Z7579 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4791 u72 72) u102 102),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u120 Z1236 120),(R Z5337 u124 124),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2324 109),Z6793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3417⟩,⟨⟨Z750,(R (R (R Z4873 u72 72) u100 100) u124 124),Z750,Z750⟩,⟨(R u92 Z1453 92),(R Z5486 u102 102),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u113 Z2614 113),Z6978,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3683⟩,⟨⟨Z1016,Z4977,Z1016,Z1016⟩,⟨Z1593,Z5666,Z1593,Z1593⟩,⟨(R u120 (R u104 Z2886 104) 120),(R Z7258 u94 94),(R u120 (R u104 Z2886 104) 120),(R u120 (R u104 Z2886 104) 120)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5004 u102 102),Z1064,Z1064⟩,⟨Z1618,(R (R Z5753 u100 100) u102 102),Z1618,Z1618⟩,⟨Z2971,(R Z7425 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z201 1),(R Z4616 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1163,Z5246,Z1163,Z1163⟩,⟨Z2202,Z6442,Z2202,Z2202⟩,⟨(R Z3210 u94 94),Z7669,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4816 u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1314,Z5376,Z1314,Z1314⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1513 u94 94),(R Z5533 u100 100),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2708 113),Z7031,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4224 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5028 u100 100),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5777,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u43 Z3009 43),Z7463,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4742 u72 72) u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1188,(R Z5274 u124 124),Z1188,Z1188⟩,⟨(R u107 Z2229 107),Z6694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3264,(R Z7789 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u107 Z556 107),(R Z4836 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1348 92),Z5429,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u49 Z2524 49),(R Z6908 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3574⟩,⟨⟨Z931,Z4942,Z931,Z931⟩,⟨Z1532,Z5598,Z1532,Z1532⟩,⟨(R u120 Z2775 120),(R Z7098 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3860⟩⟩,⟨⟨⟨Z87,Z4379,Z87,Z87⟩,⟨Z1111,Z5195,Z1111,Z1111⟩,⟨Z1841,Z6034,Z1841,Z1841⟩,⟨(R Z3078 u28 28),(R Z7537 u94 94),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4777 u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1209,Z5314,Z1209,Z1209⟩,⟨(R u45 Z2297 45),Z6744,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨(R u109 Z659 109),(R (R Z4856 u72 72) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1395 92),(R Z5466 u103 103),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2557 113),(R Z6950 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3652⟩,⟨⟨Z988,Z4960,Z988,Z988⟩,⟨Z1581,Z5641,Z1581,Z1581⟩,⟨(R u120 Z2871 120),Z7195,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3883⟩⟩,⟨⟨⟨Z158,(R Z4528 u103 103),Z158,Z158⟩,⟨Z1144,Z5220,Z1144,Z1144⟩,⟨(R Z2018 u40 40),Z6218,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3171,(R Z7600 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R u1 Z414 1),(R Z4798 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1245 120),Z5342,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6801,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3439⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z4880 u72 72) u102 102) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5493 u103 103),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨Z2628,Z6987,Z2628,Z2628⟩,Z3708⟩,⟨⟨Z1022,Z4981,Z1022,Z1022⟩,⟨Z1602,(R Z5681 u102 102),Z1602,Z1602⟩,⟨(R u113 Z2921 113),Z7265,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1071,Z5010,Z1071,Z1071⟩,⟨Z1625,(R Z5759 u100 100),Z1625,Z1625⟩,⟨Z2990,Z7430,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z225 65),(R Z4668 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1175,(R Z5255 u124 124),Z1175,Z1175⟩,⟨Z2206,Z6506,Z2206,Z2206⟩,⟨Z3234,(R Z7697 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R Z510 u78 78),(R Z4820 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1324,(R (R Z5382 u100 100) u102 102),Z1324,Z1324⟩,⟨(R u113 Z2509 113),Z6880,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨Z904,(R Z4928 u100 100),Z904,Z904⟩,⟨(R Z1517 u94 94),(R Z5542 u100 100),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2720 113),(R Z7044 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,(R Z5035 u102 102),Z1099,Z1099⟩,⟨Z1746,Z5788,Z1746,Z1746⟩,⟨(R u107 Z3037 107),Z7483,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4748 u72 72) u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1192,(R Z5284 u100 100),Z1192,Z1192⟩,⟨(R u107 Z2240 107),Z6718,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3277,(R Z7793 u94 94),Z3277,Z3277⟩⟩,⟨⟨Z567,(R (R Z4840 u72 72) u100 100),Z567,Z567⟩,⟨Z1360,Z5437,Z1360,Z1360⟩,⟨(R u49 Z2529 49),Z6916,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩,⟨⟨Z936,Z4946,Z936,Z936⟩,⟨(R u14 Z1536 14),Z5606,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2801,Z7117,Z2801,Z2801⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4426,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,(R Z5199 u100 100),Z1115,Z1115⟩,⟨(R Z1859 u40 40),(R Z6065 u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u45 Z3121 45),Z7558,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z354,(R Z4783 u72 72),Z354,Z354⟩,⟨Z1218,Z5321,Z1218,Z1218⟩,⟨(R u45 Z2308 45),Z6759,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3326⟩,⟨⟨(R u14 Z677 14),(R (R Z4860 u72 72) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u92 Z1440 92),Z5472,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2579 49),Z6963,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3671⟩,⟨⟨Z993,Z4966,Z993,Z993⟩,⟨Z1585,Z5652,Z1585,Z1585⟩,⟨(R u120 Z2875 120),(R Z7218 u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R Z3973 u72 72)⟩⟩,⟨⟨⟨Z162,Z4552,Z162,Z162⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6298,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3181,(R Z7604 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u14 Z471 14),(R Z4802 u72 72),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1258,Z5350,Z1258,Z1258⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6809 u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3458⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (R Z4886 u72 72) u103 103) u124 124),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1467,(R Z5506 u124 124),Z1467,Z1467⟩,⟨(R Z2651 u56 56),(R Z7005 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3715⟩,⟨⟨(R u92 Z1026 92),Z4985,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R u113 Z2937 113),Z7291,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4039 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5014 u103 103),Z1082,Z1082⟩,⟨(R u16 Z1641 16),(R (R Z5765 u102 102) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2994 u124 124),Z7442,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4734 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1179,Z5262,Z1179,Z1179⟩,⟨(R u43 Z2214 43),(R Z6593 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3239,Z7708,Z3239,Z3239⟩⟩,⟨⟨(R u43 Z528 43),(R Z4826 u72 72),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1329 u28 28),(R Z5405 u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u113 Z2513 113),(R Z6892 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩,⟨⟨Z920,(R Z4934 u124 124),Z920,Z920⟩,⟨Z1523,(R Z5548 u124 124),Z1523,Z1523⟩,⟨Z2754,(R Z7073 u94 94),Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4262,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5041 u103 103),Z1103,Z1103⟩,⟨(R (R Z1778 u100 100) u102 102),(R (R Z5825 u102 102) u124 124),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u107 Z3045 107),(R Z7503 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z309,(R Z4769 u72 72),Z309,Z309⟩,⟨Z1197,(R (R Z5295 u103 103) u124 124),Z1197,Z1197⟩,⟨(R u43 Z2245 43),Z6726,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7831,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4846 u72 72) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1384 u28 28),(R Z5451 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2549 113),(R Z6937 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨Z967,Z4952,Z967,Z967⟩,⟨Z1573,(R Z5610 u103 103),Z1573,Z1573⟩,⟨(R u120 Z2817 120),(R Z7141 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨(R (R Z1939 u102 102) u103 103),Z6094,(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R u109 Z3141 109),Z7573,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z359,(R Z4787 u72 72),Z359,Z359⟩,⟨(R Z1226 u56 56),Z5328,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2314 109),(R Z6784 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R u14 Z688 14),(R Z4866 u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 Z1445 92),(R (R Z5478 u100 100) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3677⟩,⟨⟨Z1001,(R Z4971 u102 102),Z1001,Z1001⟩,⟨Z1589,Z5662,Z1589,Z1589⟩,⟨(R u120 (R u104 Z2882 104) 120),Z7237,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩,(R Z3997 u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4564 u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1152,Z5233,Z1152,Z1152⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6402,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3189,(R Z7652 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z479,(R (R Z4806 u72 72) u103 103),Z479,Z479⟩,⟨Z1301,Z5361,Z1301,Z1301⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6824,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3467⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4892 u72 72),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1489,Z5511,Z1489,Z1489⟩,⟨(R (R Z2678 u100 100) u124 124),Z7012,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3722⟩,⟨⟨(R u92 Z1030 92),Z4992,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1610,Z5711,Z1610,Z1610⟩,⟨Z2950,Z7403,Z2950,Z2950⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨Z1615,(R Z5730 u102 102),Z1615,Z1615⟩,⟨Z2962,(R Z7414 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4586,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1159,Z5241,Z1159,Z1159⟩,⟨Z2177,Z6430,Z2177,Z2177⟩,⟨(R Z3207 u94 94),(R Z7658 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z500,(R Z4813 u72 72),Z500,Z500⟩,⟨Z1307,(R Z5373 u100 100),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6852 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4921,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R u49 Z2694 49),Z7021,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4212,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R Z5023 u100 100),Z1091,Z1091⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5772 u103 103),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2999,(R Z7459 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z262 14),(R Z4739 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1185,(R Z5269 u102 102),Z1185,Z1185⟩,⟨(R u43 Z2225 43),Z6626,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u111 111),(R Z7780 u94 94),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4831 u72 72) u103 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1337 92),(R Z5424 u103 103),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u113 Z2519 113),Z6903,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3569⟩,⟨⟨Z927,Z4939,Z927,Z927⟩,⟨Z1528,Z5587,Z1528,Z1528⟩,⟨Z2769,(R Z7086 u94 94),Z2769,Z2769⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5055 u124 124),Z1108,Z1108⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z3075 u28 28),Z7520,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z343,(R Z4774 u72 72),Z343,Z343⟩,⟨Z1204,(R Z5310 u124 124),Z1204,Z1204⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6736,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u112 Z3306 112)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4851 u72 72) u102 102),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1391 92),Z5462,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2554 113),Z6943,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨Z984,(R Z4957 u100 100),Z984,Z984⟩,⟨Z1578,(R Z5623 u100 100),Z1578,Z1578⟩,⟨Z2831,Z7172,Z2831,Z2831⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4518 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5215 u103 103),Z1140,Z1140⟩,⟨(R Z1967 u40 40),Z6182,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u109 Z3151 109),Z7584,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4793 u72 72),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1238,Z5339,Z1238,Z1238⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3418⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4874 u72 72) u100 100),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1456 92),(R Z5487 u102 102),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u113 Z2616 113),Z6980,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩,⟨⟨(R u92 Z1017 92),Z4978,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1599,(R Z5669 u124 124),Z1599,Z1599⟩,⟨(R u120 Z2888 120),(R Z7261 u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,(R Z5005 u103 103),Z1065,Z1065⟩,⟨Z1620,(R (R Z5754 u100 100) u103 103),Z1620,Z1620⟩,⟨Z2978,Z7426,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z206 1),(R Z4628 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3211,Z7672,Z3211,Z3211⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4817 u72 72) u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1315,(R Z5379 u124 124),Z1315,Z1315⟩,⟨(R u113 Z2506 113),Z6874,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4925,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1514 u94 94),(R Z5534 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2714 113),Z7032,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4228 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R Z5030 u102 102),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5778,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u43 Z3015 43),Z7464,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4743 u72 72) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1189,Z5275,Z1189,Z1189⟩,⟨(R u107 Z2230 107),Z6713,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3265,(R Z7790 u94 94),Z3265,Z3265⟩⟩,⟨⟨(R u107 Z557 107),(R Z4837 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1349 92),Z5432,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u49 Z2525 49),Z6910,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨Z932,(R Z4943 u100 100),Z932,Z932⟩,⟨(R u14 Z1533 14),(R Z5599 u100 100),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨Z2778,(R Z7109 u94 94),Z2778,Z2778⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4396 u103 103),Z88,Z88⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨Z1847,Z6042,Z1847,Z1847⟩,⟨Z3105,(R Z7538 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4778 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1212,Z5315,Z1212,Z1212⟩,⟨(R u45 Z2300 45),Z6746,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3321⟩,⟨⟨(R u109 Z660 109),(R Z4857 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1403,Z5467,Z1403,Z1403⟩,⟨(R u113 Z2558 113),Z6959,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3653⟩,⟨⟨Z989,(R Z4963 u124 124),Z989,Z989⟩,⟨Z1582,Z5642,Z1582,Z1582⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7200,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z3884⟩⟩,⟨⟨⟨Z159,Z4532,Z159,Z159⟩,⟨(R Z1145 u94 94),Z5221,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2020 u40 40),Z6225,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z3173,(R Z7601 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z440 65),(R Z4799 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1248 u72 72),(R Z5343 u100 100),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,Z6803,Z2329,Z2329⟩,Z3452⟩,⟨⟨(R Z776 u111 111),(R (R Z4881 u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5496 u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2636,(R Z7001 u94 94),Z2636,Z2636⟩,Z3710⟩,⟨⟨(R u92 Z1023 92),(R Z4982 u100 100),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1603,(R Z5685 u102 102),Z1603,Z1603⟩,⟨(R u113 Z2924 113),Z7270,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4016 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4112 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,Z5011,Z1072,Z1072⟩,⟨Z1627,(R Z5760 u100 100),Z1627,Z1627⟩,⟨Z2991,Z7432,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z226 65),(R Z4672 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1176,Z5256,Z1176,Z1176⟩,⟨(R u43 Z2210 43),(R Z6574 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3235,(R Z7701 u94 94),Z3235,Z3235⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4823 u72 72) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1325,(R Z5384 u100 100),Z1325,Z1325⟩,⟨(R u113 Z2510 113),Z6883,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩,⟨⟨Z905,(R Z4929 u102 102),Z905,Z905⟩,⟨Z1518,(R Z5543 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2725 113),Z7051,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4249,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R Z5036 u103 103),Z1100,Z1100⟩,⟨Z1754,(R (R Z5790 u100 100) u102 102),Z1754,Z1754⟩,⟨(R u107 Z3041 107),Z7484,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4749 u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1193,(R Z5286 u102 102),Z1193,Z1193⟩,⟨(R (R u107 Z2241 107) u111 111),Z6719,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u120 Z3292 120),(R Z7795 u94 94),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4841 u72 72) u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1381 u28 28),(R Z5440 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩,⟨⟨Z941,(R Z4949 u124 124),Z941,Z941⟩,⟨(R u14 Z1538 14),Z5607,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨Z2807,(R Z7119 u94 94),Z2807,Z2807⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1119,(R Z5205 u124 124),Z1119,Z1119⟩,⟨(R Z1862 u40 40),(R Z6066 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u109 Z3134 109),Z7566,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4784 u72 72),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1222,(R Z5324 u124 124),Z1222,Z1222⟩,⟨(R u45 Z2310 45),Z6763,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4861 u72 72) u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u92 Z1441 92),(R (R Z5473 u100 100) u102 102),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2588 49),Z6964,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩,⟨⟨Z995,Z4968,Z995,Z995⟩,⟨Z1586,Z5653,Z1586,Z1586⟩,⟨(R u120 (R u104 Z2876 104) 120),(R Z7229 u94 94),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩,(R Z3975 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4556 u100 100),Z164,Z164⟩,⟨Z1149,Z5225,Z1149,Z1149⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6302,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3182,Z7608,Z3182,Z3182⟩⟩,⟨⟨(R u14 Z472 14),(R Z4803 u72 72),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1281,Z5351,Z1281,Z1281⟩,⟨(R u45 Z2337 45),Z6810,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩,⟨⟨(R u16 Z782 16),(R (R Z4887 u72 72) u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1468,(R Z5507 u124 124),Z1468,Z1468⟩,⟨Z2652,(R Z7006 u94 94),Z2652,Z2652⟩,Z3716⟩,⟨⟨Z1027,(R Z4988 u124 124),Z1027,Z1027⟩,⟨Z1607,(R Z5708 u100 100),Z1607,Z1607⟩,⟨Z2942,Z7292,Z2942,Z2942⟩,(R (R Z4040 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z5015,Z1083,Z1083⟩,⟨(R Z1647 u28 28),(R Z5766 u102 102),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R Z2995 u124 124),(R Z7453 u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4735 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1180,(R Z5265 u124 124),Z1180,Z1180⟩,⟨(R u43 Z2216 43),(R Z6594 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3241,(R Z7769 u94 94),Z3241,Z3241⟩⟩,⟨⟨(R u43 Z531 43),(R Z4827 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1330 u28 28),(R Z5415 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u113 Z2514 113),Z6894,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3546⟩,⟨⟨Z921,Z4935,Z921,Z921⟩,⟨Z1524,Z5549,Z1524,Z1524⟩,⟨(R Z2756 u56 56),Z7074,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R Z5044 u124 124),Z1104,Z1104⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z5826 u102 102),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R Z3047 u124 124),Z7504,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z310,(R Z4770 u72 72),Z310,Z310⟩,⟨Z1198,(R Z5296 u103 103),Z1198,Z1198⟩,⟨(R u43 Z2246 43),Z6727,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u120 Z3299 120),Z7832,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4847 u72 72),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1385 u28 28),Z5452,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2550 113),Z6938,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩,⟨⟨Z969,Z4953,Z969,Z969⟩,⟨Z1574,Z5611,Z1574,Z1574⟩,⟨(R u120 Z2818 120),(R Z7142 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4484 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨(R u109 Z3143 109),Z7574,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4788 u72 72),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1229,Z5329,Z1229,Z1229⟩,⟨(R u109 Z2316 109),Z6785,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R u14 Z696 14),(R Z4867 u72 72),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 Z1447 92),(R Z5479 u100 100),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2605 113),(R Z6973 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3679⟩,⟨⟨Z1002,(R Z4972 u103 103),Z1002,Z1002⟩,⟨Z1590,(R Z5663 u100 100),Z1590,Z1590⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7239 u94 94),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4568,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6406,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3195,(R Z7653 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z483,(R Z4807 u72 72),Z483,Z483⟩,⟨Z1302,Z5362,Z1302,Z1302⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6828,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3488⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4893 u72 72),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨(R u49 Z2682 49),Z7014,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨Z1031,(R Z4994 u102 102),Z1031,Z1031⟩,⟨Z1611,(R Z5714 u124 124),Z1611,Z1611⟩,⟨Z2956,Z7406,Z2956,Z2956⟩,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24998 ok24998)
