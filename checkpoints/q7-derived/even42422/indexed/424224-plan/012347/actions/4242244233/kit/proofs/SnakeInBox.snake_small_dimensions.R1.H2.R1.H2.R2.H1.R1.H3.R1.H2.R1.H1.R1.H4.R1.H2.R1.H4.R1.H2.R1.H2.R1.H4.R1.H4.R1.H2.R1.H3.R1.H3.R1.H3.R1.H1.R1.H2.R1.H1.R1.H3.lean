import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28429 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217429) (lf 3589) (lf 3589)) (node (lf 61693611) (lf 24473267246) (lf 61693611) (lf 61693611)) (node (lf 5984586550283113484) (lf 64022540) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 34019333805)) (node (node (lf 40182409) (lf 39863832) (lf 40182409) (lf 40182409)) (node (lf 15719492117) (lf 33878505556) (lf 15719492117) (lf 15719492117)) (node (lf 32401363601) (lf 31181557796) (lf 32401363601) (lf 32401363601)) (lf 34557254377)) (node (node (lf 54600328) (lf 17481641819208) (lf 54600328) (lf 54600328)) (node (lf 96829) (lf 8458018995867712) (lf 96829) (lf 96829)) (node (lf 63069) (lf 67205180) (lf 63069) (lf 63069)) (lf 66976507)) (node (node (lf 15277104901262) (lf 8951006083193872) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840189336398889988) (lf 131295) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 17624996046952) (lf 26511909) (lf 26511909)) (lf 17695063007424))) (node (node (node (lf 99979) (lf 200035) (lf 99979) (lf 99979)) (node (lf 31859235493) (lf 28501387316) (lf 31859235493) (lf 31859235493)) (node (lf 10892381711) (lf 27954552846) (lf 10892381711) (lf 10892381711)) (lf 8882779749193900)) (node (node (lf 10346570253) (lf 51211318) (lf 10346570253) (lf 10346570253)) (node (lf 32932981413) (lf 7190002638284830) (lf 32932981413) (lf 32932981413)) (node (lf 32940337861) (lf 17617730436132) (lf 32940337861) (lf 32940337861)) (lf 65922739)) (node (node (lf 28635900563) (lf 5569595485728784) (lf 28635900563) (lf 28635900563)) (node (lf 17343127578796) (lf 8458432923343948) (lf 17343127578796) (lf 17343127578796)) (node (lf 108187) (lf 31998401616) (lf 108187) (lf 108187)) (lf 13378667731269692)) (node (node (lf 20003) (lf 34131213336) (lf 20003) (lf 20003)) (node (lf 20746823) (lf 12937530972168) (lf 20746823) (lf 20746823)) (lf 64869095) (lf 205077))) (node (node (node (lf 51712645) (lf 219505) (lf 51712645) (lf 51712645)) (node (lf 32123999911) (lf 26893914176) (lf 32123999911) (lf 32123999911)) (node (lf 8389164252632206) (lf 25540197396) (lf 8389164252632206) (lf 8389164252632206)) (lf 32409243343)) (node (node (lf 23526186631) (lf 83552) (lf 23526186631) (lf 23526186631)) (node (lf 50687669) (lf 8881051534403614) (lf 50687669) (lf 50687669)) (node (lf 111315) (lf 8175715893671974) (lf 111315) (lf 111315)) (lf 34021435061)) (node (node (lf 40185479) (lf 33860679696) (lf 40185479) (lf 40185479)) (node (lf 25954184863) (lf 114188) (lf 25954184863) (lf 25954184863)) (node (lf 49759) (lf 8599304362041394) (lf 49759) (lf 49759)) (lf 34021423805)) (node (node (lf 24338844293) (lf 8458288505067544) (lf 24338844293) (lf 24338844293)) (node (lf 14112033289) (lf 67178504) (lf 14112033289) (lf 14112033289)) (lf 61198025) (lf 197939))) (node (node (node (lf 6977933276680327) (lf 215421) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 48065203) (lf 34143796296) (lf 48065203) (lf 48065203)) (node (lf 15192072781) (lf 17618531551252) (lf 15192072781) (lf 15192072781)) (lf 8953285932850350)) (node (node (lf 74257) (lf 17339227109406) (lf 74257) (lf 74257)) (node (lf 49637019) (lf 7262023603230772) (lf 49637019) (lf 49637019)) (node (lf 25473621) (lf 25279625266) (lf 25473621) (lf 25473621)) (lf 66973427)) (node (node (lf 56963733) (lf 7050087903559696) (lf 56963733) (lf 56963733)) (node (lf 98881) (lf 16247770109988) (lf 98881) (lf 98881)) (node (lf 118467) (lf 8389848737566780) (lf 118467) (lf 118467)) (lf 34560929471)) (node (node (lf 119463) (lf 33864349726) (lf 119463) (lf 119463)) (node (lf 8177645701662856) (lf 12941289080844) (lf 8177645701662856) (lf 8177645701662856)) (lf 61707947) (lf 204101)))) (node (node (node (node (lf 4650039322884967428) (lf 217431) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6051088909) (lf 27694505006) (lf 6051088909) (lf 6051088909)) (node (lf 31863445189) (lf 15968178829324) (lf 31863445189) (lf 31863445189)) (lf 32408717997)) (node (node (lf 3938827) (lf 17343520503832) (lf 3938827) (lf 3938827)) (node (lf 47539861) (lf 66123872) (lf 47539861) (lf 47539861)) (node (lf 16520780026000) (lf 67192868) (lf 16520780026000) (lf 16520780026000)) (lf 17624595028200)) (node (node (lf 47000211) (lf 17344739735628) (lf 47000211) (lf 47000211)) (node (lf 16793233965) (lf 14182007217216) (lf 16793233965) (lf 16793233965)) (node (lf 63051) (lf 31725246526) (lf 63051) (lf 63051)) (lf 66975475)) (node (node (lf 7824008685366414) (lf 23393754136) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 27567426181) (lf 15350799304764) (lf 27567426181) (lf 27567426181)) (lf 64346853) (lf 204035))) (node (node (node (lf 68101) (lf 201065) (lf 68101) (lf 68101)) (node (lf 31724755626) (lf 33870116916) (lf 31724755626) (lf 31724755626)) (node (lf 6020685853485732878) (lf 67181582) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 15195756079)) (node (node (lf 9434640309031940) (lf 51216448) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8470160935) (lf 7261196016713758) (lf 8470160935) (lf 8470160935)) (node (lf 32941386389) (lf 8319476771639332) (lf 32941386389) (lf 32941386389)) (lf 16271074901)) (node (node (lf 12389946041476) (lf 23123220496) (lf 12389946041476) (lf 12389946041476)) (node (lf 17062723127) (lf 28485664852) (lf 17062723127) (lf 17062723127)) (node (lf 8811378329097370) (lf 32004693096) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560407229)) (node (node (lf 85667) (lf 10878103600152) (lf 85667) (lf 85667)) (node (lf 54366919) (lf 8314800089090056) (lf 54366919) (lf 54366919)) (lf 62770855) (lf 198949))) (node (node (node (lf 13491068014725) (lf 211321) (lf 13491068014725) (lf 13491068014725)) (node (lf 32128196263) (lf 50380864) (lf 32128196263) (lf 32128196263)) (node (lf 10892384841) (lf 31982672916) (lf 10892384841) (lf 10892384841)) (lf 32409231023)) (node (node (lf 27829019279) (lf 63014512) (lf 27829019279) (lf 27829019279)) (node (lf 50687641) (lf 12392622745644) (lf 50687641) (lf 50687641)) (node (lf 111255) (lf 25277528106) (lf 111255) (lf 111255)) (lf 17350255036628)) (node (node (lf 41758343) (lf 7047751441333264) (lf 41758343) (lf 41758343)) (node (lf 34276212383) (lf 28371355660) (lf 34276212383) (lf 34276212383)) (node (lf 114383) (lf 17624176581682) (lf 114383) (lf 114383)) (lf 9024618900863164)) (node (node (lf 13838868007) (lf 23126890526) (lf 13838868007) (lf 13838868007)) (node (lf 31327621831) (lf 7331286930716680) (lf 31327621831) (lf 31327621831)) (lf 16524007557320) (lf 219447))) (node (node (node (lf 9293625259201030) (lf 213375) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 63794867) (lf 53538892) (lf 63794867) (lf 63794867)) (node (lf 13040390673) (lf 8601224480872468) (lf 13040390673) (lf 13040390673)) (lf 15195755089)) (node (node (lf 4464137) (lf 12531121548340) (lf 4464137) (lf 4464137)) (node (lf 50161323) (lf 7050093003833398) (lf 50161323) (lf 50161323)) (node (lf 25473609) (lf 31185227826) (lf 25473609) (lf 25473609)) (lf 64868023)) (node (node (lf 8140299) (lf 8457462797598736) (lf 8140299) (lf 8140299)) (node (lf 67470015) (lf 58545194) (lf 67470015) (lf 67470015)) (node (lf 124611) (lf 17618542561342) (lf 124611) (lf 124611)) (lf 9024756340350174)) (node (node (lf 119433) (lf 24472742956) (lf 119433) (lf 119433)) (node (lf 61709003) (lf 44585996) (lf 61709003) (lf 61709003)) (lf 16805844557) (lf 206151)))) (node (node (node (node (lf 83589) (lf 211297) (lf 83589) (lf 83589)) (node (lf 14641550861) (lf 45674542) (lf 14641550861) (lf 14641550861)) (node (lf 31867640517) (lf 34420609036) (lf 31867640517) (lf 31867640517)) (lf 34019330765)) (node (node (lf 40705675) (lf 51199006) (lf 40705675) (lf 40705675)) (node (lf 32930883221) (lf 34154282096) (lf 32930883221) (lf 32930883221)) (node (lf 108227) (lf 8597240898675748) (lf 108227) (lf 108227)) (lf 17624594501840)) (node (node (lf 76309) (lf 17483244043348) (lf 76309) (lf 76309)) (node (lf 50690733) (lf 8953348987871296) (lf 50690733) (lf 50690733)) (node (lf 113355) (lf 27968708676) (lf 113355) (lf 113355)) (lf 128747)) (node (node (lf 17055249) (lf 26883428376) (lf 17055249) (lf 17055249)) (node (lf 28642216581) (lf 34418293822) (lf 28642216581) (lf 28642216581)) (lf 64342693) (lf 220075))) (node (node (node (lf 5511685) (lf 207213) (lf 5511685) (lf 5511685)) (node (lf 8468059687) (lf 27428165686) (lf 8468059687) (lf 8468059687)) (node (lf 28105873039) (lf 7329639273875476) (lf 28105873039) (lf 28105873039)) (lf 15195741743)) (node (node (lf 10611335695) (lf 53577292) (lf 10611335695) (lf 10611335695)) (node (lf 50163379) (lf 13765126950942) (lf 50163379) (lf 50163379)) (node (lf 8600134121530516) (lf 22860551206) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271067733)) (node (node (lf 14592728181380) (lf 25807585296) (lf 14592728181380) (lf 14592728181380)) (node (lf 8470158879) (lf 28355598344) (lf 8470158879) (lf 8470158879)) (node (lf 32817757) (lf 32811051116) (lf 32817757) (lf 32817757)) (lf 34560404205)) (node (node (lf 10280715588487714) (lf 7190139271932952) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 54365831) (lf 25268615176) (lf 54365831) (lf 54365831)) (lf 119401) (lf 208165))) (node (node (node (lf 18619911) (lf 217465) (lf 18619911) (lf 18619911)) (node (lf 16380782793894) (lf 34141699136) (lf 16380782793894) (lf 16380782793894)) (node (lf 13040393801) (lf 7330601346556948) (lf 13040393801) (lf 13040393801)) (lf 34288291503)) (node (node (lf 27824823943) (lf 66160252) (lf 27824823943) (lf 27824823943)) (node (lf 92825) (lf 13217524908078) (lf 92825) (lf 92825)) (node (lf 114375) (lf 31183130666) (lf 114375) (lf 114375)) (lf 8883330578753716)) (node (node (lf 78361) (lf 8455126335372304) (lf 78361) (lf 78361)) (node (lf 50159263) (lf 67223052) (lf 50159263) (lf 50159263)) (node (lf 6381115388755739682) (lf 7331843665856572) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 130687)) (node (node (lf 45960839) (lf 25811255326) (lf 45960839) (lf 45960839)) (node (lf 31325522569) (lf 17617454659592) (lf 31325522569) (lf 31325522569)) (lf 62773995) (lf 211265))) (node (node (node (lf 40178311) (lf 42803216) (lf 40178311) (lf 40178311)) (node (lf 8201201189) (lf 54050894) (lf 8201201189) (lf 8201201189)) (node (lf 32401366733) (lf 22860026916) (lf 32401366733) (lf 32401366733)) (lf 25303962931280)) (node (node (lf 21242381) (lf 17341778556982) (lf 21242381) (lf 21242381)) (node (lf 47011483) (lf 7191380249055286) (lf 47011483) (lf 47011483)) (node (lf 23368217) (lf 67200050) (lf 23368217) (lf 23368217)) (lf 25854794590296)) (node (node (lf 79507) (lf 8458012553416720) (lf 79507) (lf 79507)) (node (lf 36419) (lf 51422788) (lf 36419) (lf 36419)) (node (lf 117349) (lf 17623375990852) (lf 117349) (lf 117349)) (lf 8989227831901374)) (node (node (lf 10488109895271434) (lf 27693980716) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 105037) (lf 46687244) (lf 105037) (lf 105037)) (lf 15195216429) (lf 216393)))) (node (node (node (node (lf 83591) (lf 218465) (lf 83591) (lf 83591)) (node (lf 14645746189) (lf 25817022516) (lf 14645746189) (lf 14645746189)) (node (lf 16247379040970) (lf 23928005646) (lf 16247379040970) (lf 16247379040970)) (lf 8882986311862476)) (node (node (lf 53302923) (lf 51207214) (lf 53302923) (lf 53302923)) (node (lf 47532693) (lf 6415534129699870) (lf 47532693) (lf 47532693)) (node (lf 15725791765) (lf 8316453114640420) (lf 15725791765) (lf 15725791765)) (lf 64875251)) (node (node (lf 4974933052512019460) (lf 33874049144) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 66419373) (lf 14183080959048) (lf 66419373) (lf 66419373)) (node (lf 128735) (lf 32800565316) (lf 128735) (lf 128735)) (lf 16807934525)) (node (node (lf 25440785) (lf 39895064) (lf 25440785) (lf 25440785)) (node (lf 8036082504795268) (lf 34422242926) (lf 8036082504795268) (lf 8036082504795268)) (lf 27577895) (lf 199949))) (node (node (node (lf 18098693) (lf 213361) (lf 18098693) (lf 18098693)) (node (lf 14910508559) (lf 32260022326) (lf 14910508559) (lf 14910508559)) (node (lf 32132404879) (lf 22855832596) (lf 32132404879) (lf 32132404879)) (lf 34288819947)) (node (node (lf 21378702987) (lf 54101582) (lf 21378702987) (lf 21378702987)) (node (lf 50163367) (lf 14177443814430) (lf 50163367) (lf 50163367)) (node (lf 61017) (lf 32792700966) (lf 61017) (lf 61017)) (lf 6705586425683814452)) (node (node (lf 14433815) (lf 28491950096) (lf 14433815) (lf 14433815)) (node (lf 50691767) (lf 34415120392) (lf 50691767) (lf 50691767)) (node (lf 58043085) (lf 67233908) (lf 58043085) (lf 58043085)) (lf 34560400061)) (node (node (lf 47536805) (lf 7261195211407384) (lf 47536805) (lf 47536805)) (node (lf 10890808901) (lf 31174217736) (lf 10890808901) (lf 10890808901)) (lf 12674084653025352) (lf 208167))) (node (node (node (lf 43851399) (lf 201607) (lf 43851399) (lf 43851399)) (node (lf 91699) (lf 52478024) (lf 91699) (lf 91699)) (node (lf 15187877393) (lf 8597925945964564) (lf 15187877393) (lf 15187877393)) (lf 8953355324476590)) (node (node (lf 7259957204161670) (lf 14044987168798) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50166443) (lf 8456780434664500) (lf 50166443) (lf 50166443)) (node (lf 102039) (lf 67195946) (lf 102039) (lf 102039)) (lf 33354359)) (node (node (lf 9857674860046344) (lf 8948807059921936) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 34275684015) (lf 34418272276) (lf 34275684015) (lf 34275684015)) (node (lf 117443) (lf 17618542037052) (lf 117443) (lf 117443)) (lf 13449173378055230)) (node (node (lf 8104935922943110) (lf 28495620126) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 7614145052117128) (lf 38807564) (lf 7614145052117128) (lf 7614145052117128)) (lf 65920747) (lf 220481))) (node (node (node (lf 27015844485) (lf 14044983498768) (lf 27015844485) (lf 27015844485)) (node (lf 15717393957) (lf 34145369166) (lf 15717393957) (lf 15717393957)) (node (lf 32401366673) (lf 25275955236) (lf 32401366673) (lf 32401366673)) (lf 32409246417)) (node (node (lf 27955371144) (lf 14045667956808) (lf 27955371144) (lf 27955371144)) (node (lf 17205419926682) (lf 7191381591232576) (lf 17205419926682) (lf 17205419926682)) (node (lf 56988313) (lf 31187849276) (lf 56988313) (lf 56988313)) (lf 33356411)) (node (node (lf 5155429569463331854) (lf 14175564766224) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 100933) (lf 61980268) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 17623916009552) (lf 27576869) (lf 27576869)) (lf 34560402113)) (node (node (lf 31587130027) (lf 45150252) (lf 31587130027) (lf 31587130027)) (node (lf 14649952781) (lf 54566924) (lf 14649952781) (lf 14649952781)) (lf 34020383467) (lf 216399))))) (node (node (node (node (node (lf 5637) (lf 210263) (lf 5637) (lf 5637)) (node (lf 8245123388097674) (lf 25815449646) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5984586550283110412) (lf 131084) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 31871310509)) (node (node (lf 27017945737) (lf 42807320) (lf 27017945737) (lf 27017945737)) (node (lf 15717386773) (lf 34146942036) (lf 15717386773) (lf 15717386773)) (node (lf 16520780028104) (lf 31718430756) (lf 16520780028104) (lf 16520780028104)) (lf 32408720081)) (node (node (lf 13380115) (lf 14183643782220) (lf 13380115) (lf 13380115)) (node (lf 8740170285) (lf 7262025213843520) (lf 8740170285) (lf 8740170285)) (node (lf 42571) (lf 26356516926) (lf 42571) (lf 42571)) (lf 66451187)) (node (node (lf 15281266963606) (lf 16512031178768) (lf 15281266963606) (lf 15281266963606)) (node (lf 5840189336935760900) (lf 34415141938) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 17624997095532) (lf 62247653) (lf 62247653)) (lf 34560663744))) (node (node (node (lf 83603) (lf 207203) (lf 83603) (lf 83603)) (node (lf 25278370980) (lf 47235124) (lf 25278370980) (lf 25278370980)) (node (lf 14918913551) (lf 31175790606) (lf 14918913551) (lf 14918913551)) (lf 8882986310277292)) (node (node (lf 9432437527680004) (lf 50364451) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 32930876053) (lf 6767927609027614) (lf 32930876053) (lf 32930876053)) (node (lf 29181184661) (lf 8176265381054500) (lf 29181184661) (lf 29181184661)) (lf 8813030826419378)) (node (node (lf 28628560517) (lf 6765864145661968) (lf 28628560517) (lf 28628560517)) (node (lf 97855) (lf 16520084242508) (lf 97855) (lf 97855)) (node (lf 128715) (lf 32803711056) (lf 128715) (lf 128715)) (lf 13378666925963324)) (node (node (lf 22051) (lf 6766277536267288) (lf 22051) (lf 22051)) (node (lf 27041351) (lf 34395396104) (lf 27041351) (lf 27041351)) (lf 61198023) (lf 206101))) (node (node (node (lf 43330181) (lf 205173) (lf 43330181) (lf 43330181)) (node (lf 25681548943) (lf 27430787136) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252630158) (lf 26345506836) (lf 8389164252630158) (lf 8389164252630158)) (lf 32409243311)) (node (node (lf 27821153927) (lf 49219) (lf 27821153927) (lf 27821153927)) (node (lf 93877) (lf 16513910226974) (lf 93877) (lf 93877)) (node (lf 114393) (lf 8316453383075878) (lf 114393) (lf 114393)) (lf 34021427925)) (node (node (lf 48050839) (lf 34129116176) (lf 48050839) (lf 48050839)) (node (lf 34276212407) (lf 28366627852) (lf 34276212407) (lf 34276212407)) (node (lf 48719) (lf 17620150034482) (lf 48719) (lf 48719)) (lf 34019326653)) (node (node (lf 8034429470852228) (lf 8880500973279256) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132489) (lf 17616112477192) (lf 14114132489) (lf 14114132489)) (lf 63296229) (lf 207155))) (node (node (node (lf 70153) (lf 219517) (lf 70153) (lf 70153)) (node (lf 47539859) (lf 27702369356) (lf 47539859) (lf 47539859)) (node (lf 13040392721) (lf 8599300335509524) (lf 13040392721) (lf 13040392721)) (lf 123505)) (node (node (lf 2285640201) (lf 17343522076702) (lf 2285640201) (lf 2285640201)) (node (lf 65895091) (lf 14592713467956) (lf 65895091) (lf 65895091)) (node (lf 23374409) (lf 25548061746) (lf 23374409) (lf 23374409)) (lf 64874167)) (node (node (lf 56963721) (lf 7190825392963600) (lf 56963721) (lf 56963721)) (node (lf 17071677) (lf 34415134756) (lf 17071677) (lf 17071677)) (node (lf 124651) (lf 17623373893692) (lf 124651) (lf 124651)) (lf 34560925375)) (node (node (lf 84617) (lf 34132786206) (lf 84617) (lf 84617)) (node (lf 104011) (lf 16239836547084) (lf 104011) (lf 104011)) (lf 8812479994762410) (lf 206149)))) (node (node (node (node (lf 69253) (lf 218455) (lf 69253) (lf 69253)) (node (lf 14641550885) (lf 28499814446) (lf 14641550885) (lf 14641550885)) (node (lf 29717011141) (lf 16243057784844) (lf 29717011141) (lf 29717011141)) (lf 34020383437)) (node (node (lf 7084555) (lf 41436702) (lf 7084555) (lf 7084555)) (node (lf 64318131) (lf 66649184) (lf 64318131) (lf 64318131)) (node (lf 16520779501712) (lf 6626916047021092) (lf 16520779501712) (lf 16520779501712)) (lf 16593399697616)) (node (node (lf 47001235) (lf 17482178690124) (lf 47001235) (lf 47001235)) (node (lf 21723960600620) (lf 8458431312731200) (lf 21723960600620) (lf 21723960600620)) (node (lf 63003) (lf 31993683006) (lf 63003) (lf 63003)) (lf 66975467)) (node (node (lf 8139281) (lf 24199063576) (lf 8139281) (lf 8139281)) (node (lf 30791799493) (lf 15971287879740) (lf 30791799493) (lf 30791799493)) (lf 62245573) (lf 206083))) (node (node (node (lf 3412485) (lf 207209) (lf 3412485) (lf 3412485)) (node (lf 16243074880676) (lf 34138553396) (lf 16243074880676) (lf 16243074880676)) (node (lf 6020685853485730830) (lf 22050523156) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 15195754031)) (node (node (lf 9434640309819908) (lf 52512328) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 10915272581735446) (lf 13215371132958) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 32939281045) (lf 17623367602212) (lf 32939281045) (lf 32939281045)) (lf 16271074869)) (node (node (lf 14588969297028) (lf 23391656976) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740691487) (lf 17345794850900) (lf 8740691487) (lf 8740691487)) (node (lf 113245) (lf 32810002536) (lf 113245) (lf 113245)) (lf 34023009005)) (node (node (lf 87715) (lf 8455127409114136) (lf 87715) (lf 87715)) (node (lf 60658375) (lf 6626087655197704) (lf 60658375) (lf 60658375)) (lf 64868007) (lf 202021))) (node (node (node (lf 3936775) (lf 213369) (lf 3936775) (lf 3936775)) (node (lf 32123997839) (lf 32262643776) (lf 32123997839) (lf 32123997839)) (node (lf 13040393805) (lf 32787982356) (lf 13040393805) (lf 13040393805)) (lf 34288293583)) (node (node (lf 23529856651) (lf 83576) (lf 23529856651) (lf 23529856651)) (node (lf 93849) (lf 14041883908140) (lf 93849) (lf 93849)) (node (lf 108231) (lf 25545964586) (lf 108231) (lf 108231)) (lf 17350255036596)) (node (node (lf 48053911) (lf 7188488930737168) (lf 48053911) (lf 48053911)) (node (lf 50163375) (lf 31193878540) (lf 50163375) (lf 50163375)) (node (lf 130783) (lf 17624981891122) (lf 130783) (lf 130783)) (lf 9024618898766012)) (node (node (lf 10351220965000198) (lf 23395327006) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 29180138181) (lf 8175711867140104) (lf 29180138181) (lf 29180138181)) (lf 29153899) (lf 205117))) (node (node (node (lf 9293625259201028) (lf 215423) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 63792787) (lf 33876408396) (lf 63792787) (lf 63792787)) (node (lf 15187874321) (lf 17624974026772) (lf 15187874321) (lf 15187874321)) (lf 15195230801)) (node (node (lf 10876100105) (lf 13770115551286) (lf 10876100105) (lf 10876100105)) (node (lf 50161307) (lf 7472305472045110) (lf 50161307) (lf 50161307)) (node (lf 31769177) (lf 31722100786) (lf 31769177) (lf 31769177)) (lf 17487962426550)) (node (node (lf 41760403) (lf 8950044010512400) (lf 41760403) (lf 41760403)) (node (lf 67470013) (lf 58549298) (lf 67470013) (lf 67470013)) (node (lf 124579) (lf 17620153180222) (lf 124579) (lf 124579)) (lf 9024756340341950)) (node (node (lf 31182112904) (lf 25814925356) (lf 31182112904) (lf 31182112904)) (node (lf 53843595) (lf 12942094390284) (lf 53843595) (lf 53843595)) (lf 15195228749) (lf 209223)))) (node (node (node (node (lf 99973) (lf 213345) (lf 99973) (lf 99973)) (node (lf 8199096845) (lf 33868544046) (lf 8199096845) (lf 8199096845)) (node (lf 8318658068976836) (lf 34423760908) (lf 8318658068976836) (lf 8318658068976836)) (lf 34019330733)) (node (node (lf 44899979) (lf 45172268) (lf 44899979) (lf 44899979)) (node (lf 49638053) (lf 66123896) (lf 49638053) (lf 49638053)) (node (lf 124627) (lf 17616119817252) (lf 124627) (lf 124627)) (lf 124531)) (node (node (lf 11415071237) (lf 17483252431956) (lf 11415071237) (lf 11415071237)) (node (lf 66421437) (lf 7262026287585352) (lf 66421437) (lf 66421437)) (node (lf 128733) (lf 31189946436) (lf 128733) (lf 128733)) (lf 129661)) (node (node (lf 25443857) (lf 27420301336) (lf 25443857) (lf 25443857)) (node (lf 30789700229) (lf 34418296900) (lf 30789700229) (lf 30789700229)) (lf 60132005) (lf 198921))) (node (node (node (lf 9705989) (lf 201071) (lf 9705989) (lf 9705989)) (node (lf 6319525391) (lf 27696602166) (lf 6319525391) (lf 6319525391)) (node (lf 32132931271) (lf 8314801699702804) (lf 32132931271) (lf 32132931271)) (lf 17074802223)) (node (node (lf 10615529999) (lf 54041635) (lf 10615529999) (lf 10615529999)) (node (lf 48064167) (lf 8458014432464926) (lf 48064167) (lf 48064167)) (node (lf 8599858840176788) (lf 23934297126) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271067701)) (node (node (lf 77335) (lf 26881331216) (lf 77335) (lf 77335)) (node (lf 17062194735) (lf 29966211080) (lf 17062194735) (lf 17062194735)) (node (lf 24422989) (lf 67229804) (lf 24422989) (lf 24422989)) (lf 34560404189)) (node (node (lf 10280714512909316) (lf 8949357889481752) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 60657287) (lf 25537051656) (lf 60657287) (lf 60657287)) (lf 16270021223) (lf 197927))) (node (node (node (lf 18632199) (lf 219513) (lf 18632199) (lf 18632199)) (node (lf 16378768215182) (lf 27432884296) (lf 16378768215182) (lf 16378768215182)) (node (lf 15187877449) (lf 8315763772384276) (lf 15187877449) (lf 15187877449)) (lf 32138698415)) (node (node (lf 27829026447) (lf 66668158) (lf 27829026447) (lf 27829026447)) (node (lf 98969) (lf 17478134054958) (lf 98969) (lf 98969)) (node (lf 126687) (lf 31720003626) (lf 126687) (lf 126687)) (lf 17350251358388)) (node (node (lf 6565397) (lf 8947707548285968) (lf 6565397) (lf 6565397)) (node (lf 66944687) (lf 15349981936654) (lf 66944687) (lf 66944687)) (node (lf 118501) (lf 8176268602279996) (lf 118501) (lf 118501)) (lf 13449173917031518)) (node (node (lf 60645031) (lf 26885001246) (lf 60645031) (lf 60645031)) (node (lf 31329723081) (lf 17617723096072) (lf 31329723081) (lf 31329723081)) (lf 65919723) (lf 213313))) (node (node (node (lf 27017941639) (lf 51191824) (lf 27017941639) (lf 27017941639)) (node (lf 8201201173) (lf 32266313806) (lf 8201201173) (lf 8201201173)) (node (lf 28105874065) (lf 6626366291203108) (lf 28105874065) (lf 28105874065)) (lf 25303962406992)) (node (node (lf 21242377) (lf 26222837824) (lf 21242377) (lf 21242377)) (node (lf 65889963) (lf 7262023871666230) (lf 65889963) (lf 65889963)) (node (lf 31765017) (lf 25550683196) (lf 31765017) (lf 31765017)) (lf 25854794584152)) (node (node (lf 79499) (lf 7262018771392528) (lf 79499) (lf 79499)) (node (lf 101059) (lf 55412804) (lf 101059) (lf 101059)) (node (lf 28627557) (lf 8601230923323460) (lf 28627557) (lf 28627557)) (lf 34560932593)) (node (node (lf 5372023466279846922) (lf 28499290156) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14651005509) (lf 49313804) (lf 14651005509) (lf 14651005509)) (lf 16805829165) (lf 212301)))) (node (node (node (node (lf 99975) (lf 220075) (lf 99975) (lf 99975)) (node (lf 25412589221) (lf 26890768436) (lf 25412589221) (lf 25412589221)) (node (lf 16247378252996) (lf 25270188046) (lf 16247378252996) (lf 16247378252996)) (lf 8882986311862444)) (node (node (lf 13904191757451) (lf 47269428) (lf 13904191757451) (lf 13904191757451)) (node (lf 64318117) (lf 6767377853209630) (lf 64318117) (lf 64318117)) (node (lf 6128983214411523140) (lf 8386821859342372) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65923827)) (node (node (lf 9716666117399556) (lf 34142485624) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 34007775925) (lf 8458432386473032) (lf 34007775925) (lf 34007775925)) (node (lf 114331) (lf 67209284) (lf 114331) (lf 114331)) (lf 13378667733375068)) (node (node (lf 25461273) (lf 32252157976) (lf 25461273) (lf 25461273)) (node (lf 8036632260609156) (lf 34423809652) (lf 8036632260609156) (lf 8036632260609156)) (lf 29150759) (lf 203021))) (node (node (node (lf 18106885) (lf 215409) (lf 18106885) (lf 18106885)) (node (lf 10633247847109646) (lf 47771702) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 32132402831) (lf 8315214016566292) (lf 32132402831) (lf 32132402831)) (lf 32409245391)) (node (node (lf 23526186635) (lf 55658068) (lf 23526186635) (lf 23526186635)) (node (lf 64847543) (lf 8458426749328414) (lf 64847543) (lf 64847543)) (node (lf 60999) (lf 67193894) (lf 60999) (lf 60999)) (lf 6705727163172169780)) (node (node (lf 14429703) (lf 37797904) (lf 14429703) (lf 14429703)) (node (lf 50691759) (lf 28358748172) (lf 50691759) (lf 50691759)) (node (lf 66435797) (lf 8597929972496434) (lf 66435797) (lf 66435797)) (lf 34560391869)) (node (node (lf 45435525) (lf 13214565826584) (lf 45435525) (lf 45435525)) (node (lf 14112034313) (lf 31711090696) (lf 14112034313) (lf 14112034313)) (lf 12674634408839240) (lf 197931))) (node (node (node (lf 52240007) (lf 211325) (lf 52240007) (lf 52240007)) (node (lf 7395894803) (lf 32264740936) (lf 7395894803) (lf 7395894803)) (node (lf 13040392777) (lf 17617457805332) (lf 13040392777) (lf 13040392777)) (lf 8460704723606702)) (node (node (lf 7259959083474570) (lf 14594742986782) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 50166427) (lf 8949361647578164) (lf 50166427) (lf 50166427)) (node (lf 126615) (lf 17616121390122) (lf 126615) (lf 126615)) (lf 31780455)) (node (node (lf 40185493) (lf 6415944567515152) (lf 40185493) (lf 40185493)) (node (lf 34275683999) (lf 55396388) (lf 34275683999) (lf 34275683999)) (node (lf 117411) (lf 8177093236006972) (lf 117411) (lf 117411)) (lf 6885977045520137278)) (node (node (lf 85669) (lf 41467934) (lf 85669) (lf 85669)) (node (lf 8177095005538440) (lf 34398545932) (lf 8177095005538440) (lf 8177095005538440)) (lf 62772939) (lf 222127))) (node (node (node (lf 40178309) (lf 16518884679696) (lf 40178309) (lf 40178309)) (node (lf 15717393941) (lf 55623764) (lf 15717393941) (lf 15717393941)) (node (lf 32401365705) (lf 25544391716) (lf 32401365705) (lf 32401365705)) (lf 34557255401)) (node (node (lf 27955371144) (lf 14183106911304) (lf 27955371144) (lf 27955371144)) (node (lf 17205419922586) (lf 7261750335934528) (lf 17205419922586) (lf 17205419922586)) (node (lf 29180924056) (lf 31724722236) (lf 29180924056) (lf 29180924056)) (lf 32831083)) (node (node (lf 21381328527) (lf 8458424870280208) (lf 21381328527) (lf 21381328527)) (node (lf 11428729413) (lf 64071284) (lf 11428729413) (lf 11428729413)) (node (lf 28625477) (lf 17624184446032) (lf 28625477) (lf 28625477)) (lf 34560669936)) (node (node (lf 45438603) (lf 33868019756) (lf 45438603) (lf 45438603)) (node (lf 5984586550283113540) (lf 60870668) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 32408721101) (lf 218447))))) (node (node (node (node (node (lf 5639) (lf 213335) (lf 5639) (lf 5639)) (node (lf 88621) (lf 26889195566) (lf 88621) (lf 88621)) (node (lf 28105348805) (lf 34406425612) (lf 28105348805) (lf 28105348805)) (lf 34020383461)) (node (node (lf 52765321) (lf 39880216) (lf 52765321) (lf 52765321)) (node (lf 49638067) (lf 62972000) (lf 49638067) (lf 49638067)) (node (lf 14390073069712) (lf 31986867236) (lf 14390073069712) (lf 14390073069712)) (lf 34557254353)) (node (node (lf 39660179) (lf 16520106008652) (lf 39660179) (lf 39660179)) (node (lf 16794286645) (lf 14044568262720) (lf 16794286645) (lf 16794286645)) (node (lf 63059) (lf 27967135806) (lf 63059) (lf 63059)) (lf 66451179)) (node (node (lf 15281266963598) (lf 21246262296) (lf 15281266963598) (lf 15281266963598)) (node (lf 28642218693) (lf 34418287666) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 17624997619822) (lf 64344805) (lf 64344805)) (lf 34560139456))) (node (node (node (lf 99987) (lf 209251) (lf 99987) (lf 99987)) (node (lf 16243074880676) (lf 32259498036) (lf 16243074880676) (lf 16243074880676)) (node (lf 6020685853485732934) (lf 31712663566) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 122479)) (node (node (lf 9434636550935556) (lf 50415168) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8597930391455892) (lf 8949358694788126) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 32940337813) (lf 8599302482993188) (lf 32940337813) (lf 32940337813)) (lf 125557)) (node (node (lf 28635902613) (lf 10464712994832) (lf 28635902613) (lf 28635902613)) (node (lf 8740695599) (lf 17344721109068) (lf 8740695599) (lf 8740695599)) (node (lf 104091) (lf 67215440) (lf 104091) (lf 104091)) (lf 34560407285)) (node (node (lf 26147) (lf 7188490004479000) (lf 26147) (lf 26147)) (node (lf 20745735) (lf 19094576136) (lf 20745735) (lf 20745735)) (lf 64872167) (lf 214297))) (node (node (node (lf 51718789) (lf 207221) (lf 51718789) (lf 51718789)) (node (lf 32123999887) (lf 27699223616) (lf 32123999887) (lf 32123999887)) (node (lf 8389164117101710) (lf 27956125716) (lf 8389164117101710) (lf 8389164117101710)) (lf 34288819919)) (node (node (lf 23529857679) (lf 99936) (lf 23529857679) (lf 23529857679)) (node (lf 48065177) (lf 17475986571294) (lf 48065177) (lf 48065177)) (node (lf 111303) (lf 17624978745382) (lf 111303) (lf 111303)) (lf 34021427893)) (node (node (lf 41758355) (lf 6132957760207888) (lf 41758355) (lf 41758355)) (node (lf 25954180767) (lf 28369779724) (lf 25954180767) (lf 25954180767)) (node (lf 65119) (lf 17623371272242) (lf 65119) (lf 65119)) (lf 9024618900871388)) (node (node (lf 85543) (lf 14588955371544) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 6697968228399112) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 61197001) (lf 210231))) (node (node (node (lf 9290325648739332) (lf 210303) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 63793843) (lf 28507678796) (lf 63793843) (lf 63793843)) (node (lf 15187876369) (lf 17620142170132) (lf 15187876369) (lf 15187876369)) (lf 15195757161)) (node (node (lf 4464141) (lf 12392634017836) (lf 4464141) (lf 4464141)) (node (lf 49632923) (lf 24190697524) (lf 49632923) (lf 49632923)) (node (lf 31765077) (lf 26353371186) (lf 31765077) (lf 31765077)) (lf 66973415)) (node (node (lf 14863981684872) (lf 7261194137665552) (lf 14863981684872) (lf 14863981684872)) (node (lf 42966744124) (lf 34418280484) (lf 42966744124) (lf 42966744124)) (node (lf 120515) (lf 8601229849581628) (lf 120515) (lf 120515)) (lf 34291441343)) (node (node (lf 119461) (lf 23398997036) (lf 119461) (lf 119461)) (node (lf 20748875) (lf 43535372) (lf 20748875) (lf 20748875)) (lf 121453) (lf 209221)))) (node (node (node (node (lf 71301) (lf 215387) (lf 71301) (lf 71301)) (node (lf 8199099917) (lf 45662254) (lf 8199099917) (lf 8199099917)) (node (lf 31864494789) (lf 34411153420) (lf 31864494789) (lf 31864494789)) (lf 34020383405)) (node (node (lf 11278859) (lf 42810398) (lf 11278859) (lf 11278859)) (node (lf 24340417173) (lf 62976112) (lf 24340417173) (lf 24340417173)) (node (lf 43603) (lf 7330603494040612) (lf 43603) (lf 43603)) (lf 17624595028176)) (node (node (lf 47003283) (lf 28505337940) (lf 47003283) (lf 47003283)) (node (lf 21732013664300) (lf 14182013508672) (lf 21732013664300) (lf 21732013664300)) (node (lf 6237280849675981850) (lf 32798992446) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 130811)) (node (node (lf 17055257) (lf 24467500056) (lf 17055257) (lf 17055257)) (node (lf 28641168005) (lf 15972898492476) (lf 28641168005) (lf 28641168005)) (lf 62245541) (lf 207763))) (node (node (node (lf 9703941) (lf 209257) (lf 9703941) (lf 9703941)) (node (lf 31724755620) (lf 25817546806) (lf 31724755620) (lf 31724755620)) (node (lf 6020685853350202382) (lf 6274108103346196) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 17075330639)) (node (node (lf 73231) (lf 52528712) (lf 73231) (lf 73231)) (node (lf 10915271640894486) (lf 8457464676646942) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 8600134121530564) (lf 8601226628356132) (lf 8600134121530564) (lf 8600134121530564)) (lf 16808995413)) (node (node (lf 14592728181394) (lf 24196966416) (lf 14592728181394) (lf 14592728181394)) (node (lf 17062723119) (lf 17349552955488) (lf 17062723119) (lf 17062723119)) (node (lf 25475669) (lf 67227752) (lf 25475669) (lf 25475669)) (lf 34023008957)) (node (node (lf 91811) (lf 8877339877325848) (lf 91811) (lf 91811)) (node (lf 52792967) (lf 22852686856) (lf 52792967) (lf 52792967)) (lf 60657319) (lf 204069))) (node (node (node (lf 10228231) (lf 214393) (lf 10228231) (lf 10228231)) (node (lf 32128196239) (lf 50393152) (lf 32128196239) (lf 32128196239)) (node (lf 15187877453) (lf 67184660) (lf 15187877453) (lf 15187877453)) (lf 34288293551)) (node (node (lf 27824823947) (lf 99960) (lf 27824823947) (lf 27824823947)) (node (lf 98997) (lf 16515789275180) (lf 98997) (lf 98997)) (node (lf 126675) (lf 26351274026) (lf 126675) (lf 126675)) (lf 17350255028404)) (node (node (lf 48049799) (lf 7258857675439120) (lf 48049799) (lf 48049799)) (node (lf 50163359) (lf 32804497420) (lf 50163359) (lf 50163359)) (node (lf 114335) (lf 6909218880781372) (lf 114335) (lf 114335)) (lf 8918858818762940)) (node (node (lf 10351222038742022) (lf 24200636446) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 31327621829) (lf 8316449356544008) (lf 31327621829) (lf 31327621829)) (lf 28628523) (lf 208189))) (node (node (node (lf 20573393543) (lf 217471) (lf 20573393543) (lf 20573393543)) (node (lf 8527149196461202) (lf 34144844876) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15192072721) (lf 22323153956) (lf 15192072721) (lf 15192072721)) (lf 12955629021876304)) (node (node (lf 4463113) (lf 14594749278262) (lf 4463113) (lf 4463113)) (node (lf 50157211) (lf 13218598649910) (lf 50157211) (lf 50157211)) (node (lf 25473561) (lf 31990537266) (lf 25473561) (lf 25473561)) (lf 13237654830239832)) (node (node (lf 41760395) (lf 7191375148781584) (lf 41760395) (lf 41760395)) (node (lf 34410429628) (lf 55408700) (lf 34410429628) (lf 34410429628)) (node (lf 100003) (lf 17624985036862) (lf 100003) (lf 100003)) (lf 9024756338244798)) (node (node (lf 87595) (lf 26888671276) (lf 87595) (lf 87595)) (node (lf 54367883) (lf 13491852301324) (lf 54367883) (lf 54367883)) (lf 16806894157) (lf 213321)))) (node (node (node (node (lf 71303) (lf 215393) (lf 71303) (lf 71303)) (node (lf 14645746213) (lf 34136980526) (lf 14645746213) (lf 14645746213)) (node (lf 15146256012484) (lf 19901458446) (lf 15146256012484) (lf 15146256012484)) (lf 31869737645)) (node (node (lf 53288587) (lf 51206188) (lf 53288587) (lf 53288587)) (node (lf 49638037) (lf 66649208) (lf 49638037) (lf 49638037)) (node (lf 108179) (lf 6909078220601380) (lf 108179) (lf 108179)) (lf 31255155)) (node (node (lf 11422413333) (lf 32263434352) (lf 11422413333) (lf 11422413333)) (node (lf 49638061) (lf 14045642004552) (lf 49638061) (lf 49638061)) (node (lf 113307) (lf 31726819396) (lf 113307) (lf 113307)) (lf 16809519677)) (node (node (lf 25461279) (lf 27688737816) (lf 25461279) (lf 25461279)) (node (lf 30791797381) (lf 34421718636) (lf 30791797381) (lf 30791797381)) (lf 29151847) (lf 200969))) (node (node (node (lf 18094597) (lf 205711) (lf 18094597) (lf 18094597)) (node (lf 14910510631) (lf 28501911606) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 8596276678510612) (lf 32132931215) (lf 32132931215)) (lf 17074789935)) (node (node (lf 10615537167) (lf 54085198) (lf 10615537167) (lf 10615537167)) (node (lf 48064151) (lf 14040004859934) (lf 48064151) (lf 48064151)) (node (lf 8600133718083732) (lf 25276479526) (lf 8600133718083732) (lf 8600133718083732)) (lf 16271059509)) (node (node (lf 8139287) (lf 27418204176) (lf 8139287) (lf 8139287)) (node (lf 17062194719) (lf 14525078206472) (lf 17062194719) (lf 17062194719)) (node (lf 32815701) (lf 32811575406) (lf 32815701) (lf 32815701)) (lf 34560404157)) (node (node (lf 10280715586651140) (lf 7050088977301528) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8106588688450694) (lf 26342361096) (lf 8106588688450694) (lf 8106588688450694)) (lf 16270021193) (lf 200999))) (node (node (node (lf 37556871) (lf 221561) (lf 37556871) (lf 37556871)) (node (lf 16380782793870) (lf 27701320776) (lf 16380782793870) (lf 16380782793870)) (node (lf 15192072783) (lf 8597238751192084) (lf 15192072783) (lf 15192072783)) (lf 34288279215)) (node (node (lf 6132957785691270) (lf 66684542) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25817606296) (lf 6767930561817652) (lf 25817606296) (lf 25817606296)) (node (lf 114327) (lf 31988440106) (lf 114327) (lf 114327)) (lf 126583)) (node (node (lf 6565385) (lf 6415532250651664) (lf 6565385) (lf 6565385)) (node (lf 66944671) (lf 55388180) (lf 66944671) (lf 66944671)) (node (lf 120549) (lf 8317006091683900) (lf 120549) (lf 120549)) (lf 13449173917023294)) (node (node (lf 60649127) (lf 27421874206) (lf 60649127) (lf 60649127)) (node (lf 29180138121) (lf 17624970881032) (lf 29180138121) (lf 29180138121)) (lf 62248651) (lf 215361))) (node (node (node (lf 20573393541) (lf 13421542128656) (lf 20573393541) (lf 20573393541)) (node (lf 15719492147) (lf 54063182) (lf 15719492147) (lf 15719492147)) (node (lf 32401366729) (lf 8315216164049956) (lf 32401366729) (lf 32401366729)) (lf 32409246441)) (node (node (lf 28089589385) (lf 16518487007296) (lf 28089589385) (lf 28089589385)) (node (lf 13081980261530) (lf 8951423500331062) (lf 13081980261530) (lf 13081980261530)) (node (lf 56994505) (lf 26355992636) (lf 56994505) (lf 56994505)) (lf 25854794059864)) (node (node (lf 81439) (lf 14038125811728) (lf 81439) (lf 81439)) (node (lf 102083) (lf 51428932) (lf 102083) (lf 102083)) (node (lf 30724709) (lf 17623912863812) (lf 30724709) (lf 30724709)) (lf 34560932545)) (node (node (lf 45963947) (lf 45137964) (lf 45963947) (lf 45963947)) (node (lf 10891856397) (lf 49839116) (lf 10891856397) (lf 10891856397)) (lf 6561611630829422636) (lf 216397)))) (node (node (node (node (lf 75403) (lf 221537) (lf 75403) (lf 75403)) (node (lf 31855040165) (lf 27427641396) (lf 31855040165) (lf 31855040165)) (node (lf 16247379040964) (lf 25538624526) (lf 16247379040964) (lf 16247379040964)) (lf 8460567284127916)) (node (node (lf 10339228171) (lf 51210292) (lf 10339228171) (lf 10339228171)) (node (lf 64318101) (lf 11978420542494) (lf 64318101) (lf 64318101)) (node (lf 6128138514200037396) (lf 8597928093448228) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64349875)) (node (node (lf 24333593235) (lf 17488621141116) (lf 24333593235) (lf 24333593235)) (node (lf 34007775917) (lf 16519547371592) (lf 34007775917) (lf 34007775917)) (node (lf 108235) (lf 31193092176) (lf 108235) (lf 108235)) (lf 13378667733375036)) (node (node (lf 25461265) (lf 39907352) (lf 25461265) (lf 25461265)) (node (lf 8036632797480068) (lf 34423815796) (lf 8036632797480068) (lf 8036632797480068)) (lf 27037223) (lf 206093))) (node (node (node (lf 39129733) (lf 216433) (lf 39129733) (lf 39129733)) (node (lf 10633247847107598) (lf 33870641206) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 8389164252632262) (lf 23929578516) (lf 8389164252632262) (lf 8389164252632262)) (lf 32409245359)) (node (node (lf 27821153931) (lf 55674452) (lf 27821153931) (lf 27821153931)) (node (lf 64843431) (lf 14177450105886) (lf 64843431) (lf 64843431)) (node (lf 60951) (lf 17616120341542) (lf 60951) (lf 60951)) (lf 6705727369733253172)) (node (node (lf 40185491) (lf 32250060816) (lf 40185491) (lf 40185491)) (node (lf 50691743) (lf 28363475980) (lf 50691743) (lf 50691743)) (node (lf 66435789) (lf 17617465669682) (lf 66435789) (lf 66435789)) (lf 34021432029)) (node (node (lf 60119717) (lf 8457463871340568) (lf 60119717) (lf 60119717)) (node (lf 14114132549) (lf 31979527176) (lf 14114132549) (lf 14114132549)) (lf 32407670473) (lf 199979))) (node (node (node (lf 43855495) (lf 212349) (lf 43855495) (lf 43855495)) (node (lf 15449483827) (lf 52490312) (lf 15449483827) (lf 15449483827)) (node (lf 15187876425) (lf 8386957150813204) (lf 15187876425) (lf 15187876425)) (lf 8953355324464302)) (node (node (lf 7259959083474566) (lf 16518888349726) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 65896125) (lf 7050092735397940) (lf 65896125) (lf 65896125)) (node (lf 8670640303869078) (lf 8316453919946794) (lf 8670640303869078) (lf 8670640303869078)) (lf 31780407)) (node (node (lf 40185481) (lf 7190000759236624) (lf 40185481) (lf 40185481)) (node (lf 34275679903) (lf 58542116) (lf 34275679903) (lf 34275679903)) (node (lf 120551) (lf 17620152655932) (lf 120551) (lf 120551)) (lf 34560931575)) (node (node (lf 43862665) (lf 32253730846) (lf 43862665) (lf 43862665)) (node (lf 8177644761352328) (lf 11704333781004) (lf 8177644761352328) (lf 8177644761352328)) (lf 62772907) (lf 200005))) (node (node (node (lf 27017941637) (lf 26210267152) (lf 27017941637) (lf 27017941637)) (node (lf 8201194005) (lf 32267886676) (lf 8201194005) (lf 8201194005)) (node (lf 28105347729) (lf 26349701156) (lf 28105347729) (lf 28105347729)) (lf 32409244369)) (node (node (lf 54600334) (lf 26894725192) (lf 54600334) (lf 54600334)) (node (lf 17205148865690) (lf 7472856570040384) (lf 17205148865690) (lf 17205148865690)) (node (lf 47699) (lf 31993158716) (lf 47699) (lf 47699)) (lf 33355379)) (node (node (lf 25677346455) (lf 14175571057680) (lf 25677346455) (lf 25677346455)) (node (lf 13576213061) (lf 64077428) (lf 13576213061) (lf 13576213061)) (node (lf 30722629) (lf 17624989755472) (lf 30722629) (lf 30722629)) (lf 17695063007424)) (node (node (lf 61692587) (lf 34136456236) (lf 61692587) (lf 61692587)) (node (lf 5984022775292528652) (lf 61921292) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 32408721069) (lf 211285))))) (node (node (node (node (node (lf 9739) (lf 214359) (lf 9739) (lf 9739)) (node (lf 8199099941) (lf 27426068526) (lf 8199099941) (lf 8199099941)) (node (lf 31864494795) (lf 13494268229644) (lf 31864494795) (lf 31864494795)) (lf 32408718029)) (node (node (lf 52769417) (lf 51195928) (lf 52769417) (lf 52769417)) (node (lf 47539877) (lf 61536) (lf 47539877) (lf 47539877)) (node (lf 16520780028048) (lf 32792176676) (lf 16520780028048) (lf 16520780028048)) (lf 34557252305)) (node (node (lf 40708755) (lf 27431596108) (lf 40708755) (lf 40708755)) (node (lf 16794286637) (lf 8458293873776704) (lf 16794286637) (lf 16794286637)) (node (lf 42523) (lf 31188373566) (lf 42523) (lf 42523)) (lf 129787)) (node (node (lf 15281266961550) (lf 23125317656) (lf 15281266961550) (lf 15281266961550)) (node (lf 30789702341) (lf 14526165583932) (lf 30789702341) (lf 30789702341)) (lf 61196997) (lf 199939))) (node (node (node (lf 6836920372497540) (lf 199017) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31720821924) (lf 47247412) (lf 31720821924) (lf 31720821924)) (node (lf 6020121941324106766) (lf 32786409486) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17075330667)) (node (node (lf 9434640309819914) (lf 50366016) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 93751) (lf 7190827272011806) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 17620146364452) (lf 29718055573) (lf 29718055573)) (lf 16808995443)) (node (node (lf 28635900549) (lf 21244165136) (lf 28635900549) (lf 28635900549)) (node (lf 8740695583) (lf 16520352677966) (lf 8740695583) (lf 8740695583)) (node (lf 128667) (lf 31736256616) (lf 128667) (lf 128667)) (lf 34560407277)) (node (node (lf 84643) (lf 7258858749180952) (lf 84643) (lf 84643)) (node (lf 5876288089845695494) (lf 22047377416) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 62770887) (lf 210207))) (node (node (node (lf 51726981) (lf 203659) (lf 51726981) (lf 51726981)) (node (lf 25681546895) (lf 28504533056) (lf 25681546895) (lf 25681546895)) (node (lf 107089) (lf 31714236436) (lf 107089) (lf 107089)) (lf 34288819887)) (node (node (lf 27824824975) (lf 62998128) (lf 27824824975) (lf 27824824975)) (node (lf 98999) (lf 17338547105822) (lf 98999) (lf 98999)) (node (lf 126681) (lf 23935345706) (lf 126681) (lf 126681)) (lf 34021419701)) (node (node (lf 48049811) (lf 6414432739015696) (lf 48049811) (lf 48049811)) (node (lf 34276212399) (lf 29980392460) (lf 34276212399) (lf 34276212399)) (node (lf 48671) (lf 8601228507404338) (lf 48671) (lf 48671)) (lf 9024618900871356)) (node (node (lf 7394315783) (lf 8882974874460184) (lf 7394315783) (lf 7394315783)) (node (lf 28104298181) (lf 6909074462504968) (lf 28104298181) (lf 28104298181)) (lf 63296201) (lf 214327))) (node (node (node (lf 9293624183622660) (lf 211867) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 48064147) (lf 53526604) (lf 48064147) (lf 48064147)) (node (lf 15192072777) (lf 17623363407892) (lf 15192072777) (lf 15192072777)) (lf 15195757137)) (node (node (lf 10876100109) (lf 12531118139427) (lf 10876100109) (lf 10876100109)) (node (lf 65895083) (lf 17341499883572) (lf 65895083) (lf 65895083)) (node (lf 23374361) (lf 27963990066) (lf 23374361) (lf 23374361)) (lf 66973367)) (node (node (lf 79387) (lf 13213492084752) (lf 79387) (lf 79387)) (node (lf 50691773) (lf 55399466) (lf 50691773) (lf 50691773)) (node (lf 120483) (lf 17624984512572) (lf 120483) (lf 120483)) (lf 34290392767)) (node (node (lf 61164169) (lf 24204306476) (lf 61164169) (lf 61164169)) (node (lf 54368971) (lf 12941557517324) (lf 54368971) (lf 54368971)) (lf 15195231821) (lf 201031)))) (node (node (node (node (lf 75397) (lf 207763) (lf 75397) (lf 75397)) (node (lf 14645746219) (lf 32257925166) (lf 14645746219) (lf 14645746219)) (node (lf 31867642573) (lf 34414305292) (lf 31867642573) (lf 31867642573)) (lf 32408705709)) (node (node (lf 19667467) (lf 41453086) (lf 19667467) (lf 19667467)) (node (lf 32930883237) (lf 33885845616) (lf 32930883237) (lf 32930883237)) (node (lf 109267) (lf 8315765919867940) (lf 109267) (lf 109267)) (lf 17624595026128)) (node (node (lf 7400970914441363) (lf 17345813477460) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50690741) (lf 16518473629760) (lf 50690741) (lf 50690741)) (node (lf 113363) (lf 67206206) (lf 113363) (lf 113363)) (lf 128755)) (node (node (lf 25443865) (lf 25809682456) (lf 25443865) (lf 25443865)) (node (lf 30791801541) (lf 34418292796) (lf 30791801541) (lf 30791801541)) (lf 64342725) (lf 209815))) (node (node (node (lf 18092549) (lf 199021) (lf 18092549) (lf 18092549)) (node (lf 89647) (lf 26891292726) (lf 89647) (lf 89647)) (node (lf 32132931275) (lf 6625951826855956) (lf 32132931275) (lf 32132931275)) (lf 17075330607)) (node (node (lf 6316368399) (lf 53560908) (lf 6316368399) (lf 6316368399)) (node (lf 10915272581729302) (lf 7261745772531742) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 7755433910044820) (lf 17624978221092) (lf 7755433910044820) (lf 7755433910044820)) (lf 16808995381)) (node (node (lf 14592727393412) (lf 24465402896) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062723103) (lf 33855434848) (lf 17062723103) (lf 17062723103)) (node (lf 25475661) (lf 32005741676) (lf 25475661) (lf 25475661)) (lf 34023004861)) (node (node (lf 84517) (lf 6415533324393496) (lf 84517) (lf 84517)) (node (lf 60661447) (lf 23926432776) (lf 60661447) (lf 60661447)) (lf 8671741968485542) (lf 207141))) (node (node (node (lf 10231303) (lf 215971) (lf 10231303) (lf 10231303)) (node (lf 13080233331854) (lf 33873262656) (lf 13080233331854) (lf 13080233331854)) (node (lf 10892384785) (lf 6626913899537428) (lf 10892384785) (lf 10892384785)) (lf 34288291535)) (node (node (lf 23529856647) (lf 66143868) (lf 23529856647) (lf 23529856647)) (node (lf 50686617) (lf 6767929756511278) (lf 50686617) (lf 50686617)) (node (lf 108183) (lf 27961892906) (lf 108183) (lf 108183)) (lf 16868812368052)) (node (node (lf 6414433838244998) (lf 10877029858320) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 66944695) (lf 67216908) (lf 66944695) (lf 66944695)) (node (lf 12391577405141072) (lf 8175856285416508) (lf 12391577405141072) (lf 12391577405141072)) (lf 9024618093459644)) (node (node (lf 48062119) (lf 24469072926) (lf 48062119) (lf 48062119)) (node (lf 28104297097) (lf 8386818101245960) (lf 28104297097) (lf 28104297097)) (lf 29152811) (lf 209815))) (node (node (node (lf 38081159) (lf 219519) (lf 38081159) (lf 38081159)) (node (lf 92725) (lf 28508203086) (lf 92725) (lf 92725)) (node (lf 28105874121) (lf 8314941286140964) (lf 28105874121) (lf 28105874121)) (lf 25303962933328)) (node (node (lf 10876099081) (lf 24470417462) (lf 10876099081) (lf 10876099081)) (node (lf 65896107) (lf 8950049110786102) (lf 65896107) (lf 65896107)) (node (lf 31765065) (lf 32795846706) (lf 31765065) (lf 31765065)) (lf 25854794590312)) (node (node (lf 81563) (lf 13763247902736) (lf 81563) (lf 81563)) (node (lf 35395) (lf 58554428) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 8600956045414468) (lf 8530729332999330) (lf 8530729332999330)) (lf 9024755801373886)) (node (node (lf 6320051723) (lf 27425544236) (lf 6320051723) (lf 6320051723)) (node (lf 8247326714725514) (lf 16240641856524) (lf 8247326714725514) (lf 8247326714725514)) (lf 16806894125) (lf 214345)))) (node (node (node (node (lf 75399) (lf 217441) (lf 75399) (lf 75399)) (node (lf 14641547789) (lf 24474840116) (lf 14641547789) (lf 14641547789)) (node (lf 16245767640260) (lf 22048950286) (lf 16245767640260) (lf 16245767640260)) (lf 34019318445)) (node (node (lf 44906123) (lf 45696558) (lf 44906123) (lf 44906123)) (node (lf 64322229) (lf 34157427836) (lf 64322229) (lf 64322229)) (node (lf 109141) (lf 7331290688813092) (lf 109141) (lf 109141)) (lf 30729779)) (node (node (lf 9714463336047620) (lf 17349571573872) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 66419381) (lf 8458294947518536) (lf 66419381) (lf 66419381)) (node (lf 114379) (lf 31995255876) (lf 114379) (lf 114379)) (lf 16807942717)) (node (node (lf 17052177) (lf 28494047256) (lf 17052177) (lf 17052177)) (node (lf 8036632798268098) (lf 34422236782) (lf 8036632798268098) (lf 8036632798268098)) (lf 27577927) (lf 206089))) (node (node (node (lf 9710085) (lf 211313) (lf 9710085) (lf 9710085)) (node (lf 14910510607) (lf 47759414) (lf 14910510607) (lf 14910510607)) (node (lf 27836386959) (lf 17614236567572) (lf 27836386959) (lf 27836386959)) (lf 6597218146260130862)) (node (node (lf 4865508142411944966) (lf 54041667) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 64843443) (lf 8458289310373918) (lf 64843443) (lf 64843443)) (node (lf 45639) (lf 31718955046) (lf 45639) (lf 45639)) (lf 16807930421)) (node (node (lf 14430743) (lf 27686640656) (lf 14430743) (lf 14430743)) (node (lf 17062190623) (lf 15349711927304) (lf 17062190623) (lf 17062190623)) (node (lf 32815693) (lf 67230830) (lf 32815693) (lf 32815693)) (lf 34560400093)) (node (node (lf 5263726381305709572) (lf 7190826466705432) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 102985) (lf 27952979976) (lf 102985) (lf 102985)) (lf 6489413298765219912) (lf 207143))) (node (node (node (lf 39657095) (lf 199555) (lf 39657095) (lf 39657095)) (node (lf 16380782791822) (lf 28506630216) (lf 16380782791822) (lf 16380782791822)) (node (lf 13040393745) (lf 17616115622932) (lf 13040393745) (lf 13040393745)) (lf 8953355324476622)) (node (node (lf 7258857692533894) (lf 13426109218846) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50166451) (lf 7190143030029364) (lf 50166451) (lf 50166451)) (node (lf 126663) (lf 32793749546) (lf 126663) (lf 126663)) (lf 31780467)) (node (node (lf 6564361) (lf 8878438315219984) (lf 6564361) (lf 6564361)) (node (lf 25683648159) (lf 58533908) (lf 25683648159) (lf 25683648159)) (node (lf 124645) (lf 8387374836385852) (lf 124645) (lf 124645)) (lf 13449173914926142)) (node (node (lf 60640903) (lf 27690310686) (lf 60640903) (lf 60640903)) (node (lf 8177645701663940) (lf 37231628) (lf 8177645701663940) (lf 8177645701663940)) (lf 62248619) (lf 219457))) (node (node (node (lf 38081157) (lf 13426105548816) (lf 38081157) (lf 38081157)) (node (lf 7126927893) (lf 33876932686) (lf 7126927893) (lf 7126927893)) (node (lf 28105872017) (lf 23933772836) (lf 28105872017) (lf 28105872017)) (lf 34557255405)) (node (node (lf 38083720) (lf 17343530989632) (lf 38083720) (lf 38083720)) (node (lf 17205419926698) (lf 17479207796790) (lf 17205419926698) (lf 17205419926698)) (node (lf 56994457) (lf 27966611516) (lf 56994457) (lf 56994457)) (lf 128635)) (node (node (lf 8138255) (lf 8458287431325712) (lf 8138255) (lf 8138255)) (node (lf 104131) (lf 61974124) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 17624986609732) (lf 27576901) (lf 27576901)) (lf 34560926401)) (node (node (lf 23533541003) (lf 32257400876) (lf 23533541003) (lf 23533541003)) (node (lf 14651005453) (lf 51415052) (lf 14651005453) (lf 14651005453)) (lf 6561189211801688108) (lf 210255)))) (node (node (node (node (lf 83595) (lf 197987) (lf 83595) (lf 83595)) (node (lf 31859235499) (lf 27696077876) (lf 31859235499) (lf 31859235499)) (node (lf 106063) (lf 26343933966) (lf 106063) (lf 106063)) (lf 8882986311850156)) (node (node (lf 10346568203) (lf 47793718) (lf 10346568203) (lf 10346568203)) (node (lf 25414683285) (lf 8948808938970142) (lf 25414683285) (lf 25414683285)) (node (lf 6128983214411523092) (lf 17617461999652) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64874163)) (node (node (lf 28628560531) (lf 20438855696) (lf 28628560531) (lf 28628560531)) (node (lf 34006723245) (lf 14183617829964) (lf 34006723245) (lf 34006723245)) (node (lf 128723) (lf 31729965136) (lf 128723) (lf 128723)) (lf 13378667733366844)) (node (node (lf 18979) (lf 33862776856) (lf 18979) (lf 18979)) (node (lf 101959) (lf 35657736) (lf 101959) (lf 101959)) (lf 62771943) (lf 200975))) (node (node (node (lf 43324037) (lf 218023) (lf 43324037) (lf 43324037)) (node (lf 23533014671) (lf 34139077686) (lf 23533014671) (lf 23533014671)) (node (lf 7825252091006094) (lf 25271760916) (lf 7825252091006094) (lf 7825252091006094)) (lf 34288819943)) (node (node (lf 21378702983) (lf 49187) (lf 21378702983) (lf 21378702983)) (node (lf 8668436843023510) (lf 14589766969374) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6165082517612825622) (lf 6909078489036838) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34021435093)) (node (node (lf 41759383) (lf 37810192) (lf 41759383) (lf 41759383)) (node (lf 66945727) (lf 108044) (lf 66945727) (lf 66945727)) (node (lf 33880910028) (lf 17617734106162) (lf 33880910028) (lf 33880910028)) (lf 34021431997)) (node (node (lf 47532677) (lf 13214572118040) (lf 47532677) (lf 47532677)) (node (lf 10890807817) (lf 32784836616) (lf 10890807817) (lf 10890807817)) (lf 63296231) (lf 216367))) (node (node (node (lf 52252295) (lf 213919) (lf 52252295) (lf 52252295)) (node (lf 10774258872239122) (lf 33875359816) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 10891858449) (lf 17617726241812) (lf 10891858449) (lf 10891858449)) (lf 8953355323415726)) (node (node (lf 7259959083209862) (lf 26213937182) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 49637035) (lf 7191379980619828) (lf 49637035) (lf 49637035)) (node (lf 111193) (lf 17624979793962) (lf 111193) (lf 111193)) (lf 33353271)) (node (node (lf 40184457) (lf 8949356815739920) (lf 40184457) (lf 40184457)) (node (lf 8950050333482142) (lf 16246159497252) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 124647) (lf 8319479992864828) (lf 124647) (lf 124647)) (lf 34560929519)) (node (node (lf 85641) (lf 41480222) (lf 85641) (lf 85641)) (node (lf 8177645701663880) (lf 43010060) (lf 8177645701663880) (lf 8177645701663880)) (lf 65918635) (lf 202053))) (node (node (node (lf 52761221) (lf 17343518406672) (lf 52761221) (lf 52761221)) (node (lf 15719492133) (lf 55636052) (lf 15719492133) (lf 15719492133)) (node (lf 32401365649) (lf 27960320036) (lf 32401365649) (lf 32401365649)) (lf 34557255377)) (node (node (lf 27955371144) (lf 17344202864712) (lf 27955371144) (lf 27955371144)) (node (lf 17205417301146) (lf 13769690353728) (lf 17205417301146) (lf 17205417301146)) (node (lf 47691) (lf 32798468156) (lf 47691) (lf 47691)) (lf 33355371)) (node (node (lf 25677346447) (lf 8880637338491920) (lf 25677346447) (lf 25677346447)) (node (lf 5840188786643076100) (lf 131283) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 17623922301032) (lf 30722597) (lf 30722597)) (lf 34560669888)) (node (node (lf 45962891) (lf 24204830766) (lf 45962891) (lf 45962891)) (node (lf 5984585725245949964) (lf 62446604) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 34019333837) (lf 212309))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3618d7e7205dd32fc8fb5714ca9a71456f724c96f5773c6f22f2882d3f6cfda1e25dcb05c817e01350bb27590b9771cdba37850bb42e8e3d6e3db8e1b25dc32338ce176fcfb21b25dbb71286c976dce0a3818add76cca2a2938e993f7d09e3f75daf3028bf22b75dab2409d89769c27e04182c9768cc926d150cf3799092432d0ce2a290ca3aa5d9f09f8a9a06281fe0c080da03a82d66dc5cab2a6875223b9ca9766cdba3794ff727b8ff56d1ca9a6d15d971f388316d1c1a66d1493b2468939764c7ca2005d8f339909a42790753c5c0124078f1575dce0e75d4ff73638ff5258c91e29d896175dc6a675d5c3b2a59c39762c1060805d871ec9d8326c82c93fbd0ce3fb5d7f2a28db275f5c7f0d59c7d75fcc5e3388eb271d906d75dca9675d5d7b23d882d727c91e7274f672478f6575dcee63238ed941ed07e41e5d7329e8c163a2495b29e8e891c5c7162564c473738c4672b5c431aa8a967105cfb2a69c416c8ca9a6c84ff72478a7673e4f8f29e8e953adca8a3e48f8e40d909e3fd90d62148a123ad4f7f41f8f7d75bcc1629e8e99753c91e73e50bb3788fa775390b932fdc5e3e94c47386869e0b79d6617d8cbe3115d6b74f8de1759ca9a0a582de0c45d6329d8e99757c7ce2945d5b2928835755c23e0135d533238f09753d0be4255d1b2a58eea7465d4b2898a2a17c5d472468d5a24f5c5b2a69c5970ec69e70e5d4327b9ca574fdb5e4255d3b03a80da0135d3735a8de174cc91a1bd893574bcdf27194f8b4338f8974acc9a3ed5d2771d9091748c742401d0ce401897d3edcdc23728add258c9ee2584fb33ed8fb1747d0da3fcd07e3fc5d1b3808ed5745cd8e29d8e91744c4b209b8555743cd5e3785d0b19f9d0718986d9740c27e7365cff2a686aa6c85cfb092896173dc9de73ccb6a3795cef27488ce2a75ceb0639b51739c9262945ce323c888572fc62672f5cdb2a69cd9737c9a626d9cdb19e9b21735ca4e3a45cd313f9925733c556732d09e3e35cc740a8f4b4278f49730d0be42e8e4172fce0e3a45c4b71290c972eca961a48ed6293830572dce163848add72cc9263848d4572bca9638686aa3b85cab063887d729c91e29c8961728c91e2585c9f1c28959726c8e61f38829725cb0630d5c93247895940cd03640c5c8f3128ce1722cc9a3288add721c4c217a5c8331c8c7e2b746832a686820a58305714c2da05c83013ffdc523ff5c7f2eb840571ed02271dd0ce4325c7329e8c163a55c6f2a28dbe1948ea971ac2de2a69b2217c828a0a584d9719ca8a36f866a3aa5c6336f86527155c5f42f90b93f6cffe42f8fd9716c69a0a59b21715ca8a37c9c463aa90ba714d0be4345c4f40c90364295c4b4338fa1711cdf238f5c4309f9b213d9ca721c2895d3c9c0ce3d990ae3c94b5b2d68b5626e5c3f2ee8cb170ece1a3738ed570dcf823d443672c080760d95c332c789563695c2f39f8b123105c2b2d48cb1709cba21155c2306a9c1f02b89b93e5d06a3e55c1b2cf8cb1705c83a3d45c130d6851634e84d93f1d01e3f15c0f1d587bd702ce7e1905c074e693160c79445700cb422b74beb3328be96ffc75a013415304681516fec5c22945bf73318c316fcc9ea26e5bef02289560975b6f0229b6d6facba230d5be70b982e20134f3342c8f316f8cac632c5bdf0b885f13c3cf0e0045bdb2c68c356f4c34e6f45bd70d3808614f83856f4c5260e15bcf20888122944f8342b8f81422ca4620c505f35d82363a7cf1a4224beb2e58b2a2fa8aa241790ae40f4e8f3a38a263a7473b1b9873902fc0be26e508741a90856f2caa23da90b2410504b42b8f653c7caa23c790496f1cba62ea8a516f0cba232c5bbf16582516eec34e2c88d3a0e1801e1365bb734e8d956ecce6a3654f7b3da90b23de5baf1b9808e2c987313ddcec63c14f471b9808e2c987353c6cf1a3d1483b42b8f7520bc83a288882d6eac7d620c50634188f3b4078f39423cf363efd08e3ef4f574238f55311c1262ee840530fcc3e2aa8c45119c34602784660e54f4f4338f4d6e9cb0e2e441bb2c58e8906dc1b600a81b96e8cd3a1478d9d6e6db9a6c05b9f0268b320e55b9b6c18cca6c25b9704c8a516e4cade3208c396e3d09a4278fa96e2d0a23f8d07e3f85b872a49b45120c4825a3cbba32d568b5a2968e26e5b833b38cb92efcbbe1015b7f17e9b7b3888e1e2b75b776cd83126dcc2da01347c31d5875a0ec47b71f0898a1ed5b6f1b989562c787396dacec23c15b672ed8bb22945b634099b5f42f8ffd6d6c2da04d5b571f287f93aeca9626e8eba2944f233c88ff56d4ca921d487ce237887d6d3c3ea12a5b4b38383ea18c85f56d1c7522215b433868ed96cfce0e3a65b3b1f3882532fca963738e1a3b8848a17d4cbb32f8aba32e45ef2f08a5117ac5ee29385e96cdc28a0b583116ccc4960ec5b2f2c28b916cacbfe3088add6c9cc023098add6c8c2de0c15b1f2798de16c6c1020b25b172b38aaa02183856c4c2121365b0f0cf8365) (ReplayFast.packedGroup 6 0x1ce602b06481fd809ceb27498de5808cdbe807ceb24e2dc7a2a747a727289e64e247931e9879226e4b472d18b4226e601b296893d805cde278189ca4e25fe310399b1734dfe28059cd269e601713a84f264f5fe36579fe26b35f9f7e782b1804cdbe432d0ca2a7600f2969ed9802c9ca35a8a667b660071bd8939800cd5e7ffcdf27798ea957acdb236e95e97fecde27fddc4e2a7536736c8dba4d95ff336c8dba57b5fef17c8bbe17a5feb169859a0965fe71848be66b2571f5b2971e13897097f8c4e26a55fdf19d9fdb0fa85f50fec3fa2b75fd72728d5a29a9ed97f4cf1e3d85fcf2648305733cdbe73390d57f2c75223a87bd7f1cc8e3b75fc33238ed9432d0ca408426329e8c16209425b098801e0965fbf7be8855797c9c67975fbb3178eb17edc1260135fb306988897ebc1262ef5fab2ca8aa16f6cbae6f65fa734e8d9d7e8c6ee2945f9f03187b57e6cc8a21e5f9772d8ed17e4cdb23785f8f2e08b8a2b75f8b2e88add7e1ce1a17c5f831258cb57dfcdf236c8e363768cca3a95f7b42386fd7ddc40217d455b12c838a1564fcb3f28f617dccc9e3258add7dbdca27248e8a0919f6b2c587317d9c2da06683017d8c76a26e5f5f3f590a57d6cb0a6cb9f572af8d957d4c7d620d5f4f05f81ed7d2cd363655f473058c0a1cc5f432389d957cfce1a3b85f3b26b87bd7cdc75221e5f3303882820b25f2f28488017cacfe63f79b757c9c48a5a35dd33029dd17c8c98e26d82c97c7cc1623f8d217c6ca4a20c5f171d090ad796ca5a27088b61bd9e597c4c186013419f0c48197065819e01344bf02c84bd7c3c18e07f5f0b7b48e996cec8e26ce5f071348d45791cdbe7915f0324082997bfcb261ce5efb3fc902d7bdc89642b5ef31d4890d7bbcba230e5eeb1bc8d4a7245ee71ad83057b8cc1623d88262918e997b7cff24368eb17b6dd6a24f5ed726d83057b4ca4620d5ecf0ea8dd22d75ecb37386b63b85eb337c8db27ac5ec71aa9ebd7b0c02e0945ebf3868ed57aeddb62945eb73178ead7accc5a3a95eaf020882d7aac7121ec5ea76ca9ea31f488257a7ca123a95e9b0ff85f57a5c0fe1c687b179acdb237c900a3f590d643090a679a5e9337c9e8f36c8ea57a2c5e62945e877199d267814fd324687be1ed873e1bc8fd26d789357a0c03a0945e7f36c8ea979edb6621c87dd79dc7d620a5e731d0884d79bcb1230d429b04282010a3c29a0a35e6b3a98dda38d8c4a2d88bca3455b636d88935799ce5e2945e633f98de5797c6f624e87f63fa9001788ca5a35a9e21796c93a6d79e574098a9d3f6ca661bd8fda24e5e532128cda3c8cf224205e4f0a2804d792cdb2791cdf23aa5e430b7830178fcbda3375e3b2c7873174fdd3e24d5e371f3887978cc7422154da73188855366cda62ab8d9978bc7421f2884d78acaf26c35e272968d5a788ca9e6d8893d787c28a0875e1b2d483b1404c15a2134f173c59011785cdce3b55e1327a9ca16dddb763765d0b3569e05738c08e2c983856e4ce023b55b7725d87896cccb6a37a50bf25d8de542ece023b450b37758ed142bc7ca212509f2848e41426c08a1cc507f1f3887d41acc5e1998eb1416c80e29450434108d1d411c07a020895d0a3c28e01350432e89b9140fca6242e50372a69b75407ca92738501b3ba9d0912fc3526cc43e70d284bd0e5c3420e543470d183e50f8c3460f846ff1b786fd1c0c6de1c047071b787050d8c33e0d8436f0cf836d213ca86213493f246893d24dc91a24d4a9f2a08a9d3aaca8a3aa42f32a382f13abca8a3ab4ea72a28ea5216ca8621648572a18855212ca8621248532a188510dac33e0da4fd740d8fd5403d0b24034f0f42c8f0d3eed0b23ee4feb41f8fe9402d09e4024fe742790993e7d0be3f94f133e78f11405cf9e4164fcb3e78fc91d3d01e1d34f2f4078f2d3d0d06a3d04aa342b903e2a850134118aa1403d0422a84a1b4068a1925fd01225f500b403897d3f5d01625f4fd3402897d1d3cfd21d34fcf3f3874d3c4cfd61d340133c480110e6cb320d0839973bca8273b5bb32c29bb1783c51634e821615a84d9727c9ea29c9c9d782c27e0c14eb32a28eb1781cdba6c7471729d8715769c9f27695da323a9da16e8cb226e85bbb1479bb91f0c3521f044832d484812efc3562ef5b432a59b410e1c34e0e1472f1b9872d1cdc6e61cd4d472498d45087c92a08743b30d483b125ac91e25a495f247895d259c91e25947df1bb87dd1ccc6e61cc487f2a4887d1dac6ea1da44070d58405220ca92220487b2a48879221ca92221488b2a488893b8ca963b84ed32a58ed13b6ca963b644db0d684d96c4c35a6c4430f2a6830d0c0ca9a0c043072a683053b5ca963b54edf2a58edd759c69a7595cb33709cb16cdca9a6cd5e0309e82c90c4ca9a0c45dff1d589b977ec8c22f69af177dc75223b87bd77cc7ca1fd5def0629deb0b786a20c2ca9a0c25de77498de1778c8fa1ec5ddf2988df236c90b9776c26e15747172478d861c55dd7)) (q (ReplayFast.packedGroup 6 0x74ac3a62d75d272409bad742cdf26dccde27498ea5570ddb67d255bf2d683b156dc9123d9890d56cc88622089b229283113d9c9ea3d955af2ea87dd550caba2e44df71a28df54d9c59a51151d383a91d14aed75a0ab987142cce0277490b14adcb060f551d37728f61473e07281b9d1a2579ca2384872a365504f07b80ee3d8e0ea0c3830a0a49b7137de0ea81e818a0a4830a07b82da03b804d36dcfb63b74daf05d818201347a703b80de01342271e9859a511859a1e982265134bd332287ce347887a2df8b8626b9f952a8dcb62a0ced674a8ed9089d3661e9859a089945125edce20f542a738d81427cb42270a98a5a089a0f61e9859a163897a40a8fe6742942d25ee0f60cc831e27687a61668a9e73b888e23088aa25e943e50d9b524e6818e496497b55092ba570897a56f42a71e9859a51042271e9859a510a0f6276859a4d98d9a1e9858e29682a6409902a6d79c5e3f98a823569d0a378893624f8dea47391d256c8dae36d8db208995b63bb8aa21bd877a56b9afa23f83324ad4aa32bb8b7241390522a88fba37d86fe2f48e352a0d3661e9859a51442a74d987a616694521e9859a0a9944925ec10a7c342a7356a0f62768a5a16687a616382a624d9b5e4259e0650b42a7356859a4d98d9a7fa82a67f598d625e8a810a9cd5a83d89da2968a9e166936636687a608982a60ab8a8282097aa2bb877a0ef83c6662995e2cc836a2dc90163d84a83356a0f60cc89da2968a9e2468a821e9859a3bb86f22239456496a05679a877250d60f716687a683d60fb166a0f716993154d9c7a6169859a4d99315822c3b20f55e57189a0896d5c6f62969b563e79e554d9c7a6166936651160f319e82de17c60bf0b78309821c99226c87b962ec8fa1ed536716687a651387a6166858e50b826e1e9859a4d994560c7833262e5e871d8818621f58bb36e87a6166939a4968eb738386260b7867a0c285f21b6815a062818e12c8ef24ff943e3ad94494d9d36657aceea74153671a4831e4e647a7169858e7a198ba1e995ea4d9a08683c85a662e87a657a9e86821936635a822a0cc831e7aa858e83d947a4e7947e4979e260b7830a82f8eee063947222a946583dca5a24f9b5e4259e0583ccd6a296822a24f9b5e4259eaa781a00e36a9d1a51f608757a98ba35a859a8218d9a69c859a8218d9a7a195ea29698ba35a891a16987a6163931a36e8de242490964299c766d7903224d8a9e83c923e078980183cc6f2169933e163931a2a0a0f24cd8eee81593424c89d2e1dc930a3f5826673660f322388ce0a69321821d3667a195ea29698ba35a85a61e9858e189931a36e8de242490a63d38f8a71d90322a7901a4d086da3bc933623088aa23688ce4c9932a48f93221f39caa4c2827282160ef0c9923d4d9de8657a98ba35a85a61e9867a19f936608a831e7aa93c54d9c67e62e95ea35a85a61e9858e4d9931a19f9342378909271d8f8a3d3867619e86463ac8eaa285930a4c482720bc847215760df2b18d9d815c10a8155eab36ca00d57ac5a67a195ea4cb831e19e93b157ac58e62e9eaa57a9e86169946a4cb831e0cc826e4ec9272837901a54160df38386260b786da17c830a3bc84b2056818a06394fa50594de3adcc5e19988aa3ad8555826cef271c55eb36a9d1a57a5eab7a1950262e85a61e9858e2988d5e51a917a45d932e0c7833278193b249c90a60b7a0ea0c1830a063817240c899226c8292537804e2a788a203b888e22594ae7aa94c962ed4fe7a19fea169a09a83798ba54960eb0b5828a0c158bb1898e0e169933a1639476465859a0cc927e406831e4ef82de19e9c6a0c28abe2b1952a062818e50894ea330866631a98b9837c5a68269fea1668e2635b8d9a62560db36f8555805c4ea1555e8754394f616987a61638d6a835822a837a0da51b93b636e901a5459e866d790968055e8724f8a027a160e73f286fd836c58e836946d838c90208060df163946e835822a35a9fea166a0da46082de19e8e0e1899c6a17c8d3a62560db36ea0d608a9fd65445e1f0b59e1d835c5a64cc60d30a29cd9833cde23e98e45832c3ea11460c729e8c2e3a560c32dc80ce3cb905582fce1a7378ed582ec2d629460b721a890d82cc89682bc7ca21460ab3068e95829c3ea17a60a338385f1827c2e2136609b53f822a4ce609735084d9793c292793609319e86221b6608f0628309822c67a1b6608716385a64c6866a719855e3ac8a160e28c4a31782f24c4815a19d84ad820db020ab83d25ea607f36e8db251f607b1a2818a0c36077263899272e5f5f7d78de581cca2a28986927b5a06f1a48ed5748ca86748606b3068e8d819c1a60c260632b18c39817c7de2944f573d58f35816cbe639060572e389021ed55c73578d5a571604f3068459812e04a813999210997d1814ce06367604f10384125f9604b63c97be10698e1811cabe367604367f980210699ad80fc08680ecb220e160372da9d7d1e9c9d61e9603305682f180bc08a) (ReplayFast.packedGroup 6 0x238826147dd20622588b647d520748188a247c42631b986ee09861fb3fa902d87dc6e61ba810627c87b1879c8f21bb86ea7e661cb19d86d91f6c17a1f6887d867e14630c8ba63b4615b2708a9d78fc8ca78f60ef3128b623445e272558735391c6a67af4bb32cf8bb22b74e3b38e8a023915c7b2759e256e7c1262eea1595c8ca9e71e8ead5bec8be57f4c870c9924531ecc8631e8add5bcc81a6eb56d70c793715abc01600681bd3e1c31e83b406316880628674f1b0d6835617e43430d09b9d0e8c3a2030422f26a89860b240635c884de2a696f25a0a1e6143853214d96ae5b596fa018820634b83e63e18f1a872822d5c8d7222a6939287cc32a4fa56f31b08a9614996825ae842e5bc970239c8efd87bcd2e0f961eb5a0a1e75ae84265b761c3019a1c16d5c9de6d561e33cb80c9877cf2e3d761db0c69391875c5363a461d30c99491873c49e2d48cad872c3360c693b5871c066044a1c3865836d867e19e86fd49286ec31e4c761b70c7933586cd33e4f0831e544559f197866a56761af4c4831e4e557231669721869c76e241618f0fa84455c8e18e18a837211185d286997221b196dd86ac4820f561a786794920c7a1a3168931d867ca9a4e8619b4ed833a49361930c8832a49d618f18aa18e161a191863ca3628c85f15c8c37218aa18e5c861973d58145864ca3628c8a962a686be0fa85f9863ca963bfa04e3c1616f11fa16d862c09a85e61872a58f05860c0aa06f617f1b08f05027c09e11ca17b2cd839585dcc062b761732dc90163dc616f2a48a9a049a16b02c81bd859d392858d30e0c793e9423c12611f8405052c06a1bf908e0525f832e88b5233c886a7e0615f0199b0d856c48a101608f1a2a08d855cc6a3ab61531d088a2213614f34e84d96cbcabe6cb563758d962e2289641589c8c2589614b22688a658a562722a88ce589563722588b658d61472e88c31320cc821d788791c7ca721f388e2303871e2095ebb29e9eb9850c06678a613f27488a22a7613b08381220136137274a1332988a9d2facae62fa612f02ca10d7cac9de2da9f2984ad0da4378ff240c884a25b8a9d03ac9ee03a82460b2612727488ce43261235f998f210b99f5847cbae2c6843a30e515b4648b6a456611b5439fca4ef5b7336c9b71844d07a40b610b29d8a7a1ce61031db8b916d5c8b66d559bb64484266015933643842660058eb2c8853636758e767c97f610999015f5d8ea63997d610597c1639c42263958eb605993210499b95f7d7de106842663a57df5f7840e5f160fb006803a095607b005802e0955ff727588c27fe403300c80363ed58e710b98e506eca7636181ba72458d713c98d57f3dff63795fcb0c793397a5c03a0975e6b5f8841263b44bf2d484bd798c7ae0f487b10a4c29283e5d1b29d8c0a3618e894d9cb8e7f242934d983320a455932978a9d413ca5e2308a9d2cbca5e22d8a9d066c1a2066804d0a4c59a0a492591d3c6e22cb874e4158b713adc3520d383d53aac08625a4293166944e0a4858e1668dba50b4df728a9fce25947932d8a0850a4e102166939a3aa8226169859a163869283a879226489b226d8292746904e3ad9cba844802603b8df647383d60eca10e2a99f4a728808a72451cf021808e2574eb726489b226d904e0a48eaa1a482261668a2628a8a7281c8ee20c28eee062818e3ad91ce44d91d1473cac22b28cb53adc0ee8428eb68218905413ceaa1a4936627682261668b620f2904e2898a2a295a0723b8830a1b58eee2cf818a063968e32d8aaa2b38aca2e88b92474844a7a5888e2a7a04a40a9e62564504f3aa8692746a0ea08985a61669cba844904e2c2872a724504f089802637d8692746859a473808a724904e3659f4a0638abe2b1a06e3b88eee32d51cf1a49d1a728895e4738d961c68eee2af8b9172ecab60088ad60948d9672847933aa8692089859a79a83d21e4913684447931a4830e063830629387921c8871a08089063bb8cfa3b647931a4830e063830628aa07a24782021e4898e3709c922c295ea36547931a483062938a9672e8ee21e48eee2cf8b92845caaa32d5e6b1638eaa1a4a07a0c18a4e0c3817e843818e2928a2a089859a44da11203ba10a3ad83d60218376257898e27a9cba7468eee2419e6a20d611344e91d1843c3b23728b523b8610b089858e03b808e1c8871a0f582020ec890631f8eee3b64eab166858e50b859a513826e4d989da1668dba3aa94553adc0ee0804eab3aa90de40c859a44e9136840939a4d9822619e9cda0b78eb6474899226c830a514818e298943e2a7888e2289e9650d4eab166913a44da1024e693663ad8df651493fe37c86663aa5dd71c2a0552f4c8e22f450b377590b234661073a590b23a461034d985a6166831e4c54a07281884983fc30e29289b22225faf7eb85f183dcd3a820cb123655f977249f967285feb7289c920849f9702282517c3ca2628a85f579acb1a30d8c3e2b19b1629c881a3658969772c9022e387bd))) (q (q (ReplayFast.packedGroup 6 0x23fa3d6357946e4cc864e6e39dc637789de8fc5b8f1829b8d282ca0a35786c23c28d9a69c4a0b8648cbe0ca94ce8f5a3ee27b860a357832a2a3946e5428dba19382722829b8e3779cf68fccb628fc4a0b29c888e23988fa53894b22778b6a1d0a3ca7d790c228289fa38f63f352c870a04187b58f5c32a8f563ef0c6832a4cc63eb0f482018f9c6561b24bc71f484022f163df298a3cf2759ff93c8cce23c8885532fccbe7cbc32a51159432f981427cb994132fc32a8f382ea0c6a19a4cca3d651b864e32f950a8f79daa52c63e32408c8a6e1875205e81861ec871a01363df193860a35789de8f6db8e7714cbf1828d5e2f68cbd8f5c31a16593318f4c3ea11363cf0ca95118f2cb6a2778fe637a897673d63c71bc87b58f0c21217f63bf33b9f3d8eee37a8ec63b71bda3b32728a6624d605b0a0a345595e3aa29455cf601978207198514d9c10e4d955c759595c65735dff3749dfd6ddcdce1a79f3d69fc9de6dd594329b860e81658bf69f98be13b9941595c4de5718d6a5954d8b3628d822b74feb3fa87f58ebc39e0f55b7724d90026d78fe24259b758eace1a8ada38317da0072f087dd3c4cb6a3c45bff1ba9bfd1b8c6e23dc5eeb2998b6a8018fda6d789764259cf53f7ddb68e04deb3f98fde37a9eea1e263a737386b23b863a32e38d158e7cb062e455ef197864e57b4f270d0809a3c962cb3808ee68b2a26d754ced67548ee18e6cd863098e998e5cee670e63933618c0a3a6638f2da88ba338638b3808ee682a6387226816a8a963833a58e9235f9b258dfc10a1ef637b3fc90018bbcc8a8bb63772b58d958dcc20221a81ed8dbcc122c8844d7d5caa67d5636b1138d0a08063272ac8ad236562a32a9a325885cac22b48dd68a84b472d18b913f3cac21ba8aca1bba215028c0a23f3636708081ee8d8c192241635f2729ed9569d5ee19895a55acd6ca5ac84ee5c25eff0239efd8d6ccf23b44a1b4028a1980ac8ee80a6357021a2fd8d4c8ba763634f34c8d962a98dd58d2cbe205097f98d1c75a6fc60632aba061201c34e0d584451ffc7fe27f88058d0dc7679f633f0dc84598cecb266f563370848512136633308485f18cbc8622944fc701d8b021c08fc63d7836618483698cacbae30c63272ae8c318c8caaa2b18d958c7e306820622337ca2211a1c686785631b3738edd888e22279263172618a518c4c39e127630f34ea2bd8c2cb122c589698c1caae2b18c3184ac7ca2258c6a84a8eb18c0c89656462ff2c683858bec88e0805f1305e9f118bdc19207e62f30fd85f5800cdb280062ef23c88818bacc9206488818b9ceee1b662e30fa84a18b7c67e6d05f9f1bc89327e762db2758a5e35a9b61779cd4a77950671bca05531bd06631b62d70e084598b4cbfa2b762cf3569b618b2ddd23a55ef31ee9ef21ed62c737c90c98b0cb1680b5b6322d86f66d88a9d8afcb2236562bb17a856612862b72a58e1a6e585f50a9dc5e3e78a6e2f982a5837caaa83752e322d92e18accd6a24f62af41182c938fc60a3578e3d32fc6ca32f8e398aacc628a98f2233762a7318a0ad763dd8e3795f2f2809f2d2f3cbd62f3900d72dcb7e2e19cb5577cdba36c95dd8a8c6ea24889b98a7cbe2337629b448a2970ca9189780c9ee08f9e018a4c89222d94e18a3d1820ca911974fc9ca74f619b864a1998a2e28a6968d06699628b3438d0a693628760984f26026283131821d89fc98226782c989ed80224c97b189dda2a1089999087c27a08743a3060875a0e8587f67a99fe24c987d760c98a76062731a98e467549f3d89bce023238ee63b45d3727c810e0b252f32729d350bbc8ca230889a4bc40d745d917a01340d336c8fee0bba24d000c0d200080d5377cdde25c8de9715cdb229b8d5e1829c5589acc5a899ceb2747a0ad74fdd3e37a51c72728d5a24d8dea1e4c6f21e451c347091c601362630a080e60b25d6b2778a661bd8d6a75a625f1a89b21896ce021ae8ed50bbc2ee21362573738dc213662530648caa221624f2a29c76401a24b2829e7d4d4ca66801524b0cb833649d524349083220ca9249490d3520ce9241742cdb27425eab2759ea973cc9d273c5ee329e9ee1788c9d67884fdb2718fd96ccc9d26cc559f19b959d58dd62658d614b22aa14941acdbe41a62470a283017f7c6227f74f132799d991b8c6e23c44fcf1b88fcd856ca5a8565e272c79e257b9c2967b943670cf8365890cd3e2b18abe32d8d423b8603f151a03d1c5c9ea1c5623f3839d1718b9d1588ec4ca72c623773b88ce40b907a33962333728dc272d9c823b65bf32479bf188bcd5a75add6a24d622b22887422125e7b294812a79e62270b78a9a3838a7a294621f1b986ea27aa21d888d0d27178e35887c10a1ec61f723ea1f5886c6e62b48ab227b895e724824a365620f043a20d885ccb222262132938e95882c5a68825ff72979ff5883c6e61ba89f21ee620b462831e44362070d797d610a97dd880c5da29461ff37589b9481ce0e3a54263) (ReplayFast.packedGroup 6 0xe2827215743938fb832a16894450b4c102277950a4629182461917e2da85a2511859651b827236e864e73d909242a8f8a3ec855e15584b212e84b642c8632433941a8f9838e0e484e628394ce7ba82d253d4a0f080888e2398f2253842d378089ee29d891e73d90a241e90923d38b6a3808a962778a8e8d4a38e2f28b962f584723a582f20b38a0e0b485f27d78f163b0873e0149b8226e50cf1a9900542cddce1b2500718ca0a53f5c1028d94f930229e252f4c69e0278a8e8fb81020ca8bd25458db21979006165944651b82723e494f64bc9d6a42494ce3d39c7623f9e7e07f8a1680c4f9304089de1db89ee3e4874253888f29074f9329d8db2383a24e4248de63788b623529c92728808a7d18e9a18c8f92157838a8ce83d53e4cdb23e49cca3f590d68925007168a3ed2f4ce0e0ca81022778a8e0ba8ee68e59d76168a29a8a3944651b941a09c8dba8ff90b253d891a4bc9d6a42494ce4018bd243350b33b995ee23f90b275c55ef27b8a763b989de1db94ce7db8d4a42c9dc622388f242494e23fb9e2d433c7425384b3b2da9dc1211c95e78e9ca11d1c6966d340d3277874203446e336c90cd05dca7a30ba3f9027e3ee7aa832a1d185a21659ff257b869e2a382ea545944651b827205d94f624689ca4bc90923d38f8a71d90061579e7e3ac80a62ce8a160bc88461b8809d05dc5960418a767809fd605d86be76a8f066874177460918a04183a205d600b4248a028d04ebf08ea2811d1c32a8fb9eaa041869e2a3859651b827236e864e16894461d1941a3af94f64bc909242a8f8a3ec85568f984e674fa00a5334ebf460918a0418a767809fd63af9b830a0a0293afddaa29d9fd60419e021c591824628a9680aa3463708ebe23b81867dc9b853afd50a50694e23188ebe6da9b8269b4ebf6878ebe685602b29d891e2a58e0e6f9804e294812a07b474736e918246281060a881c211786a680a94e20e8a1a253d891a27292f24248f8a401855e1d1874a0e58f6e3cb80025d961a30418a767809fd605dc17601343a304183a17f5c9f2091a3a50e8c2820e85eab0ca94b1784cd7e7c15dcf51186064fa5d871d4a251758c35a0d585e9751cd7e7735d3f23e82016e2ca767845b333639d61471dd7214b9c7136acee63809d711dcc192324901d1c3c78a6e29cf51a7ca0a527a1ba4718d5a29a8a0a90b869e525870e5209cee40a8fe66cc470f35681061659fd6516469f86ea42e4718a0a1a7948216894321dc8596516469f1a788fe86ea42e282915245291c62728d5a29a892e04189f274f945a0a1858a0b28d9a0889d867519eaa36a9b5e52890963778b621ed8e1a7c1870e9095d3f3569fd5471ca0a86e948e1a79d3e4718a0a90b94962758a62868902a3f985965168dba73c948174fc8fa74f61a32a79cee2239d3e52051c71a788fe74f859629ca21a2478a0a90b914a51689d62988dba52085a250c8d5e771a3ce42488a271d948a4718a921f38c8a3868a528bb9e360b982e202d89b203a804d74fcf66091824a74f5f7f307845974fdc9e62e9d3e2c2a3751c7ca921f3871e3209b7a2949e866f95d3f27b8a723d9870a041823e1ec9bfe1f5a41171edd8274f87b1471d45a74b94a11a7e42e282948690d9f7e1a7a1a22828a62275948e8b3949604189f22308a9e71e902640a82226d78fe647182c91a7df7e282a1ba1a79486523a2ce5168d5a0419fd736e9d851a7e1ba7df8a0a5218a0a0a18a62275948e8b3810627c82ca0889fd6751a37a1a762cf29889d6523a2ce52061bb90da1a3282931d7dfe42e8688a0a2758a6286e948650c8d5e9108f0a52588c22a79022409902a71d9c5e3f99f7e77194a270e9459910cd5e27b91524528a6227585965168dba771a3ce42488b62259c76520948a74b810691094a1911de0201361a390d8a0a8686443780a3e190fcb162c49c9190acd5e771469f90a897636a869e7cf8c4a3229ef6522643b2298f231d0816a3188f2190dc31e90b64332798dba7d7642f282949141fc8e641f642b36c94a1909cdce1a7a42586eca0a86e64277209f3d908c31e4db622f2ae8c35761c9f229889d67f5a22e8f382221bc888e76147732468d5e29889d62a38771907c102080477336e8272771a3ce88b90921dc9005906cdba8f35acb1848bde6b24da71d08da5905c72220a63f3184a3f1904c8fa1c28829707c0b670763c78f189397bac8ba7ba640f16893318d4c9de8d44a0b8fb85a2282640b23f82018a0c2e28a0417705d81ed901c8e61f6640323f882d754cdce1ac9d518ffc15a05a81fe23c94e18fec7ce239883174fc6f274f63f72c0836d8fccbde38e63d752b88925375403195864e50063bb1bda3ba7cb63a71c6904647380917cbc8927c55dcf722a3a562ec70a04198b9282df2e0ca8a0a5445b8f2298ce1282ca0a8644cbf2658a51282ca0a32f88fe6e3a3d61828d5e0ca94f651b89ca29a8dba88b9dce8334cbf0ca8cbe5335b8f8648cbe0ca831a5338a0a)) (q (ReplayFast.packedGroup 6 0xb5c2d60c0593f0a0817e0c0537704189f229c870a3d988fa7f587b208f9e766ff4e9f226a26935dc6ce16a4233081893234b82323a78d754d1c2323f0cfc21c152437bc8915321d2424d18c864dd58b762d993e61b84e6649593f13e84e262b58b764f98b613b9a798d4d7a21e09ab1148c5226c463432c28d9500bc02e00e81b10e8c89a0e8633b316a0e18bbca5a29794c9877e1de0d962cf2d88de58accb627f3c9d67f362af3578dba8f762a7357a3dd8a6c6aa0b79ebe6d089b66e78311713c9d62da9cee7138dd98a0c92a247825d799ce8679962636968cd2692625327b82468ab624b09f9c520c081fe0b59d3988ccaee0d086fe3ee8f69848e12288c56571aa82de3868a965955e270b78e1a72b9b9e17d5d4f27b9d4d5c1de265c162470629d65838cfee71da0e1848e2465fe8426848624710a842e5f9623364197be10ca12187dc6761a585a9832c63283261bb0838251368c91e2498da1868c65a7ee617b1b0809d84ac29216a60e3215885225d9e9d829c4ce159804e0dd83d5826c9b20c0603332495f9216ceb274788593c3ce1a3b4413b1b78f6a3db8fba3c38f2e1bf813a033602b1e086fd806c43a8bf600f02b80b626e82c216a5ffb0709c7a57f88d65874bc32f084057fcc32a4f55fd308985a97f0c89a8a95e2f1899e2d788c68e7885fa3270a0196cec2e26ce493727089357c1cdc67c15353271935172ec9f28985c6b0b5a245011c04672e4f1b272a00d320dd6271a4c77347881a344469f1f38e0e3c68c162388c763208e9a2c7869d7e6cd0e340882d7dbcc1e23d88317d7c7561eb5f471a99f3d7bacb223685edf02183857b6e03e8d58e997aacb123685ea71bb86e620d5e9b37c8e4178bce0e8265e2724a8926136560332a95f93f4c75e21f473b3f4873a5804fd32338fd1788ceee7f04c773888c7632fca921f388e232f9e3556ec9d656e5d8723b9d8504dc7d604d5dc32489fa175ec41a66c5d771d989b971edc7a4b088da5805d5f20d882e1f38911739cd0a8d65c7b23488ce4b45c732989c456f2cc1675e5b4f30588f62095b3b133821d6bccc8a3c255fb06488e657dc7ce22055df30b8e99575cd6a77155bb296a2b13f0cf423f04937296893547aca92757514f1c8895d320ca921f388e23209b3a3038bf612d51476ae8e2e6bc4deb3ee905131bccaa2a3c7ce2379f351f6c6a62a0479335aa3b51a7ca9232084b72b79b7a73941f31f388e27e640a723c9f99027c4ba040809e52480a656e8c6e6d387920279496233948e51694322968d6a90640a756e8c6e1e4869e0298a7a12e809e2a389ee78084b609187da454914a37a88e61f39e8607c804d37ac9de2a3945a525948a09c8dba2da874237a9f5e40a89fa73b47db233949507cc17a07c44b778089ee29e9d826c69ca6257826635286e61f6914a451a40612d5147277945a525948a36e8b6a1d09ffa27e9f5d1f6c9ee25786e622388ce1ce91ea1f684b51cec8ce1ce4c6f90280a52f5cb6a88d479356e9b4e029879223e84ba0418bd60278c6d3f4c8aa57d4c6f27c8a8e50c945a523949235a827236e89ca2969eda3f482222d89c792f5c4ba029809e1a7879287d914a2f540d31d789b9029c09e524809e52195d603480a6027a2da52340d3027948656e84ba27b869e29d80a602788b629795d657e95de2758a9e40a8fe64089c763e28f4e528945a453914619a9c6609c9dc63ac855e2858a1237f8dfa8f28d662cd82f2034900e11c8c6d57ec9d629780a622d8a9e12e809e1a795ba40a8e023f989ee29d876e275945a36e9dc673c8d4a5258ee67db55d70279b4e50c40a702780a652443a33169ede42b40a70e88792027948602795ba6d39c7229795de27594962308a9e408902a3e29c763f994a25169432453914609c866a41a9c66771a24e1578eb237f8dfa35980a685e8b366f255d33529dc556ec59612e55ab297a1291e4c09e52043a3027949202784ba0e8810652043a30e8809e52143a36d384ba0279d7616583a256e9b4e027949623087920889dc252347932758a5e2308a9e40a8fe612e809e74d879236e94324bc948d1e4d02a3f990266d795aa5758d6a8ec879237755bb56e95d258095fa36e8d6a7fd43a302784ba75d859652084ba780869e29d9fd627b8a5e275809e5259152516914a2308dba2a7902240a8fee3f98de62d89df6522a38650183a280a5dc3788943175dc09e838948174fdefa2a75d1b6f99e9a0135c7376a84b96e0cc5a5225b4f16884b957bce023b99c7118fcc2e18fa33d42cc02201182513c8ce023b99d1a1d14ec33529f91354c10a74f4bd729e88fa0429c9e1c28d7e1ed8b827a99f8d2f4dca225a89ea6eb4a0f1bc9df11d1e2323b5473b2289615193cb161ce44bb027a1bd12dc9ee7cc895e1c8804d0e4c212021825d0b4cd527f4409f027869e2f4a3ee0ca82d25428392137951636c865e73d909242a8f8a71d8fb23ac90b23128c5a31794e250681920fa8746129946e) (ReplayFast.packedGroup 6 0x215d12245491722158a9a928827e27b9c5a88551f729da48945cd1f6215919a45c80262b28ad201280422b08ab200d9dc23bf8d9246a91a20358d5a74f845e31a8cc26c264c331a865a3ac5dc345486ee248a22647d885646a91624668db245ca3a674fc992897913147dc8562a69152716a21609fa4a1215c2de1b986ea01080361aa8e1a7708a569309cfe0c2899226d815a7b19cae89c8f0a3128cfe06c8cf633b87ae900919a275885647d9d3d932c6aa0b79ed689c64c31bb892288991621aaa0be45c919a275a3024088fee225815a82b8c4a47ce4c272b485745c91f682b88561d091f1931dec6930c9b673f64bf2968d6a8f364bb3168eb125cc896297897225d8a9e7be90ad92dc1061ee64b333c8cee6924ea73168dbe3a964af0ca9151156c55a17a64ab40c904d926ca761b98026012895e9269c91929cdb28f3523b4898d5a48e50fb0ce90f9928c336443649f36e9cf190cc26e90c649b3638251886c27e8856207062958d444c33644450eb0ca833a43a484f29ca21911bc8921f287427cb846e21351bf0ca91bd11bc47211b99616d8c9c26d84fc38818fc1892e24a63d64970ce9271922ce0e770ca9a0b79dc191fc9ee91f635f28f8a3226e62d303c8201892d7ea1049995423cbae423621328aa211872ca767245fef189862230f5fbf304a2d178bdfee1018ac61365b4b29e91e93a7e13e1d09fbd2ecd3fa2ec93f66d293d63a7a49275cc666755ddee4f24e9f77b8e0e71682de736867a189a0be4f4899e17d815a063817236f8bc24f88e9e88993dd6d2db4a194865a4f4a2464f25b4b2ec93ea71693d277b93ca41a8c5e4368ff20cd930e7ad815a06393e222a8856214896e28489fe80459173169b49471c8aa31699152ece48a4fd93ea4fb9e2e2ec930e736a1c92ecde2e449912a2ec93e603a89ee71482de6c6993e7554bb3449912a23f9d9e47193ce4fc93fa3058a7a24ba35e4f58ef28928d222ec9d72346818e2c28b3e3678ac6330635f35a8a5a449912a23f9d9e4f28db2275865a8d78de208890927699c764f68eb279f9e9e3128dee4f882de32f51c74718ef24f585a291951c7449912a4718bb323f8c1629e8a4638188263488d1a2c38bb178bc27e4c39e2e872648b92293f156ac66656a648b922a49371693d1923c3022929ca9922cdba4fa93fa4f79dee4f2866656a93e20639eb682f930e19ea1c9921d0da3fc9f2d878c056878648323598a980dccba69b58ab196a035311dd660b79b763868c466e798aa190647f09289653c6cd6a36e8f1991edd024f5647709fa25d91cc1a677a646f473a03982ec92a82e45ef17b85fd91ac7d220d493f29a893d148cd3a148602b017a02924fc9c624f64670cd930d872c3364f56107189a1c956ec30e0c289b6293a06d4d1c8ea7cd422b08a95b937aca76380a1052dbcb0633a8c351bfcaee1de8cd21bf8dea2db423324c8af608182322f99345918c9ee72461732cc87820178af688c83422f8a171917ca723aa645b081a1ed915c0827da645339fa322310644f4968d5e4a0644b2b18c41150c5423656443150a039417c93201c820634b84f641764132c087023f2cfca0d9535390493513aac08e3aa60ab3bc863a82a64377b98a4e7b2642f79389b9645d916856615327588a290ba1523fb8ff240890da2a78a0279f642f2758db228489fe4325fff3568db27ff5e9f84f8c6a4088fee71d9e9e88a641b29e8c2e62c64133fe8fee7cb5d1f74790ad901c2de29463ff1789e898fec6a20c363e729d8a5169ec27e7149a7a74e63a719695a9112cbca1124bb72ed87dd7c2ca7a30b9f0980acaee80a4b370b78e1a1aa85f50e5cb362e7846a0e5639736c8eb18e3cdb27f360271968c6a36ca0258e1cb0630c637b1ae81a63b88a46293888a26c83118d7cdb28d763773898a098d9c196121a0e98d7cd6a8d7635b0d6835617f558f09f830146ed1ba2829229560c12a06c557f560958e35b957d560cd5e35a95818cbd802076977d074da0e6858cca68441cb07481ca5cf58e310898e188bcaa688b62f35d281da5eb5b676d9885e1f7626b36c92f1877c2fe8cb61d32358b6a68e600b0b683017d8c04e6f9a2f1036c0da04182ba7d85eb709f9e416d2cfee71d90ae25d8ea569dcdb2713593b37c9eb5648c2de1a89b49645e0e240858c32758db22da9c4e8028dd962cce0e18c8e9562ac4c217f589f3038add61ac676101585f3b1849a32e585b1028c395f7de421af56fb5be92cd5f5d7d6864a1d249857d786693a15eed7de5ee97d613f84e262a57df5f7985a64e84f6645585b139850264857df616985e13a98695f5d7ba62784f262c57bb14184fa13b9a753f0d7d65f7843210797b904fc07601b98c1004c50624c833e2be86de89a836e04fa1de004413f04f8fc208d626b24c8f5a877cf4208d436b2bf850601b8369819c05e87780cd0e5c3960028345039c9f26ff804e03987b17f5c68a8195ef31a495e979dc18e23ca24969ec1ea)))) (q (q (q (ReplayFast.packedGroup 6 0x42c8a762479f1e3a58bf24109dae1f7a05e294801600780ee0f58b5a0a782fa1b6484739595c23448b4e2d2a35d175cef29728132812867218d9f1e974822688f90b266e8a762fc8c0a1b6a12a62d9f0213685d600e801e0128e0e21190421f79d31974cef247265cb3bca5d204c86729729bba884a5c5974e5ca2c8859a0e1807e009834e18d8ef22fc820208983b633c99ba9678ade973c98a2638b5d972e5ca1669ce1972cef23a3a5be14ca355971ce0e17e65bf96682255b7c6ee5b763eb66897f610699f17f8d9ea5fb841a666463718da3e9795da027f89911741c6ea1bb887a21551cb0898a76481463734188fe223813219c841e3bc8e8e35293ea472930d04ccef204ca5c618d9e563a38536741a5bd971c13219c8ef24818a767f441331898131970c4c66f765bf848a165841e10610165bb21e9f6b6e78c922f0887d472c9da4f493de564902a3f99e064fc41333bc86da7418c162fc986a049813207e8902089859a29d91ca395801a04b9e8274c8845481c6264815d073068ef262c8a7608949c729989c5346cd1a2cf8d2166eca763818d7e3a456df1baa5ba21556d366e9a01472de8200e801a29d9f9696689ea7da50b30d691ca42c98b531ecc922158c79410c8f241056835b7968210696d119cc67274163e7247a3e5741cef274165b74cb93b20c794f596ce5b24f14e5f39f8e5e96d65bb23c887d96dcd4676b65b30c7934196bc1963d865ab27ba59d969c8ee76247ff22e86f61ff65a32758a9d967ca76738a46e872659b29d8969965d7b2108988d964e46e724658f21a8aa1706d91266c841260158e32e88cea7064c873218417105842e63844175ef84165f45e970069e95962c07a094605f7a0a1ba81765873288dca7d14e133848d323b865830b785f56f8cabe6f8609717aa09617d657f38395df29e95dd95ec9d677144cb1328d4595dc9f277d64b706381f96dccdb2275a3ce2809b71804c652804590709f82c9321d90666984125fe431b321831a92d83320c5955592dcc860cb831926bc9ae263a4b595ce17a4ed656f1018bc20b98a5195ac20e18b825d8ade2b610165670ce92510c6cc8649883360c6929d7a4c6aa7a4656304981b1957d3322309335956d3364c48c624ca655752194ce0cd9325954c46a3c9434704684120d1654f2a58a9232e654b29e88313c9c0563c9654729c91e9950ca7a20a4aa32158cb62a88cad6f5cb1a1109bd594fc47e07b653b7e58259385d1ce1164db73848e167228db594dcd5e84665330d483561285c833848e167208db57b0c0167b0652f0af81ed7a0c01a7a0652b77093a1949c31649d65230c793c1947e43e3448b0e2c29c917b9dee616a651b26b8edd945d4460ca9399944e3764ed5d3b74e82c9943d96a11c99f94adcb1a4ad650b0ce9281941c652940ddba791419f1a8819d93fc5a286f64fb39f9e6d93dd3d24fe866a4e464f318a93d5617c86a33f985d93bcafe0db64cf020864d8c5cb322dc5f8b2cf9f8988cc78288c4da314b8da17e2c9262488b067e262032e88cb5368ce7e3685d33260a315107dd3288097d210797e5880c432108999174cd7fa669841a67d4da32c48da158bcaa62aa8cb158ac8d2236962d06ac03601081a9271c9c674c52df58a88ca23092dd58ad2da2369629862c9ae3b3887921bca92265886e2945c27277a0013deccb270f9c250d1cb9e11aa18a3de8345177c5de8805c033719c0189ed492492d24a4cc833a48f5f8789e97ed7a4c2de7e1538b29889d64e29e918edcd5a8ed47db1e0870101bce1a1f6401301b8011789c6aa7896233017a231098ca7a09860e701da0e5916c1e6933641323ea2d1417cafa41755bb1a495b9841cef284163e301da4116d8ca5e6d847072c087056f6c43a6f663ab13da4592dbcba22db634334ca341784ce1e7844fcf3f38855801c1328014bc304c8bc1879e1e62155f9f879a3e1273c9ce7e7469f288a3a9098c2621a762bb1a5a2b98aac89a8aa624f36ca24d93ac9e674362b70b9a2b5797ca6679755d727295d56d3ca7a6d35dcb0429dc9784cdc6784639329da39114fc53e02182511c1c0761c164e7338a11285664e309f80ea4745f073879f05839cb028398365937d2820cc9511936d50a4cd833249e64d751193160cc9259657c4ee13d995d453ca7245358d72a68a52267830561bd8d661b52f722592f5934c35600680420498f6103ec9f203e82c9933c1da5fc63ef5f297fe11c97ad8ded96e697847261263271419a7186fe3268fba1bd8c9d3a24c283364ed629719e818e82f593b1969939885ccaa8de50ef3808ee63b64a0b0278a0a43b51e71b98d4a3578d5a44ea47e45e48578858856882a4ae47962178a58855770c09e5f54857215918974fcd5a742485744888567409d3d151dc92151895d74fdc5a74f859a7f45d3f7368992716867a1b9804a47d91721879d3e18786e62599c921449d4974fdd3e14e895d74fdc1275251731b9802601282528c98965) (ReplayFast.packedGroup 6 0x7381494b6d2da23092e1052c77a1fa8aee05252db4bb88ce4b64fa730ca3869754e3f3e98e3d97ec76e242497b042a0562e389797c9c86a7c965f72f29e996e0db82528635305994898bae3526b1614b8ba8c5a317941158ce14a58c88ba58f41630279499057c15e058941197cd3ba4ef8b6a4e962eb548942a31894f1596d3b6770950d592d49a3569d39566ca6e7a65597565965a8ba9649565e5f25668bda56563332ab8ac630d61bb094a1ba8cc586b1f4986a72065f32f78be659164bb57e954d91bdc5a86f644b2aba4494e3c9ee738a46e91853871999e454e0d3864e38be64e053872f78be24e1648713d8555770c2ea7706453736a0d22649e0e7e560176dea015899c3ea834a095824cef682460ff31a889e059a2657f5dc5a16a468b1a29fd6069a0fd911c42e699636736e826e8d95d473619d458eac3720f5636719285558d6d9e213b99113f3c6323069b3d08cc85606396de3f3419f0b7819d01cc07208c630f03aa445877dda608f9bfd142cd5a8f6438f1429e1d09dc38e09d5e6b3169e6909dc27615761a3194a4b9829c64673e6047868865a76e60170fe85f57ffcff242b5fb31f3a3a56d9ca3a6d9469f292869d2f1ce222f15f9f2a9a04556cc1a656c47db2bb87d978ac9ca7ff4deb1ba8de92cace1a2ca405b0169e29132ce1e1325e63147a30d74ec226523514f27b914d31fcc7e31c8c8a2158add3adceb6829413b0158139311c69a3115d1b7589d19730c9ea7e74a0b3898a0970dca928775b672889b651a7ca3a1a745432c88541686cb1291459e70d5a3653b0cfe63b059c71c29e6163dc6ba2a04dd331aa48693040d32a48dd203451f7473844d039c7d63d9870a23d823e0394f230b78e1a1aaa35a47d8f21552c7ca730553f09f9c5274e4deb2ac8ad27ec452f3b98de90dad9e614b8526142852a68698f667198828ea9c360da4db71ba86ee8054a8336d8a8154cd532552953d827c85623c9d05730c89279c514f091914d6e3c5ea82785f56cdcc626e350733369e5241c8a12730402f00b9b358e9c6a20699cd221f5c8b72c9c89065c23e091819525ccc6a25ca3a5087c23e0875f672f69f658fec3520d5849d36bc85636b4cbf29e8cbd4d9c9f24d943833af82de09f9c5264f8382013618f306a0c954cc65a54c5fb331e86ee7ec8855817c65a19492a9712c0b626e5b5b1b29c4a930559f196a05d552c656192954954cc6c2194959e54c42d707b9b5a03b87a679382d5726ca7a726605f81786c985dc62a0dca18d81ac1a657d5fdb0b786a27f65b2b069a3f94d7c65a194935d209c63281a472729e9b2a1c98825597cd6e5975ec730aa1753f6c7422248fd95a3dec69788dca5a365d72c587b503fc0fe0f565af1aea21683a885696b62171aea216069a5d597bce723c265eb37386b68e865db9769cad8e8cede8e88ee1979d0ba3008fb5978c6aa6d0650f9439835977dec6976c6aa975c9b60c34b2b1aa82de17f46ff2ca86fd974c6b686f657f2afa57d722ccaa2159c89972c10607d65b728a830195fcac632d507f063907d29fca7e79e6577318a22992dc8c23385f672308cdd068df66068804d926cee6931643336ca1a1030c17e03063fb09fa3f98e8ce023c2635f1aaa0bd875c3d6149a1d56d4c1a66d4509f337906e41c8fee717909e2144a072a18dba2da88a673d8742424a4323fb8a058bacbe24fd623f23ca2e956acdbe56a60c30808d0a1165c832918a4a17c485b21694f566eceee931546b33499f11d1dc821d143830e0a04d489ca262918829488d226488804d216d9ba532885a169948e91d9175216c85a169948e0ce94fa505948e49c832a4ec9eb6710818e5418f0632e8c5e69b485b216946a71693b151ac5a60ca948d216d416169948e51a885a541917b71091770ca93b1216c33a36f864a45d917a49c88fe53f89d60ca93b20b7827e7149eb664f815a06394de9308c6a854a02643594ae2d88fe627c81061ed87be1c4873e265804e2168ebe1f19442889a42a5405d9f23f9d9d627cbf6627609b18ca57d817dc4a41a601722288557c7c8f68e85d8b23e9d8966ed9ba716a5b579ac8aa83859bb7f4932e16699b9734c9b20c359df267830d66ec3365235933188a299560da361e097813f2c10695d4e4337c8dbe09c866a71990d24359c5e7328e368058e4121bc5ce172a00629440b702d8996294886e56047073f2870562dc8f292d571f0639eb556cc6a232495b1570cc8a40750b30cd9105407c18e23c88824079043292a099375ca2a17e4bf336e9fcd211d93267f46736158502643440f66798fe10399ed18ecd3237540db0b180d904cc5a604c429f14199dd04cc29e04c863a30684510a7c6260a7463779a998d175c09a2cca0c10a7c63604c86723bca5ca81285d608999ba8cd859a0a490b27a09cd2361894a926829e39595c22118d120828b520bec7a60f5429f3bca5ca04ca04a175867218d822666ea3360a4971e734894a9268d861669e82)) (q (ReplayFast.packedGroup 6 0x54a9506274850918ac526093937a160c61e4df852709385821b0935e4bf8efe18a852695952ff4bf935f1688582180833677b9c5a4d7a5024c652ff4928583093862a18793d63bf8582149dcfa14985b27064583187935a093861e3bf858252689d636c8df2298860291b9dee516940619986e257692fe4325dbb4e89dc25265d5b644a4466015c6f4d083324a156238c0a13e536a412530561b240a2d14bfd0d22238b62717a5f634845831609512160824e54585824bf861e596472b1ca950d568ca2a75652ff16092af180861e524a506716946d160d2ae18785824f0832a52752af093858254b858254792ae91d8582180952636c92fe81194254bfc61e160949d4abc61e160a6213a9d2ae06992fd160cea61628581551dc5a4ef4583160a46d4dfc24e5284ea73a9937e568954651c55a31b095a2996961a51d9dc24e7561b37c8a621808dbe71ba1264349c5e995832a86693aa35493a5568d5a2298954651d862a4f48bde2f5833a517852a497554737c9545568cdf255183364c655471809c6e1949db94dfc24e4df952154dc33a4a1537f3a9824e18a93fa2f78a6254a92462f5833a530928614a937b0cd93414dacd524c852470ca93c5431e1b64ee4ea71878ea609394a252694964319dc255150c72758df2298860218a93d62f79e9a42d90c677097d671d90327a39eb241a904e312955292e95353a9c61e0939fb24918ea65165247298951a588937a36c89d637ca60e73e971e14a86461ce90c93a9dfb20938a6218094a237c862a4f58bde7a690b64319c7640c8ea641a9e46191937e2758a9e41388da73e936a491537f4df961a6ca95a17ecd45a093949627682a229886025288df218a93d62f79e9a42d90c671d90323a9906a2a7904e5229406955888e7ec436b0cd9335093c36a093862a4fc64f30cd9339862d88e68a893269853730d683562ca50370d59fb640d536f1f3a1894dad36e23388aa4da9cea4dc64e722a8c62939631b99aa31a2155cc74c283324934c47948933d0dacc460da862a4fa47c327a810a7728b8e1f0a3a954fc8ce2da9fcd14ac52a7694c47187836a54f9dc2311553f54f836a0cd9c4218a930d54fc61e0daa4f10acc2b27318a9d0e3c9ee092838e54f535b6a89261311c62a4e4424f09395260dac24e944836a9469c4294c436b187824e944a50a985a51a4d6840a180919e31194261aa836a51e6617942a512093861e946a4ca4d6c09e0cd9359942e512093a50a94665330ca93c1946c24e5446513093a23b187949d093e51288e824e18786021aa858651da4ca0da9421944c24e187949988ec24e1879eaf52695e7543832a4ef55e357888a257955f323488c657c424f168824d1cae512524424f093861e18084ba1aa8586932872a0cd931a0da93111cac61e93285861aa860251b836a50644bb187a1bd093e532946840a1878602454914a12e93a21aa8c46516a4c63c2824e2f28be652188fe4749eae080424f36e86aa45291522758a628338d4a592a23a47c9cfe4748c7e264824e1ca896594ce51a187a615946c61e524618b322a51a8628f0d947e15a22a94e97f1c3324fa5cd30639cd241f468f323868e94c8eee3239e221a39fc62a08a26947651b322a51a07c631b32aa31999ac6b22a05b836e09495576de4a79195d9999cbde2f9956d873e1ce12a436b19283698bccc6228141cb072a2f1550caaa550616b049847e85a63d36e7a0bd2f1e5861a9a5327d18dc27b18bc67b18ade0dea3d1998dc4216a5ddb36e9dd9997cc5a4ca665b19786524e766572f69599916c66a8005d0f916976e078973d38fcdf236c8e3e743665307797ad993c65e4e5664b508952a31a94e9991e3764e4664323092c55e4c2025f5578f5e3979170acba270a651f263a51d4c1d2ee4c1663f0b7a1bd1f6c05e1f665d72d4835232aa5d589ec10686f563758d963a59188925935ab72a585dd6a8d24a89e931d5e4dab65e487826a8563376d8d466c9562758996315f3d7ce604974288c980d98ec3c6080663398c97e5774cb0677466372eb83563ed8f0d98cd83607399ed989cbae989662f897a1bd98ac8628016627383a56d89ec33289e5dd33eda62542eddd242e65e7309a5e5983e60e4b45ba71c29ba5989dcb63b4660f0ce9495958c76e2455f1b026a60d422ca264225ed32899ed1708ca2a7c65aa790b9c214b7c8d64b7579702ca5615e3d7966a987865e357971de877e5e56623527a61f0cd933d986ca72366661749883324c765ff0d3a5fd984c8de2e4642f2a6a42d371de4e0c44c7b15f8dc631e41574e5815e495414f0238835001c14e0018155983c056033631b1aca319982c332524483b2a48862177439720e8395981d4e622895091ccc76e1cc44130d59b79054c41205466030548f568574153019815197fcb2231e65d71248aa18e1d3de22593e17bbe112413562b33c9eed4b6d2da4bdc8c658a52ef4bd92ed052c11205260b733ca0b57dec7ea4b8df7a055414b) (ReplayFast.packedGroup 6 0x59455bb33599f14afcd5a888403b00e928b6de9be601385f2135a01524fcd6e24f47a756e928a19987a54acd2be4a986624ac55a715693bd562c8d284d553b562866619a9539562d5a656255bb19a87a555bca5e8f342b329889da0ac536b296a3cd4b6c8c655b52ab27689e6543528f3579ddd45cc4e6678510b2988bf1440ca4a28a8829432c8c24ea50c721f88821d79c3d403c0f207b820223b96ad401c67a0284f874b692753d3d41a317950938dc9ca74f4d672068459313cfb67af403b0b9803a56e4a1734fa3351e9d2aa19b928d19de4de4cf46234ce833249f455f36ca4e909cc27219a9cce74b455b275a001112c07a86e4317010802a006803a78b42f322a88da49b40a30288f8694993310b3d0c654240a373193b500bc22618880a20b7867a00b8a763839f7500bc0a2169859a163802e0b3933a543919a188867a75882de0cc9cda834a0be1b6927e64ca0960498ef60dd83150b3c0a2169802e19e829216386220b3a07e545946e4cc9512279826e357a42a8009d0a42486663128f8a50683ea156a2e10b3c9d618880a219e9d620b785a60a4859a163802e81f82ce51e931a450947e3578a628a9a4ea37c9d0a22390963129c5e38d8bca333833251ca0d282f86da4978d1682581260f283150b3c0a219e86220b383ea7c39f6217a42cf163859a0a485a6028802e089a0920b3862219e9d620b7891e7369cde834a0be1b6899226ca096049917290b83760bc83167d389d6800833219992550c5c7a683042f3275952e298a42a4299c6e40c98b658894f10b3c9d619e82de18893424cfa002199a2664c4402f169859a0b38e1a00b42cf08986227a48e1a7f69f6229c8b360fd867a7588a9a247859a73f9cde82f8c827ac899226c8ad28c19aa60dd8459028c5a684682ce0898a76383a0aa40685a6166858e188a07e028951651b950a4cc89e60bc86761b4941a72f9de641a42f34ed827219a8e0e29d82f24248f8a71d855641a84b240194190bcd3327819cf635294b227a9bdd028c22629d8e0e82a901a169859a163862281f80a24ee82f24ea88c22979ff67f38d4a97c9cbe27a86d26f742f340680a24f1822629d8e0e82a93ba163939e275a41a82686d23529c127e493964249c7641a40a30898a76383a0aa40685a60a4858e0c7a07e27593424cd931a442910219a82723e183164c988c22979ff64139fce807953e4328d6635590222d98c5a3138a163d3a24e40380a20bc4317354a09a4c88d4a63042cf169829216386220b3a11a0c5930a4e793b64f093c6276a42a3578a6237ca002742909619186663129c5e4e5a2e238d83ea0ed84490c5c472275831e0c54473545946e4cc9512279a4590c5d3424c6a45a4cf42cf19f9e9a0b393be0b393b60a4858e089939e4ee93c236e8d5e298a2a67139ff622388aa4e993aa4eb89ea1d499c50b3c2ce54385a67f242cf188867e38685a60a4859a16382260b383ea7049f0e17a9b8e6f78d3e27a9f3e3128caa4da946e542933252c8a0653842cf386867e169829216386224daa0d6279826a758946e50695124628dba198a42a4248f4e3e2855615784b217a85f20fd82ce0b882f20c5816a11c92765389a161e9a3714dac31e3e193364c6933e36e8d5e2989ff6713936a4c95f7717c9f63169859a91482257d3e4de1b691d20dd80ee830402f011802d7acce1a320a2968905e9b188a2e57a3e5363115c1318883ea7f785ea0b89c116f7dfea6f79f9578bdd627d85dcb22d9fcd767c24e0dc9f7d735c8ce8f2556f236956d721c2be0805c0b093a5c16ffe1123365af73c19af56ecc2de09f9c5264f81028c3535322da1353f6d35283b8fd9039c8f629c870a03988296d9c24e8b540eb09f80ea27b9c528779dc96ccc27e1a488560419c527d3a30d6a8c8da990561722b9615030c04e6ff80c11a4c18e92346873329a4100bc6927888eee81b8eda322802e895868564cdd620b7828a79395bb0fda0951a1cb2a64c9e910bec91e95140471a4a0ea7bc8e1a8799e223bba0721a1a06e56ea0767f48dc205ca12e7e580468afa3420be5a1b06286a212a591778ba09561ac3721525797093a33d130c69a130563728a9cd52b6c6aa58d44c30b7824e2b69d661309fad58dd1f28f48b35589c89a64555db323a5d542ecee642e55371f59869039c6ee039407313d80714dfc24e702535f58996354b7c1c24b752ff0709aa14b0c24e68652af28b9b6535dc24e35d4ff711f9795388cff696a4deb0939b312b6c24e72149a30939bb1152c24e152464309386411cacada37a438309383811c9caa61c940e745380e517bce2217b40b726880b51a2cdea767462f3889f75093c62e093462b27089da4cb461f22d92c1160c8f28bd452b2338bf10e3cdba54f424f0939512168838e093a61d0e3e23a093c24e0e395160e3861e1ca838e4ab452723f9c21142cc921a244bb0ca93910e3c5a212e824e149862a160953646991aa180852a73e9c5a0e394c2191947e))) (q (q (ReplayFast.packedGroup 6 0x50e40376f79399009c8562a4802600d804a406918a16391264489352439833244389ee886404b012802600d8a769229121012d19a02790e60c8915100dc1aa02980d6012803646640a705980d61ba88561bb80a61dc8232466a376448416703586ea21586ee029877208c81c2012919a47b8a0a46b40d72ac81aa05980d62b28c32012919246891622f68f0a0a94167009816621542a74668ac22ac8b924569afd06ad0e6462833a0129151035c04a46280262138f55012d18a468858e46689d600b8aca2ac91420128c4245880d6464904e40a8fe690a859a44e40d7298919a275802e12e885640f888e23c8a9e43990260cc82a6479910d012c02621586e61bb8aca2ac8a7231b40433ffa3b5009c226454802644c925246288561ba87721ca90e9009c922089918a0098e3606a90fa00dd0f65b7402706a8e36035918a21580268dd91b20ce90f206396dd009c1aa4628e36275921e21586ee2b49d0682793462238a9e4089c76364802600d8d5a9254037462921e2759d062238a9e40a8fe677180366d89b7647640376dd91d5009d18a2488026012804200d922248e9b624804d931969e492b4c1aa2158c8a08989226bc8c4a38d918a4878ad22ac8d921b9930e46a9aee4e2865a57241ab4628e3627580d606a8c4a36d91624649eee7d94db706a8c4a4628e3627580d6248922e484904e230902e41e8ce22ce8b6247fa20e44441ab4628e36248822636d81aa43d90fb0ce90fd43dc856009804a0108036063809e47041ab36d9d0608989223c28ab20358aca30c8e362b48d922158ac206a818e23b8b9246e809e6e68d5a46d41ab2488226462921e38d8f0a2ac80d62b28c322b48d92925845e36d81aa2759d062238a9e4089c763569b0643d920a64ea5e248550f72f6833a43d4e3711780d6462892208988561b98aca2ac921a48c920e2708e3630c8f0a48a9dfa4138bda408902e6ba9c7641e86f664e9f6647e923631288ee97892b138dd18a43e88565b7818e46f40d7466885649488e27418c4a1ba81f22488026012804200d91a20358e3646a521f2488a5a298921d494d2524c3c922009804a0108036468919a35680d5494c2262488f0a2b48ab23649a7140fc02e21586ee1baa5ba40f49232489122449d18a882a4ad30ec65a79f49234c3935200b84ba1bb8aca2488ab2189a226383925230e91254d4e296215530f4628856454833a0cd90e65c7910d3f0cfc2680525300b8aca010872a101867a960512b1fc94c93d5e4a24544b2f2748b2d054cf56054512743991928d2916140fc02e12e80262ac841e6f48c853f0dd7a6014c6f7a9882a2388c352ece12212e441f107845311484b9198d8ee64384f661544571158fc212e465f36b81ed167cd5e40f459319e991512ec5924c3859e4f5a1da16793d612e925271693d21929d55167c59e4e4a49219793fa494859e4e49d7212e465f494859e4e4859212e864657a93f64fa858e4f4859a4f380464fb93f271ba2ad167e162164c4ba167865e4f5a0a6164a4f5197c59e4fe84ba194865e4f49c5a4e4459f4499392167a1f24f5459f449939212e858e4f4859e19893c9167d3f216393d236e8e1a2ec93f6788859e4fb93ce35793ea298a3de7fd953e22a93de4f68c6e4f8512782984b92ecc4ba1918bb273e93912ecd3ea12e864657a9ff112ed3ea4fc8bb24c385a612e4bb312e858e4f48dba27591264fb831e4e49c6e2ec9ef24fd859a8a993cd2ecd1264fb9c6e49493fa7318bb1449d3f212e93ea16393d249481324fd89d644993fa79290d63f9a42a44a512712e8eee44993ea16393d236e925204c93f644a84de357a2a666e936e19fa1666b69c12366512b0a484b9449d3de12e93ea16393d2275925204c93f67c093da4d4902a3f9a42a0a444bb4fa93f24f5912670f91264fd84ba7fc939271b86aa4fb8ee668751274f591264fea646710a465449d3d6494912a44983360ca930e4e4a4766ec93ca72f93e571bd25222a88c223393e24f79cea4f644bb4f583364f584ba4fe930e0ca9c424e444bb12e93d570fdcce49444bb12e9c3e7379c6e7315cdf3a88bb24945ccf2ec84b9731ca628b15af36bc8efd72fc65a78a5c6f27593f1494d2527f1930e4fa83264e4a56691e5c3f36c93f1704d3e244988ae228a38649493764f6536f238936d15dca768e6456f15d856e17a43fb0d583f96e3db8e17d5bdf0ca94316e3c5629715aa78989a6d697c1025f54ccf1a19a3a6938cce69446871a18cd63349a5d1a1c68668f5a17297a4a5671d406528866e4e8599b0c280a164cc41a61c893266658c310c9a6535bcd5a35b944d597c1262f08bbe29455a710899b14a3c6124a352f7738a5914b7d3c24e695a64f14f8729ca46136bc19236b416723ba21d057d2de3e14157055815e05993ad3f7ca763f752b306a8db51e9c7a64ac46e336c89d67f38a021b852df4bd92dd58ec9e680052df4b7963a22f9645594c66683f55cb1f9a221571d5c6572965e) (ReplayFast.packedGroup 6 0x47ec40a8d551ef102a06147ac40a6e751e7102a03d478e04e12e51df1029bb92efc40a2ef455f15784b9301cc0612e4c0330084b9476c40a6c5444311084b90ddc37612e4387102838518cc63212e443f10f84b910ec43a12e443710d84b90fcc3f212e43ef0fb84b90dcc37212e4bfb2fe84b9307cc1e12e4c3f1028c3d310c40a31044071028405116c45a12e444f11384b930acc2a12e4c2730984b90dec37a12e4c1330484b9111c44612e4c371028c35190c40a19043eb0fa84b90fdc3f612e51d757784b930bcc2e12e51d316982cd470e08e93646b31ac9e1546fc65283651bb2949bc61f751b746d949674093b946dd1b65489c424ee51b73a8a17d46ccdbe930971e53951af802804d46ac33a542454715192f5469d73e1069759412d04a61f46eb81086ea61f504b86284327e146eb64c9f850e5d04a0e5459300b9dee71682de164442f10b86e93f7cbba11c426b40f859e1668269009c0263f743fb00983f9468c0264a2403b0098039066c0260664c4f0098c4d030c026030519b0099bb140dc02640d468f009868d2f1c0262f151930099631462c026774516b009a63542ec02642e44130098411458c02690b4dc70098dc5456c026751515300998f51c9c0261c9419700981950e0c0260e051430099ec50b5c0260b5513f009a5e5068c026068513b009989d397c026397419f009819d1d1c0261d14a830098a8144dc02693851330099c0144bc0267ef51270099e75448c02676b452f009852d446c0267c44d8b0098d89444c02669e510f0099e4d43fc026679406f009806d43ec0267464eb70098eb512dc02612d50f7009a42543cc0268b250eb0099cb50a3c0260a350e70099eb942cc02684e50470099be53edc0264744f630098f6136dc0267e34c470099f712b7c02676d49e70098fb51a0c0266de466f0099b7d157c0266c944730098add013c026013426b09a90b2544854e1699332511847258e93b61999dee506426b169933251190b2544802e12e8d5e157861251b90967178e3a8fc8bca54288fe09a93b6708868109acd5e279802e12e86121579096717a3f25429c4627e9092089963a36c826a19b941a80c94e27489dd652c459f311903e166867a009802e12e90b2163859e08c9cd247490e653b9cda77ba0be0898992509815a29c872241186668548db652f50e742c802e12e85a6163928e84a459f36c947a167942d1c7c02623f8a72247871d311cc4616990e31669c05311d0b2169802e12e928e311459f37c859d42cd52e54585a64d0831e16680261638a6227582324f1947e515a42a19ea29642991d253c9032588503f53694d6533802e12e8db237c8292167c612167501b551947529aca6a4af4fff1b385fd3d5da4e67c84325fd467319c98f13c9c02e5b484b938fc252096808a8724e3739c8f0136dc9b22649de12ecc45a2ec4c6f1848606527473b1ce95fe58488a65874c1b49293590f8c11a70583e12b5dc7a7fe92cd2b4cf0a6d04acb09395c52b0d6e65bd96a92acca5247a8a9632b4967609981a24c97b5248ca7282089690bde0be63582f66c8480783a85ae787472b201802e12e872a18985a64e0472b189872a24882a214f802e12e88061b3a0ea2b09595248c226248880600b824e1ca9ce212ea59a2598ab256589927368ac30c7a6669484ab3966896627b9381282ca0a66b863624c9871282c4227e149231ca802e80fa442169807e20184ba18993821b5989a0ab978119fc02608c867e8c88c4d215e276684996e5dd9a4e11881da213c7823c948077fb86d6699477396598751cadfee1bbc02e12e86d6756442f10b9a6213c99d51bad80213c97e11b9c02e70684b90bbc2ee1b986ea22788ae59146eb4c182ef0bb86ea22a88b24ba46eb0bb92e6236963d1b9d64e4bb88c6590463789d97d911bc4225fc435330684b908cc2320d491490d6ca622758e3d0d4c46e44d91820d5835a46786360d491a518dc60a298a28e716913e7188d5e465446f11b8336460446f18d846e46083560d69106465911a0ce90e262d916a4dc91a636c82de91d9cfa971912e19186026d6446f44d918211b86e618283560d6918e44b832a4468b2a469959e716913d1b9d18242c832a91d911911bc46e46746370ca918111be28e11b83560d6918e46982de383a5c617f86021a686a244f959e44b446f0d5835a0d4cb2a8a34333657986d0a9c3560d3880681284b908cc2321b58232189913600b84ba2b583560d383522ad835a0a98332892863611b855213c8d9665c446f0d5834e0d4835a892863615498d90ccc6ce08c42a716391e22b58ab636591de3579a7108cdd6200b84ba0d5834e1b49e5507fe09a12e41ab36f9651059caa684540d70cd9315029c0260d59fb5012c026169913651193fe51394320ca89d64e6827e714a30e5108a5a0128a9e4088fee71d8202029944a62d890223f943e50d846e50e40a750c944e0ca939a90c9c42515404b22381fe063943e228889650d8d52)) (q (ReplayFast.packedGroup 6 0x223804657e959655c818a565888e89e8201011c29a223889a06481f60ef80452a0c29a223824e08c8c2e39c913e2b288c2233889a0649b86529429b3ab8ea60a68c922a0888e46388da233a2f600b926642d929349384ae49850b76d492693c0cf0223688d25594f034a488ce4a84eaf3a9802e0a6888e53394921f384ae8e993b53a9c29a324888e3a9950a232a2f649d4ea70a68c922a088c2463429b2a0829a1ce8aca3128bca180802e3a994ce545949254494e25668df212b889e42d93b649d9c7606294723ab4ea700b8ea6225948600d94d6536835a5344ea753188c63a984ae49b9dee4eb4ea700b94892b2c352463473b1ce889b23088aa531473b533889a538429b2a08c1e463802e223829a12681fa1a887390a6ca822e88c1e117843e873829a5658ba23078cae00b873a4a78c2e3078f0200d824e7d59c9e3a98aca69c4ea723688aa3a992fa0d693011ced29e12b915223688aa4a6429b307843e2a08ba2873802e223818a0a687392a0cc8e3e98a814a7d29e58488b24b3529f23688aa4b2515354c88b24a74fa700ba5ed2a0cc8e32a8ba22238a8230a8fa64d7810a0bb4a833238caa2e8824e08c802e27991522a0849a55aa19e1ce934e554955654283265139d8a4b45557223955654c88b207e929d555c88e23688aa4b281f604196d5554d55655488aa556534f00b8caa323824e08c91521ce8a82126888e12b955e4d3953222c929e55cc10a07d534f22388da22a929a07d81060cd934d557c88e542957622b83364a8a5ca4cd473b1ce84ae557950a55988a255d555f55795322299561557c8ce22a955d55ac88e30b81fa0bb4fa730a8c263e9935d54cd57212b96114a7d29e12b92cd175cae6079878633585d5512c4ae54c416312b81614d5d51a77091b54d2d34a12b944e2f894494d2d35655a83364d2556b5618be255a5453118a171513e1b6542544b90896094d5d54e2f895594d2d34a2f893554e6d9b613c99bd4c5cd0238d509f15c84a5167c23e01344af0caa19285e950d011c4a616c84ad00dc24e5119316093860200d939a0b795ea588802e19e9d020c29452935815a0638a6250f859e01191f25128c4a2f788aa427459f00d939a588824e740a4d60b7867a0c2818a4ff818e50f9c5a50b931657a945656a859e513403709382ea00d824e577562b4ac8835588d31609394313f6c7ca7978bca3f653174c5824e5135317588824e58a945636c86020ce925a4c5944a8119dee4ff53175888336093931609f833a496962a5158db218098b650f9b2291d86466d693fd58ad622093961d588c32a4e6561f1aa9cfa03555eb093862650c539b0939399577c5a670155cb2b9a315071d84207197f148bd22e2cd55c717b935951cc652571543b2c69439431dcaa4ca45930b786a2828413753e813677b859232e907f463a14a69b4abb166838504dddee53e88e606387ce41f9e864319c6a04d947226ca5b5164caba1b5859a1b4834e3eda0ea0068591571dd6651b559756594e222994b1565c8ce22a94a9316d51631694e1551d9ae6988422600553766399d610897e1548ca0a86250e744383012aed4fa3c142db2ae87d243941370b6813553ec8fe98e537b4de9515539c3364c8547f3b88cee1d14a6b526949e29a94a151ecefe3f054772a6a0ba51cc34e013808e20a54432bb8782175541f62699e213d9a71474d1b24ea51c34ea94ce46cc32a521471f29c88f21f3a4161c751ab18086064e0518f15182265488546542802e463944a46a93ba2a69d02546928e547867a0b78e0e189a3e617d91c22f051ab15182ea474518f1668547525950a15183361689335151d50a0cd9336542832a4ee9c5a46a950a0ca93ba546944a548927a463947291d941e46c90d63f995d646694f9102c40a1514adb1028ad950ec40a6fa5437102a44915dc40a59744bb15d84b9385ce1612e402700984b90fec3fa12e52f710292f54fedf6e12e51a346884b900ec03a12e53f76d984b94fcdd9e12e4d6735984b90c5c31612e402f00b84b94fbd86a12e44c310284c14fad79612e47c31f084b94f9c40a88b4bc72f184b9464d19212e53e3102a6254f7c40a54d53db102a33125ec40a25e53d71029edd4e3c40a4e34e231028e214f4c40a58a53cf8ea84b93f3cfce12e53cb86384b94e4e17612e51f747d84b90e0c38212e514345084b9209c82612e513f44f84b94e2c40a71f538383184b94dfc40a7da536f102a1054d6c40a95b417705d84b94d4c40a9675347102a2b54c3c40a7255307102a4f93decf7a12e52ef83284b944bd12e12e508f102908d4bac40a9104b6f1028b6d4b9c40a4df52c310292c14afc40a70b52b31029ce14a2df0a12e525390684b948ed8b212e523764884b948cc40a789522f102a2993adceb612e522b8b884b92f0c40a2f052237df84b9487c40a7b6521b102a039485c40a79b463f18f84b9433d0ce12e52131029dcd483e38a12e520b8db84b9480e36a12e51ff102a2fd) (ReplayFast.packedGroup 6 0x158cfa60c6844200d802e1ea82f10c6c31a158802e91b4563165831b00ba5ee0c682c20af82b6011843e110824e08c802e1588e7e3688b1214886ae2198a9a2ca82de73e849616e83d63668b468d39b3225480b66fc48670c682be158802e1ead7d60808e7e09380928c746af07b9e425f545630c682be011844200b8632094856216b85c21718a168cd9cfa7afa3066f886ae1c1c48e5e446af4638a928529731158c4420f8449702c95bd094c03609382525c143e300d83476449a7213c99e10a6c29a0f884f266d980a5e1834665e43e366f982666283465ea429b6a484f26c242535b184f25cd419722e95fd054cd32820409320687e210f8442644980666c9a360548365011c09201182be01e824e00b8252082a62d011c196011802e0a68c1e2f18e360f844935b287065c940470658046024829a3018c2a30b8c1e110824e08c802e8eb83d61248b521259142249831a0b082b63c2830e5768aa22a4886626e8d3e34c8ea50c6c24e00b85a9065c29a3078c2e00b8c2a301809297b8562011843e1ea81961ab85ae0f084a1065c24e08c8d9a7d688fa0f084a6128831a06597d50c6c24e0c685a91abc29a3078c2a301804600ba5ee15887aa10f824e1ab85aa0f0869612846af00d844200b829a307a5ee30a8c06158880601187aa1ab48075c296ca13c97391eacb3e9848cad1abc02e0f080360a68c1e97b8c2e011881a3e1843e128a47616e85b65f5848e058957e5cd4563093823201b40470a68c0630a8c2e307804600b824e08c8562279a271158ce3669240930a6802e307a5ee024448f2079059024c29a3018c2a30b8c1e110802e123881e20385621ab80922af892635085c22ac456b126a58d024c29a123881e206824e30b8c2a00b844210f8c1e30185621ab9bb6203823245085ae2d48b3e329849e02487aa15aa25d1eac24e20184d9024c24e02484da16a85c2171821674c87a9024c96a15a80921ea89ae8eb47ab0b281ea5f5409309382321ea82c627c80922449b3a36b47ab27d87aa8eb46af207881a093823200d82f23658abe34c8d9a257899227b85aa8c6839e32b857e239831b1ab8319158c29a123880e207881a30a8c2e307843e110824e00d802e15882f25ac8da23658d36294824e3668f662579b2e27b85aa0e78aca8eb84a20bf89ad158c29a123880e207843e093802e2208926350856216b84a216a83be08b9bf9220c29a10f824e08c914216b83a6128448f0a68c2a30b8046110824e00d994e632850613b9afa6ed9a850a6c29a1238cf233b8046692448f123829a220845e00b85ae48a83be2a39791158c56615884a13abe35a6264dcf04a95ad123c29a373848e3428d060f8c45e0f84dcf220802e6978dcd2b2d09e12a4a8f3428d060f8c43e1109a5a644980666c97820f8805926bc1ea0c6448f26b802e220848e220802e5e449af011844200d98fe67384ee622454744b8e1e351448f0afa1bd0a6c48e18c8a8e22080461108036093802e8c7829a86f82be5e4448f220802e5f5802e12386322b2888210fa5ee0938b0608c806e09383c2128816219192de4ed448f2b286322a38882110824e00d802e3738f0a8c78eae0bc82c20afa2c20f592423f581ee26b88ee056848e3b7854605893b64ec93c64718c913abc24e08c80368c782f20af824608f865e5f54dcf2208c7b00ba1bd2b2c63210f8c7a7e0849a82d81ea2b24cab373857d31ec6328518b122a3888200b8c7a3a98caa241890e09385aa04381ed3a9c44200b8e3600d82f25f5a52e86f4c7b10f83331a5a3110bcc33264982f26a54ad78d889152b2c4a24ada1452a3c6328a885c616b888210f802e2a3856612784a22e89d5232b81925f54a8f18ca306220824e00b9b12136821686f9d363f597d52a0e476221ddee306429b0a6994a64684f6618429b0a69a8213b98c5220ddea062802e91d8c190c9c49631e42f314198ad0a6c4f214198a1011ca820bc94ce22082f20c984ae011829a223802e307950a23588b222191522a39561221e06a53848830bc804649d42f30c9833a2a0804649a888201182f20118c1e49e48830a6888e2b281a622090422214acb2a0832612b80460a68aca3c08a8e4b692952b2ca820c984ae0118c1e0ce92952a0c32612b80460a6888e2a08aca2318ad66d1924d2b5caca22588c6011926d2b2c04649d8a820c984ae232889e54294e276893b52a0c0461878a8222f94b12a0c04649d861f23188b64994327011802e0c98a825be88c61874a830c9802e0a68046524802e2a088c622592ca76897d50c9c02e0a680462a08c1e58292c657c88ae5819da20c9954d2a0caca2a08ad52b2caca4b388ca5424acb23188c24b44a832a08aca2a39aa25834acb4a796164b44a83542960a2a3929d011c02e011949212b80460a6843e68693b5011c29a00b8a822b280461514acb10f829a00b9a1a2238aca225a2f6324d48a12b93ad2b2cc1e00b91d1226c9e67d1454715186a62b4404700b829a))))) (q (q (ReplayFast.packedGroup 5 0xb857264442532d880da110824e00b81a316a82be0f5411b11081a22d882f20f580da0d982b6046829a0248046093823200b8596094801602c83ae44b9cb25f78f625f542530d9859603682c20ad811a0a680920d48046110803600b83963bf880609495bd0e5dc425f543670a68092093823200b85aa15e83aa15142f30ef829a0688af210f80360bc839613c99ae6009a6a0d999710e5caf265999da5f8998e0d9c3963d4a15d0bcc29a024844200d8cee0d1411b0248352093802e04682f23428cee3bf9b760cfe41e16a42f30a6a28600d411b036844200d843e0a6806607081a22bca15e3d78f3a0248146046802e0d4939a48082be86f8b2a3bf429b02482f233b836609381520368c120d4804600b80bf8208efe3848a960938d9a2529f56368829a35d83b20ad80bd0bcc24e02480da3079b6e0688af20cf835210f82f23d4a082349876a66c9a3669b8b9e1b79fa91dac24e02483523079b6e366892e33c86628f89a35198da361de9a4915cccee6dd8efd0d9c24e02480da11081a22d883d60af83523049f4a00b85aa10f86610bcc36685797ed068c1a20f082f1054c35205445632528d990a6c23215c9f4a51f41a3024843e068888e0bc8cea340829a0248352093a342368802e0368c12011843e7d28d9a254894a15885aa198e1be0b7869a17f45630ada41e5f58a9a79082de712429b00d83d20a642f306880da0248c1e10f803667497f666884f26959b6e6898b021faa601068c1a20248d063409a49068c0922f2a28a68e40f756a9489036c0da0bc8da20248352093802e7d5a0823668d327878a9a0939c5a16a827e27b9f320b289ba09f82327909d3603d81a21da40db0bc8da202483520118442093802e1588d067d5a082366866234ca1be27b97d623c80da1659f3282241d7073973d071c1d607148839949841158c02e158a1bd198c0362a58efe5ac456300ba41e5f5431b33a8d0246242f30248c122fe835210f8442093823200b82f22798b2a386a1be5f59ce690742f300d8efe0bc429f198829e61e84f2625429f13b829d024c562024831a10f844200d802e2ca8e363ab456300ba5ee15848678659b0d158c0920c6844200d85621c147ab09385ae83a9c5a136456378385c216b8305024c02e86f802e69785620244707644a32662640930c682ca27c89ee3e9803600b97d6080816202493b64ea93a64ec85c78b693bd158c24e00b899e26a828609e856217084da18c85c61c1a305) (ReplayFast.packedGroup 4 0x4d28772675834a08192ea01f824e4ac80525dd9a2a65b9a4e026839a2bb878204e41532cf8fdd014d2ea01f973e47997b2014801a09392b25fb86de5fe8af60948ac63498d3a5f8834a08183ca0ed97f65f281520268b3211784065f48b9a0f78f15094c54239a9805054c5360f192b25cfa1725fb40db2178bb502fd1ea07e4093011824e08c825a7a09ec216f821225491f60134047024835202f8046093a0f5011c1520248c122fe8352093823200b82523bf802e03680be01184420d98396165824e6c48abe06882be0ad83b202c86ad0e5c70600d436731e802e09381527169cfa16a425327982510bcc9ee918909a72842538ef8745046da6a66b846a65c40db02f85ae024824e08c811a44b80be00b84d216a8092340802e01180be036824e08c811a44b9a1e13485c2782944a671415316b80bd046cb7e02440db0248d0233a8c122fe824e08c82f102fc11a0248352110802e6448efe02f844202480da04696ba5ad8252093823200b9cb244b81520ea85a9054c2b60b08b5902fc44202480da046991233b82523048352011824e00b815202f4253094811a1109902024811a1108d0264442f32798f0d0a6c2961a6857d094c25204680920d48442)) (ReplayFast.packedGroup 3 0x14f093938e366413b04e85a604e92ea28a8a4a05385c217283b616383ca1b392ea01f824e4ac91e6014953689d82521088206665425321599a5081c42265887f24ae85524d8413b98f82de04e92ea28a807e0938b224e38d9a3678e6a34c83ca1658d22344825223c81ee5aba26e1268205094c2de5f5413b4ba8a2a292814e0938b220d3872a0b7813a4e3a0de3668e6a16597d61ca82de16d8c4e081da1e05893c699693a103ee08603e413b4ba8a2a292814e1ca824e16a854e0f283b60b785c247985ca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151611834377),(1,18427031855117),(4,2110114892727458310),(9,2365748992359980418092),(11,98860),(12,17556679805063),(13,96820),(14,557184332414633568668026924),(16,13484220707281481),(17,62224940),(18,851633901949834825370676),(19,11152187264132),(20,8636414368700940),(22,20080191621641),(24,58556597),(27,17626471423650),(28,2111524470667882517),(36,4421140471240272428),(39,25807876639),(40,41496720),(41,11770663865476),(45,4511353887800238223),(47,16451917128237),(48,486773589377084331173417092),(52,8142461599575702),(53,12389932368436),(54,16452060026506),(57,8494098489361561),(58,4348978146439934609),(61,1903477879197300452911),(62,4186426002581295237),(63,15969939966085),(70,8601364885727279),(76,34020360849),(77,17482305060497),(78,8636414368757293),(79,17618531535365),(82,7226434788877),(83,4548263739246588461),(84,8531073333024418),(85,7259959083409935),(87,16520107335761),(88,50405919),(89,16524812590254),(93,17413864497708),(101,3609642879544498752),(102,7294318956584580),(103,6168419050792068),(104,4186108384788433045),(106,4473854443150865),(109,14179607584911),(110,9024618896928981),(113,14312714542601),(114,37294097),(116,8390129542029886),(117,9356724936200),(124,17555867409094),(127,34021153324),(135,14661179749011),(137,108737),(138,11971014608316953),(139,29970737288),(140,92323),(147,96949),(150,28501422229),(152,8918235369273498),(154,8954173760795212),(156,8744165205023),(157,10915272581733895),(163,12597447169156),(164,98868),(166,16929599868063),(167,16791486146613),(169,96419),(172,2255218198697224200),(179,32253751408),(180,1384771518918457357009954),(181,7118947258016398),(182,2337754546294786180250),(187,16520376819793),(188,4403550420076695705),(189,17209450134687),(190,17208511928986),(192,21381065870),(193,25543128214),(194,25543128206),(195,25543126158),(196,13078081645710),(197,17205419906604),(198,8988608147608226),(201,583832997001668222794673295),(204,24607806606),(207,14319468767377),(208,20217631100425),(209,17624981915701),(212,34020383276),(214,4477021455680053),(216,20079522633765),(218,16513104921153),(219,10280715588487684),(220,47532588),(221,43321900),(222,60115500),(224,2337860974890327548460),(225,15692243208237),(227,4265087366894135),(228,14592735267477),(232,2291988142534986814),(236,15829952974470),(248,17624984806564),(249,21043474359826),(250,45962796),(251,23533000236),(252,31587128876),(253,44897836),(254,16661043303980),(257,16103756338221),(258,7755433906358829),(259,7331291516149805),(260,33749059755),(261,22860061229),(263,61962410),(267,8601228490856997),(269,25412061740),(270,31854512684),(273,25277581356),(274,4510297601528113801),(275,31720032300),(276,31724753964),(277,31724754084),(278,31724750892),(281,20217227660815),(283,14308301888043),(284,16661580728482),(288,16524806543015),(291,4511953607520000666),(292,4619545624454404140),(293,2051487103508289498255),(299,33311),(301,2162420405603339420826),(302,8918856799451180),(303,32125832847),(304,12600003345965),(306,33081648821),(310,16654588274322),(322,16589227646623),(328,32931145365),(329,16593123096209),(330,2183725213562212919),(331,8989433312671906),(335,13010166950546),(336,17350255016613),(338,16791892478100),(342,4477021455678517),(343,8918308121822252),(344,17350248458389),(346,620105596207973013529642127),(347,33201155754),(349,2051559160552165547565),(352,32400826001),(356,17411307298463),(359,3842777284912680068),(369,2849693700100221470),(373,3842322984604164),(375,7826077127376555),(378,25550742698),(379,4241209726852490394),(391,13763248169549),(392,20438904929),(394,28494053977),(395,16174627774106),(396,66419244),(397,8317003665267242),(398,17487963212982),(399,34010917420),(400,33873295917),(403,16315023723140),(407,6168417304645764),(408,17620154765897),(411,4151346637214139546),(412,8597928101833252),(413,33862787196),(415,4620675383561388724),(416,33749059746),(417,16386965430889),(418,4348694884756828817),(419,17555868975791),(420,14251951205521),(423,8986198528588988),(428,17626477194927),(440,4476744296079422),(441,34410419364),(442,4402422315360496173),(443,31726074532),(447,2165640512876349956),(448,11406619797654020),(451,572496741619840273648708),(453,34017225417),(455,8494098758845585),(457,2337880681305980093573),(458,32265831101),(459,15696548434117),(460,15695472822345),(461,15696547383940),(462,27702387281),(465,9024755127647394),(467,2021313874566876678),(484,11971012995617333),(489,4582072755561725456),(490,32530327199),(493,15970888681608),(496,2226676812354594349612),(502,22279225379337),(503,16108059989642),(511,5984763572326273548),(521,17626207216172),(523,31730014916),(526,3970570780428555919),(529,16792828307501),(530,11759150178276422),(531,1893942731504359945),(532,11759150178276366),(534,55617612),(537,1802990508091642884),(539,4006951489757084331),(542,16383207118022),(543,14321487285390),(544,14312714542089),(545,25815760536),(546,16383071587470),(550,8988401584922274),(584,2328657591087697848468),(589,23380216818244),(590,11969020535539732),(591,11971287872465428),(598,9024618900871373),(599,15147331848340),(600,17418832654996),(601,9023993152580108),(602,16797136160916),(604,4475091667943983),(606,8493270491013677),(607,7642263195390348310),(616,17693852422845),(625,23380213668425),(627,1324406191591051335315990),(633,17556679805090),(641,2183725623458164249),(642,2254761082879936342573),(643,5987719060522049101),(646,295536007888346133676176406),(666,4584536891832172606),(671,1192346509959135426065551),(672,50421407),(679,24202299093072),(686,15693988038701),(688,16795923720277),(692,8989364465533118),(693,8458639104892559),(694,34274885165),(695,17419776673954),(715,47270107721),(717,34274890911),(718,12956179180864073),(731,17349448421933),(748,61962404),(751,17271987442733),(752,27291899437),(753,17555464216108),(755,3626842835252187268130),(756,8600133716494996),(757,4265088844609609),(762,1145755686969908156450),(764,4264468891607095),(768,34019333676),(769,31871310380),(774,50409616),(775,32408705580),(777,34019330604),(778,31869737516),(779,34019318316),(781,8882986311862317),(782,13449173917794863),(783,17349582624813),(784,8882779749193773),(785,8988677133934242),(787,9024754188123298),(790,17482425622112),(795,17343093959213),(797,9023792653376197),(798,41496620),(799,8988677405264034),(800,8812748686321823),(801,31720032301),(804,27699264590),(810,8985096191822998),(814,17487022103726),(815,4566455509313231514),(819,16386971770993),(838,17624594501328),(849,17212950832818),(852,53842577),(857,7367647749556268),(859,24192019029),(866,8918513877609122),(868,13449174320448047),(870,33887201460),(872,32945579709),(873,6020790444393520654),(874,17557487739597),(877,16661581501090),(881,3428446532183594116),(883,16314218419855),(884,2291985805803291183),(885,17209580676266),(887,50497644648),(890,17419644021429),(893,4403303646150344340),(900,17556413734078),(901,4259153482141993516),(904,17414659322413),(910,26130208839740),(911,4566242677294705298),(912,2292234091281279519),(913,34426711215),(919,2337953163108699956386),(931,17626207213756),(935,1985003053085659662),(938,16797136145029),(939,17616119867445),(940,26267916753982),(941,4185791513636178988),(942,1216004116748851499054230),(943,47526547),(944,28963816403544),(948,17626477227246),(949,17626477227198),(950,17626477223102),(952,17557085609150),(964,13237654147853849),(966,4263986234944020),(967,7335878509758284834),(968,17557486938783),(969,34410428580),(971,207625),(972,201485),(974,207629),(976,204565),(977,28506688165),(978,215833),(979,16516061650528),(981,16248984358957),(984,13078485605508),(989,17693180526783),(990,2347068377899076241452),(991,217903),(992,199475),(993,16796194539673),(994,211767),(995,9024618898758332),(996,32935873173),(997,204605),(999,213837),(1004,222017),(1005,13078485607044),(1006,201541),(1007,203589),(1008,34409108525),(1009,4403828628945445),(1010,15970754441873),(1011,17418840029228),(1012,15902170780814),(1014,2365527707655416877588),(1016,217929),(1017,215929),(1018,7659925611664938052),(1019,211791),(1020,217935),(1021,14179207291023),(1023,8809381295117466),(1025,25954168976),(1026,7588219999861902358),(1027,13836010201733),(1028,11761417921008710),(1029,208745),(1030,31484958),(1031,16593392058001),(1036,220001),(1037,3428763190996569220),(1039,8954175249773132),(1041,21783972996),(1042,4403830242415782445),(1043,24204447887437),(1047,8536936703509),(1048,187149),(1049,32399237701),(1050,26267915415087),(1052,302766098836366164282346556),(1054,217969),(1055,9024686276582574),(1057,204661),(1058,33750622413),(1059,16309511069229),(1067,11759150178277958),(1068,5710539833281668),(1070,8989433319250594),(1071,25854790905927),(1073,3645991504541162520),(1074,7188484775518750),(1075,17557470404140),(1080,25945518132),(1081,5710815382017156),(1082,17557218513570),(1083,17557486951614),(1084,4602589857027546786),(1085,8988677402357410),(1086,4510297600855444612),(1087,12048901414532),(1088,27971127451),(1090,4406375551901751),(1091,11153935504516),(1092,7364687702598281),(1094,7294317211491972),(1096,8918308660563106),(1097,8493680390124177),(1098,7473120307874317),(1100,8706651596091042),(1101,7507349740532369),(1102,8531211309390498),(1104,8530935485383724),(1105,4620003849157274192),(1107,28642194053),(1110,2356526325178797219490),(1112,2272848033490703029380),(1114,9024754727372971),(1116,17616092817941),(1117,14589760940097),(1118,8986603972503617),(1123,66707568),(1124,1197032073554855140607020),(1126,14659033576081),(1128,1088250649245951154784300),(1129,11700580669960),(1130,4620604871966751285),(1131,2923937201252797572),(1132,14044568524831),(1133,17693157941278),(1134,1182781566841635642356874),(1135,10915891459679254),(1136,27430829132),(1137,4476193597595150),(1138,34426181825),(1139,15147331832453),(1141,8918858810619948),(1142,16173279554093),(1143,16860746435117),(1144,17418423453740),(1145,32926673453),(1146,32122936877),(1147,16731107334189),(1148,66968735),(1149,4259153482137274924),(1150,16310718507565),(1151,16310718498861),(1153,17626205108417),(1154,16868678390828),(1155,8989433314506796),(1156,12382407785005),(1157,8883330312688685),(1158,16860474312749),(1159,2338024478456952465965),(1160,16588957894700),(1161,33743280836),(1162,16380782791724),(1163,17626460929581),(1164,8988945148616237),(1165,34003041836),(1166,17626205108268),(1169,17475986571841),(1170,39919681),(1172,34426165804),(1186,8918441256908844),(1187,4477021455673901),(1188,25811296272),(1194,45593),(1195,8423454733579402),(1196,26488162861),(1197,31869717640),(1199,8636489138272813),(1200,16868134976045),(1208,923708835994542283268),(1209,16868131830317),(1210,16861682272301),(1211,34019040812),(1212,25854794574389),(1213,7755433902164525),(1215,50409489),(1217,8636695707220525),(1219,8882986311864877),(1221,9059870244700349),(1233,1206365692757855750936109),(1236,8916518181095981),(1237,17693168185968),(1238,2310066204542032762413),(1241,32400839321),(1242,4265433515731536),(1243,4566138362878825517),(1244,66930335),(1245,7508385767961233),(1246,34131213377),(1247,4349893427200611885),(1248,9024618890623020),(1249,26267918560815),(1250,16309914768429),(1251,7755223310610989),(1252,47537708),(1266,34020351532),(1267,15967255597100),(1268,8425382101751853),(1269,15692243216941),(1270,17349986081325),(1271,3700107410116531757),(1272,2337790363848125535789),(1273,17349582638637),(1274,61958700),(1275,16791892469804),(1276,32400304684),(1277,31722900012),(1278,8494579525980716),(1280,12530315722271),(1287,17624981907509),(1293,17349985277997),(1294,8882986581051949),(1296,2021311739013894660),(1300,1007241495917718425097),(1306,8175708781978172),(1308,5604090398671423),(1309,1182624516787109126542470),(1310,8954173637874733),(1337,13764321906753),(1342,32400296593),(1352,4403830239999863341),(1357,16241731855405),(1358,4582072755549142583),(1359,4265433113081929),(1360,32273978056),(1361,16799272331309),(1362,22962928652814),(1371,4265433515728973),(1376,17618528424521),(1378,24206058492433),(1379,21381067406),(1380,24202298040397),(1381,27701338705),(1383,4476189296061999),(1384,31729223835),(1385,17615031654925),(1386,4475091667938863),(1387,16314218419850),(1388,16589365534367),(1389,8458914655447184),(1390,8175708781453884),(1392,17555867385489),(1393,605513308098080729794950189),(1394,12674085190668327),(1395,34397032465),(1396,25871438360631),(1397,25854785908277),(1400,1903696626282421065782),(1401,41480257),(1403,17557486934716),(1405,16383207119502),(1408,17551303466641),(1414,32399237765),(1415,8984405754544692),(1417,14539889450458701),(1418,4259152724749273645),(1419,17487022115502),(1421,17626207189147),(1426,14594331699776),(1429,4601426640569989279),(1430,50412640),(1440,29979923501),(1442,4439155489700871180),(1443,4620674553679009439),(1451,14179607584389),(1460,34409105453),(1468,16314620021413),(1479,27824829073),(1480,1173569882257803485246),(1507,4186672297880359484),(1518,8597929985124405),(1523,1097400197501862840130572),(1525,50412688),(1527,4582425770742852750),(1558,8460567284127789),(1559,17693038444175),(1578,2292093695784419887),(1581,32400817809),(1582,8177439140557457),(1583,4618383303241661493),(1584,17623877442061),(1592,17486887375534),(1593,15968194580525),(1594,32946890917),(1601,14864787777672),(1614,13449174318350895),(1615,10947106513543),(1616,3510866557864383896081),(1638,13077410029710),(1649,8950048045432895),(1655,28369829518),(1669,4476745906692173),(1693,2292093906378340425),(1695,1118121352194846396996),(1705,17624190787697),(1709,8987161406308011),(1714,2254760798308289243693),(1725,4584117853912882256),(1734,14863981684881),(1735,25854794590233),(1736,49888918),(1738,27829026457),(1741,12955628208951855),(1743,17418838718652),(1746,8918854247750298),(1747,8918235100058308),(1749,2183160955518882316),(1751,213845),(1752,7984500742729),(1754,17694120313023),(1755,32936921749),(1756,4476745910108752),(1757,66968759),(1760,8953350884220480),(1762,17418832679572),(1763,8918851288650906),(1764,17626478013630),(1765,4511425704489727115),(1766,4620287392188786801),(1768,32939009701),(1769,8460291865418437),(1770,16247379040907),(1771,27432946341),(1773,17350251342003),(1775,12599862568068),(1776,8953355325263022),(1777,8354875116201114),(1778,17418427929284),(1779,4511953607518947994),(1781,31859231381),(1782,17349582608037),(1784,17487425035950),(1787,16862759955090),(1789,8882779749193841),(1791,12427863440543824),(1793,24200687668),(1794,33604332179),(1795,8178677569393288),(1798,34404386861),(1799,8670640303840903),(1800,31730014875),(1801,4477021449387061),(1802,8953355325234343),(1804,17350243215509),(1805,2309813579994122501775),(1806,67239607),(1808,66928281),(1811,2183901962205182025),(1812,21380014731),(1813,2292234982623837237),(1814,93855),(1815,213885),(1817,26267917774367),(1818,41756302),(1820,13378805574976060),(1821,211839),(1824,27296102578),(1825,27957471889),(1826,4602273061310914210),(1827,25320875151440),(1828,16797136956100),(1830,17413864523921),(1831,32805067465),(1832,16797136956052),(1833,16796599294612),(1834,14252096437905),(1835,34290130079),(1836,34289608370),(1838,27017947271),(1840,1206430130156523468956296),(1841,2292234779155800126),(1842,215863),(1845,3887010409665836401225),(1846,50675350),(1849,8989227832695505),(1851,24204447889481),(1852,13237654829449801),(1853,25854794588745),(1854,49888921),(1855,66928278),(1856,50675353),(1859,54595601),(1860,10919471987846681),(1861,17626208774837),(1863,13483184410630726),(1864,7444104398663094806),(1865,8493823476189841),(1866,8671741968485551),(1868,17209454072986),(1870,55617600),(1872,16796194517652),(1874,29712021682),(1875,16797136153241),(1878,34421688365),(1879,4331774299940685968),(1880,49903779),(1881,48053902),(1882,4265429349732917),(1883,8918858820065980),(1885,4439684908055080071),(1887,2292093699007478831),(1888,26749511816),(1889,17551302418065),(1891,2183901755377496144),(1892,5984586550283639308),(1893,16247379041997),(1894,25854790905911),(1897,13833995626641),(1898,32399241873),(1900,17418838702235),(1902,50412608),(1903,58133347388),(1904,50393631),(1905,25854794051639),(1906,2183901135422659145),(1910,10915478740159513),(1914,45956750),(1915,45956753),(1916,5984586550283639364),(1917,8177645567419016),(1919,4169151857939541654),(1920,28628559496),(1921,25854794034713),(1922,25543128217),(1924,34020895415),(1926,16448428265094),(1927,23932512403),(1930,8744182524478),(1932,11759150178275854),(1933,16383207119558),(1934,16863704746628),(1935,12956454058760721),(1936,41757838),(1937,26267918564407),(1938,26267918594622),(1940,1044226431070402024518),(1942,6677217972756),(1943,1948551218563944980),(1944,33887184549),(1945,4565996803046603418),(1946,14539888238304782),(1948,11757088458445326),(1950,2310156276534588028047),(1952,24199113355),(1954,4006951489213650586),(1955,8877339875525173),(1956,34274895007),(1957,28501420683),(1959,2291987044768715311),(1960,8319690472528580),(1962,8883330581113012),(1963,50412664),(1965,41759374),(1967,34426711230),(1968,24199113351),(1970,17557083483807),(1971,16386434632887),(1972,33750620868),(1973,33201667738),(1976,4566244398649936060),(1977,8985233223136408),(1978,8883330574543013),(1981,11759152459979334),(1982,181071),(1983,28507736741),(1984,63279761),(1985,64087735),(1989,11759150178277961),(1990,9293627272469001),(1991,16593399683785),(1992,33191962760),(1993,8460704181212815),(1994,7588327068161577540),(1995,22967089928777),(1996,29031213191),(1997,16383207118025),(1998,8706511870202504),(1999,34290130110),(2000,16593127055053),(2002,17351061129396),(2004,16247378249867),(2005,33887211188),(2007,8178677569393348),(2014,923798907987089693188),(2016,16455819415183),(2018,16455825729186),(2020,25855600683096),(2022,17693313178308),(2023,32944007348),(2024,23380216818196),(2025,16866929109171),(2030,13449173378825263),(2032,11759356201950734),(2036,28501960856),(2037,25817071256),(2040,13494294972461),(2041,2254760798308279806509),(2045,4265433519931981),(2047,14960928038361670),(2048,4477021453319221),(2049,27702433451),(2051,1163753533169732058160775),(2052,1173569424516829970999),(2054,16310720088708),(2055,1173497824663765557310),(2056,1173353251734716185655),(2057,2292093078384443951),(2058,22279223282185),(2059,15696548432533),(2061,9024686268177518),(2066,25277581357),(2068,8918927670356148),(2069,32399263889),(2070,8670639898833543),(2071,3284752522136550928),(2073,1299467442984063494),(2078,28494080647),(2079,34139075191),(2081,15969947823752),(2088,17411578356890),(2091,11759150178277902),(2092,11759152459979278),(2095,49888910),(2099,1155105406568379756604),(2100,50675347),(2103,32945055924),(2104,14539887831195150),(2105,5232362018853),(2106,49888915),(2108,17205822579871),(2109,17350253701299),(2110,28494080651),(2111,2291985805800398353),(2112,16524007557193),(2114,17416687291012),(2115,4602480794114018950),(2118,41496696),(2119,16524537583269),(2122,24474890292),(2124,24206058500176),(2125,24206058496073),(2127,24202299088457),(2128,20080191621645),(2130,8953350879502959),(2131,16860746704530),(2133,13449173906783279),(2134,47270111824),(2138,14179207298191),(2139,29975465615),(2140,1967268544432590345),(2144,7259959083209865),(2145,34556985024),(2152,6885976769963000375),(2153,16520780027977),(2154,4331880677817272456),(2155,11978435248686),(2156,33864364156),(2159,50412696),(2160,1803272466924050954),(2161,1803272466924051981),(2162,17418833472196),(2164,8177084245774865),(2165,2365749696323237792904),(2168,14251322114314758),(2170,29979920429),(2171,21043877013010),(2173,25682861720),(2174,181069),(2175,1201717293819268169297046),(2176,8460705126259886),(2177,12047289496209),(2180,17626205091995),(2181,34279874207),(2185,17414267180191),(2186,11759152459977801),(2188,3699591022661129),(2189,3983269733644361),(2191,16589230005905),(2193,24607800977),(2195,7444423326557568022),(2196,15146913442949),(2198,9024756742971039),(2199,45956758),(2202,25855600667189),(2205,8317003665267213),(2207,28360124552),(2208,28367202948),(2212,27670125129),(2215,12955629014522413),(2216,17349582638796),(2217,4406377430949941),(2218,3983266372935182),(2220,8206289616549968),(2222,16380516458154),(2224,16315023723157),(2227,25869827763288),(2231,34426707137),(2234,4619862287038059068),(2235,28507685469),(2236,2183723492344356377),(2237,27971640977),(2238,38080593),(2240,24202298039885),(2242,16317309627028),(2247,8883330312673460),(2248,33887213236),(2250,8882986310277291),(2251,32784836625),(2254,14539888233848334),(2256,17350524261044),(2257,8670639898832007),(2258,16232983321105),(2260,7261183392096783),(2263,66928270),(2265,5588725321123257881),(2269,16808968735),(2270,8390120671074351),(2271,8177645701663889),(2272,2309561166894157870218),(2275,4476744296085584),(2276,8918858414271164),(2277,26267917540414),(2279,16524545215688),(2280,8988952148672702),(2284,11971017158466116),(2286,2183831177381321289),(2288,8809172580248211),(2289,1607748180564536662731284),(2293,7473269960647245),(2294,2183829662864013367),(2297,8918855859934362),(2298,15968196153389),(2299,16377552854540),(2301,10278585284708868),(2302,25547327118),(2303,7826077127370411),(2304,16593123117201),(2305,8811378329097375),(2306,32400286344),(2307,47497240),(2311,54604433),(2316,13449173781479983),(2317,34288004767),(2318,3982991493979679),(2319,16317309628629),(2323,8878850631330320),(2325,16313948932745),(2327,16796194523781),(2328,16797136160921),(2330,16249395452612),(2331,50425496),(2332,54353567),(2333,45956761),(2335,16796192172697),(2336,2292093694842789393),(2337,2861375151288637205525),(2342,34291966623),(2343,13237654154154551),(2346,29495847596109),(2348,32409246288),(2349,12955629020824141),(2351,4265430962446389),(2352,13449173369913903),(2353,67239583),(2354,17557339856543),(2355,16315023723145),(2356,25546276491),(2361,3982993913060911),(2363,10281883819592196),(2364,20432601665),(2367,50424478),(2371,8386822136166447),(2373,24200643124),(2375,12399071323275861),(2378,25811284544),(2381,10878111246901),(2382,4403268665779235474),(2383,12048903512712),(2384,17413998744772),(2386,17417757629130),(2387,32275021486),(2388,1025688344169342310921),(2389,27430826060),(2390,8458428907314712),(2391,16513096784408),(2392,16520779472969),(2394,8916240075401860),(2396,10877170663489),(2397,6020791612624900655),(2398,25854794056247),(2399,16731107859630),(2401,66965167),(2402,12389946041481),(2405,16237672551956),(2406,17418832677012),(2408,24205521631312),(2409,27835839121),(2411,17546997218948),(2412,17475993402465),(2415,17418828219028),(2417,17411307295898),(2419,16386434642598),(2420,17549286534808),(2422,34287992462),(2423,34426666638),(2424,34426707103),(2426,8988539551313567),(2427,17693180002493),(2430,14390073040969),(2431,8636833684348581),(2433,16520352670281),(2434,25786593809),(2438,17350249519796),(2439,17337741787713),(2442,14389804357263),(2443,25815756950),(2444,14318921349137),(2450,17482441617519),(2451,6132955483504174),(2455,7258443086093848),(2456,17549284173983)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28429,get4 s28429 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28429 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b99ae5265d67e5b684265ad46c31b08c1a1688996012456749d8566189802e00d92824a3927d159d26249d85660cd923d159c56649d824e18092621899d021639282493925e37c9c664349c5e71ca44e49f456749d80361599282265c35a49f456749d832a4939c5a49d832a493827e897925e1948dbe38392760ca924e0b786023a8925656786ca4638fa23eb9c7640c8eb29308c4a49b8cbe49a8b2e4d99265094c0362908a3e28e892624a8996266899e28789825a48b9a094969616f85ae13685665b3968a51496792aec92a2478aba0938b9e02392b20979efe28e8a1e01188321e7899e26082ca2ae8b9e09392b22d64abb2ae891e24998e92aecb9e0238b262ae891e7bf8bbe4ac85a22b24bbf2e7891e7bf8a3e4758b9e2479efe28e8a1e4fe8b9e0238b262ae8f0a5bf4b5b2478b5a7bf4bb759f96da10c96ed2e9cd068474b9f0f1898226583ca1ee4b9b59d969a13d96852dcd6ce59f841a5b64b5b00b8ac92caca3a28788292b2ca4228f8a3a2678a1e306a1be23e9c520c0817e51d472b24782261ca837e242e46e16a472b89f85a21bfc0868a046e7533814249d46db19a9319112c43e33499fa109990910fd9ee10998fd03fc02e1128c3e10f94362eb8c422c68b1603f8eee33b8d0a2c48b061b58846639829213786da17985d232085a62d146db1b684fe13c99c11b6d8ee13a993664b992a5f0806a1fa903e1bf40ff10f86da112802e16c85ca2eb8c422c18b1a30f83561b9a4d20c289ae4e291ea11f81a677b8d1e03f89091b9c43e1b6844a00b8bae31080362c485a686ca53669c46db10f8bae00b844a3108b1a5b4467f169a1b1112c43e19f872a1b6859a00b843e2eb867e616a11e47b872a00ba1ea3938e6e2c58b122eb86d21698226247a59a4d6844a32092b694f80a11b6e11e3c9467f10f8bae19f86260068c0a2ae8ef23c9443f2b2843e04c8ef21b985a640186d9187c61e52988d249a443f1b9855200b94361b98b1a2ae8ab210f85363654ab32c68aba007850e16384d910fc43e2ac4abb2ae802d1b9c02e09386ce1b991fe2ca80fa089858e0078eaa2b18ba628a84da17f46e71b586e52d1de8e8468d5e5444b2b15c824e00b9bd62c692b296f8c412b2c02e1ca8c3e1548fc22c68e6e3988aba2acc5523aa82252a8e65e4d04a8f5ee9c0529ac6d615441af06b80a1289e0ea0668f610bdcbc29348bbe0bd4a1737d896927dcbc2217962926bdb22934910d245cbc217748832eb8b1a310485f4e2801a806485768098c260148073418bb11f6c04a50c4717012871650c47a72259df11c5c5a6163a12911ec1264e244433a484423a340d780195ae115404b945944603582de716942e1e994561948dbe1c5a2065c79eb664f93fe50f815a31aa4c24368f7e11d847a0f6838a04080491e9d61e511477336fa1a11dac9c2296a15a93990262d89b5e8f1472741b90823fb903295d89fe73b4717496833a51147071c29c9e6d3871635f87d211c46df52c94f66e295110b6caaa0b646af3839b8d055c1c2055469707599c51a0c54e54e467f4db802d195c05e510462f2298da517ed3de00b40232ab802117cc5a6027407701da3f5054c35605445b7321844d15ed30601145734af8045154e04a11144d31a59d621a085f218b84d211c45473099191150e14a46344cf3809159008c0221c944c753294de52ba3d67c54443381912110fca26375442b8d494050f7c4c613385a90ebc41e47ea0490eac47275d804d0e6c0aa02940430109e49075c1d69939429075c65619693c5071c1c65db81d65d243970e59a3d071c1c6220439710a98fd0d9ca6a74e434b30b882d053d04617e405303e8052190413b0d08f724058f6e3cb8b320268aee1e0a2322dca34a033405339a814e699814e39a805210899b20d2824e04e83b60f28e5a39a8e824ac97026969a3665d96fe294a1721178bc10d2d2ea01f8e6a5e04253598966629442073ee87d903ec14e1b580fa3a09205057db7296c40fb16391de479813a09382261b386d60f280fa05392ea01f801a4ac8b227d2a32219f85fe101815e1228d121ca87e220b82fa56d813606bc26a846415f07b999903ec5a60f28206053813a4ba807e09392b24798d4a89f822e7c886423968e823888a5283780fa388807e006824e4ac815e6d28252344a40206b958e5f541af006801606b81b21269e09094c07e75781ee0568252463813605893c64ec93b64e991c62969a7655e42537108e465ab415f1f782520d282020579a490d2c91621881ed094cd224ab8d11081ce6a1698641053ce7e08182520534207081825339f824e98692c1081ce7e19086d60938e7e04e86424ba807e15093da50da40a34d8b226ed8da200682063ff938a16c83ca347848a6664207190824e12389864bd822504ed2ea01f801a005824e4ac8a2a2928a4e04e8e7e172854234c94364f6882a7398d0a33c88fe238864209392b21b383b61638226128840a06c8992072830e1e99a1d) (ReplayFast.packedGroup 6 0x10b40b702d8e7216d40cb02d8e7216d86d602d8e7203099525f196be5b08e5239d8e6a00d85be32f85b20c9845e0cf81c277ba1be0a882be5d4a53e637809a03283410cfd7d673e8c190c9c3260cf9a8e13b98d10cfc50613c98a50c9d95a61984f6647417705893a502dc6d639c97fa02d859691b40b71b58e6a39c824e05d80b607083c6698823200d83260cf85b216f857a08880863eda1be388868d0cfc24e4ac8a1e00da27608197750c9c3b639c996d081c78215c9f1a35a82063ca40b71b597d639a8e7639c86d60c98e5209393d62ab8aa602182de2a6823207c8c1a8a09c5a443958e710a4760b080b687f432700d8c1a73e85ae15e41f37a08e227a5417739c80c2693413304c826905bc9ea1c1870a2de9f5d01bcdba07c8ee695c89d60ca93ba05b93a62339cf254f909242a89fa27f8a5e2968fee3ec93aa4ec89ee05d939658093ae1d09d220cf82661bc9b1a01ba1c905dc64a95d86ca4eb860605d416f07c8ee695c832a4ee89d636e84de386823204189f205b939619283c24ec8a764dd832621c93aa297904e7fd8bf24098d4a2d88f9e8728e9a77d86f22f287a64eb43c30ca8dba35a9ff635493a905bd11e4458dba1179d864eb88aa05ba4be4ec416f22a89f227581c236e84de08c93764ea8a5e4139ff61f28bf240890263528d562d98fee3e7a1ca1bc87a61fe8cca2f3884a2148f3e1d2811205b41f307c85f24f041f336e84de08c860a357a3760f093ba4eda2a62758a6295ea0ce42590a66d7903212793a622d88a24ea93ae1c781f245d898a26c893e0889b19127c23212793aa4dd91764198935127c106275a3021f9a3b24eb91767809cc10f0ccc63c2433f2da89de1c3429b3c19c420a6864617b83273c28e7627b80c218084ae4d593be4ed89d60c993a662e93aa4139dbe40e43271809cd63ea86c90a6c64600d86020a6832612b93be4ed93b22758d6a165a3da4e74327526a52a0a6dc423c14247091859d08fcaf61fc8bee4188005030c23e34080c108fc6d697b80c303083ca1bb40c31b580c208f85663c1423f03086d65f5823e34380c27108ae60f49d0d08fc6b2030c33e1b5824e0a68f0603085aa0f0823d0adc6b61f6423f97487a9030c6d60a68f0697b83ca14a80c22e48b3e2d08b768e840c31b5829a3c2869a16583c20ad82be39d89a22d8823e17b82220938232030849d08fc2223c184ae4d59c420c940c3714a25208f80c10c9c3264ed939e4ef9c9e21c93aa2978bf11a6c9a20f286990a6c9a20f286d614a8d020a68ee61908b7e254844d0a6cd0e0cf86d614a8efe39d829a86f83ca2688d0e721869b0a7803517bc1624e8429b2a6824e08ca41e16a83c22df84720b7869a0a6899a17b433f26883ca1b5852a09382322b19cb24c58efe3c18e523438d4644c833e2d64b7716c85b50cfc24e0cf4b5b09385aa16d85b273e97d5268c3ca1b589a239a86423c28efe0118cf638485b21134b0b722840128fc9e63b8428b0a2827e94e49530fe85be72c487343293b51acc6d630640cb8788f6d015c056032452b14a859614a8aae2e183c21b58f061ac8f761eae1be1ea87db0a58ca91bbc5be16d46b397aa1bd14acb0e2c2824e2d886d616a8b862e28f063c28e7691886b23c186ee2969356710838e12b939e4e9852a4ef438f516949a0e394811bbdc4259646b353d917a74e468f0e797d519dcc6e1f64623965987117fe2de6e6918d15eda6262384f667545731e08b3228f8b75159d7d60b79c420939ee514eccce46344cf88c99750eac12e6e5406f01b853a15c83aa096859615943ef121848a8e843ab01b8e66398853a08c8a96024891e361894a35f84ce38585aa0ad823e10783f20fb89e60ea457339880924798bb101bc53a024857215e8e0208c8e962c4806d15ed1e639e8bb115cce021ac856714890cd158c1ee5f5450b54384b70ce927d127c036516949a5248f1a74e439f058832700d93b64ec93be3c6939d024c09218c91e639a8e7e756863103ec1ee072856612b8b59024c53a1588232366895233a84b603e85aa0e79e82190a1f601183ea48a91f6024849e0a3920a0c940fb14e8cea12d802e03e8d9a1a386d68c88d4a7568bca2c4857283d9f4a1f881ae1b386028349dea0b7850a062867696285fe3fd83d62d88e3a4308fe6377862254344b714ea32215e84b61bb802d12dccea14e85aa0e78f0a8c8857a36689527d5856208c9ec2190a1f670e83ea48a85b60cc91f632b88722c890b22a484b533ac53a366823e14e8d9a091a4760af823219785a65f54cbf16c85be17295c5329d38230b9ed1321c00a8194b032bf8b026b74c130d383561154bfb8e08a510e5c39667b443f10f97f11b0c33a1b046ef01486ed050d26205094852efd8162f997cd100c35610088992e7c9e63b446c34a086c24a14b9b36c9369159c5664b54b5b15992a52b9c5664a14acb3dc90163da8fba1e0a02a2f895c928fc78241490563ee8f2e80a81427c64a1f2bb8aea)) (q (ReplayFast.packedGroup 6 0x1b380fe29ca30a06e891e1f885ca6f3862625789920f8c30606b41f329c891e26389a66f3895d06ec24e08c805e31340a3028805206e40a302881bb0179d59028c5be017803650780da00b83ca0f185b207c85a602881ba47a81ed06ec62601780363448b4617f40db173805e0f8843603684ae6f5895a19040db0f8843617385ca16f824e08c864206e91fa47f885e8478e86006807e1ca83ca13b822e7c89d82294886e3979d2a036937d13bc24e24242c3221a1bd06ec3e210d864201785ce3a28a7609385b208c84ae08893d6021825a16589ae0b081b912bc5be127c05e507803511bc05e601446b521949a1e49d3906ec05e19081ba1a344672ee8c4d0f8c5be01783e1118ca9609385aa01782be068a4c6125856110bc26646f44232af8aae2b791d5105d27623b94b1102d9ee51a99f90e7cab62b38c32304438f2639f390b8cb120b3cbae30d428b524838e525426b3b98e8d097cc0e1d1413304c805e0a283c62ec41d38dea50e10ca3ed057cd7e361847104cc05e0a28bb204c86d20b8805e0a28c1200b8226166858e4ac89ae73680862648a164bd91de752413300b859a4ac8226017858e0ed83ca0a485a60e786d20b8828a028a11a07081ee08091ea0978d4a48691de7529c8220d840a2639f3e0578ef223c813286c96ae184845e2ef9abe5e69aaa2139985057c88e0b8802e47aa11a1b4828a0b38ad6074826a96ca1ae317815d09ac68251b425f00b859a4ac82260a485a6017825e09a8a769668e0e487426b84680a200b8b4686c9fe609a439f1b4828a00b805e08985a6166829227a92f64d49d4a798825e0289f023bd43932478a76245435f10c973d0b8c05e0a2841d04cc02e3bc81322f9867d0a6d5ba67b428b089839e03f8a72169802e01784162eb835e0a28c36485a43e21189927368b46438428b00b805e0d7a1ea03f829a10585fa2eb839e29c891e16982a62f28eea3088e4e39893e28f9918e176a0f20b8a11a0e4859a028802e38fa58a263899226f894608081ee94f8d46726888e05691ea15f84729738b6281f8de642490a241e8cda316a5b21b89e6a0a293ad0d7c0fe0a6805e10585fa0e7891e169802e0d79bda88980a1105c39e03f802e01785522c6859a47fa45e398a32230d43c3667841a5fc439f169805e0a980fe1f8829a3bb8ef234283c20e781ad0f0c0fe29c87e217e882a1c881ae19e89ad0e7c67a17a43931528a8d04cceee04c435f0a680fe01785fa0d79bda3988392206859a47ea5bd0e4c0fe950859a4ac435f342820201f859a47f432714683910a6c29a143802e0a680fe0c991fe0d0e45e08943274798d3a1478e627ba92b2248429b017829a2ec82f7398851683d429b0a680fe0898a72247832600b805e0bd8a6a0d085e2204a1ea7a243431788a72247896a7248212144898696280a2179833f12382010bdc0fe29c802e15485e219e830a0c182f643f89921c89c910c9c05e15485e6017829a03f832600ba1ea2659bce3e182250c9c5e229a429b0178bb10a2c31e1b6425f00b805e3ba8eee19f8b466b282cd017c6d6017425302f8d1507ce0ea740853d065df0643d417701f91fd017c176017a1bd05dc05e0939fd503dc06e516940603d94a101bc3364de93124ca95aa4c6405f05d805e0658efe165806e5f54197017827e73f8efd05dc1767109db905dcefe017c05e18c416305897d5032c9da2759339030c8c206540b7264828901bc03612b939e01b93bd017c0ca02d8e7239d8e6a030805e28e891e09396b64ac88361bf83c60948ac244a96e5017c6d607ca1be0a680c239a8e763948e721b5805e07c80b605d825e0c9822238885960e7432786f82be07b83d694fa16e32f429b39a8e5239c86d602d81f205d825e16f80360a781f21b5a1be39c805e09392b20408e7639a8e521b580b607c8176097a59a0a683264ed85ca07b822e7c8815a47a85760649f3e21b8c924f1a402471918d0c9c05e1b581610a6d3b212b948d097c24e105a1be4ac8e220979522081425f093808695aa3c2097417707c805e02d86d600d824e16c841686f92b23888102058829a4ec82024ed88fe05d85c647041f301780b61b58e723948e7639a824e08c8a9a0b79dee7168a5232f84160c985ae1aa81360cf808647681f244387de06397dd0cfc036551953613d86210c9c24e02d8e763948a9a0179dee32f84167168e6a08c9cfa3ed8eaa7f442074ec84ae74e4177815817504ec09e4e9405f02d86d60d786d60c980b609380c239c92b208197f65fb97d20f183b65cf97ca0178b3204e8aca175846611a846211b97ae5ff985e5fa42070308e6a39c86d602d833e09384220d092b24f58ae20c99546668863600d83c60ed975a65881da08143431b5835e02d433f0cf83420d7c326105434309392b296683264ac8422282927207683c65d6433f00d833e60097b216b84f65f8432716c833d032c35e02d80ca16f8415032ce7239a842e00d40b739c8e6a00d80ca02d85be) (ReplayFast.packedGroup 6 0x27289de4cc94f652c913609f80ea4dd8692191950a53383a2538442f06285921a884b210b830d2a8c02e524a246759941a0638a8f80994e129fc02e770492368397661e09a050b8c92212784ae0118e620b8492314d892127dc02e5f5492347992b22488a7e29c92f64e389f6264802e98b4a7f47992b2248921a01f87e23668a7a27d845e29f83ca0ed84cf68d97821339a5929fd1e64ac89223668a7a27d8b223988836367802e34e8f061a98791248c7661078e624f689227aa446797886aa119846d1fcc02e526459b00b949503fe1be00bc0fe00b41331fc843217b402f00b8132127442310699a903fc59a03f42ef24382ed00dc036108440b00d840929ac0365e3429b00d8299074c036074485700d88550e7c0360e74a1f00d8b71285c0368fa4a0b00d8c11265c036265444b00d844927ec0362fe49bf00d8ca5269c0365a0480700d8805134c03613440d700d80d50ebc0360eb414f00d814d110c03611049a300d921d262c0363e346eb00d86e925ac0367f8495b00da2e90e5c0360e5495300d9049251c036828493f00d91e1164c036164490b00d922d221c03651e486f00d9289219c036483486300d922119cc03619c42a700d82a512ec03612e484f00d8e151abc0361ab456f00d856d009c036009484700d9d6d204c036468403b00d8039116c03611647fb00d8d650c5c0360c547e700d96351f7c03698c47db00d96d91eac03676c479300d9c811d9c0363f0445300d84511cac036971471f00d93451c3c0363de470700d9e911bfc036884452f00d852d111c03611146ef00d90f91b8c03648c46db00d96551b5c0366cf426300d82611b4c03645146cf00d95ed1acc036758469f00d90f11a6c0361a7468f00da3911a0c0368ae467f00da1e919ec036639466f00d9ee1190c036320463b00d866d18dc036604463300d9719189c0365c5462300d9981184c0363a4460300d9a9d17fc0365c445fb00d980d17dc0366a645f300d9ab117bc03667a45eb00d997d176c0365c345d700d8e99173c0363a345cb00d8e95171c0366ab45c300d99f916fc0365e745bb00d9ac116cc03659a45af00d966d169c03617d459f00d9789163c03667c458b00d99fd15fc03665a457b00d99ed15dc0365d0457300d9755159c0365f9456300d9761154c036664453f00d983514ac0366ae451b00d9ac5145c0365e8429300d9acd089c03668040ff089803600b851600d829200b92b203f91fa47f892229c896a4538e1e798871683c851a04c9a01146c02e184a1b10a4c03600b92b214691fa089a59a35f8e626808ab20a4851f45c9899146c132472435f0d797750bbc2ee141451704c8855141da3e00d99ee10c97f113dc0362ed44f300d8f5513bcaa20cd8c59103c03610344bf1f38fd112bc03615440bb1d989ba02e8b5d127c0365b444934439cfd11bc0362cd44632799cad09ac03609a44571688c19113c1323be441f00d841d10fc0362d49f26115443716892490f8c3c601143bf1db8f910d1c3b6011434300d99f50cfc32a0cd91b64cd424f0008f2a3cc800507cc0362b641af1628049068c47a07e416300d843d017d8fe13899cd014c1323c240472ec80370589c5a014802e09381a216a81620b781f2881816201480360b7863201181f20938232017919a73e971e7ad8d9a16b85ba06b8c4a1508d120f2834506bc1622a681f201780365bf834669b813629f41a3014802e058824e99841630148632014802e7ab803605893a259681f2068805e4f0835a4f19c3a4e78dba8bea2a5058c05200b8161036df2e024defa2cb4053036805209391fa06b405303680920cf85c2014864207c81a201796fe5c0820207b9e662188dcd0cfc09219080da39f849d03ed10e790405306b81f20248642093805e38381a203696fe5c0805247e849e170833d024c0da024805e70680fa014834107cc1ae0ef83e203e80da01481f20d0c34203f43e30ef802e07c43bf068805e11b81da5e041f30178ae6931929106ee5de12fa5e106bc0920179c1a06b41a30f1809206881af011844d068c3c6024805e70640fb09391fe036c0920179a665699805024c09218c824e024802e03e80da7f540fb036809231e40db16585b2024802e0fa85be10d805e00d81ba03698be06b827e1a540db09385b2024802e0368d9a7d581ba18e81f206883d217285be087891e24b83f610d804608c805e6fb824673e80fa803972a5a884921fc972507cc24e16c809200b80da7d581ba0fa83f617282320ef83b200580b237180f9068c24e024802e10d81a20f582ba06b41bb024802e036824e01785b27afa34226d8d9a27b891e0fa843611881af093809200b80da16c8d9a27b9b226c697d5028c066219409306b80924b980a106bc0da024c226017970202880fe29c891e06b86ce17387e21728bae0179bce4d68626024a462724898e2648ed60f841af1b380a217380fe172805e169822607c8ed606e80fe1f889862a69ca639f81ad06ecbae))) (q (q (ReplayFast.packedGroup 6 0x74e822a1fc943224c81ae95581f218f41af06b87a51fcc10a6d7893a1bca08673f472729d89ea72785d687284762f28a0d1a3c02e45242f31a382f11a6c02e93f459300b94a1142c10604e44b71ed813910bc02e3c287662159bda12741af2f28be24fa40eb0438139032c0ca53a87f2543833a0ca833649f93be5c79339032c7f210b80c9039c8a23a740cb16480ca4ef883e039a649032d3be03280ea1a6951903ac1ae209950e16487f250884b623e94d225c80ea54a44b714287f106bc826543883e16487f2508869a54681ae54a897253488fa12d469b1c9882506bc02e1648cc63c2816f5a3846d032d50e4ef883e16480ca54688aa039802e32e9af503ac6aa0b78e0222a8a9a20f87f21f8869a8f994fe85690223fba0ae0569eb693c40cb4ef80ca039d50e06b87f1032c7f24ef88265438592508952a25c94d203980ca9308dbe40640e74658a62296952605b94fd032d0de40c9c761fc950e164942254a897253480ca22b927e93c950e1fc9196039827e53f89c203a40cb465a15a2a794fe03980c9209d50e16487f2508813a00888a2274952a196882688a8a1227f9721209cfee3fc9022436a13e280a15516ac02e16a472700b949a543890212d46e31f386cf7cd8139164c02e164949909cc4b209c466f1818049164c38a579452f2568d0a29a43a321a830d0cfc6f674e42673b98e02745823214b402304e802209986aa0cf85920e88ee63c886ce43b890a2098c4a3228d4a53894f68ee94cd0e8c6aa73e8022099833e716946e04e950a36e9cf6428907a4248f8a2da870612c82de38693328d9941a88588b20e89c8d164c33e19b95110cfc33e008866e710a61d0cfe49a10f9c421aa8022099813a77ba0be931818e0cf83364c4932a030cb6a1c99b35008c02e19b93721b8926225ba49a00b949a710931e04e859a2da899a31285920638022759847651680c23c48a07428907a338459300b813a2668c4a166949a710931e2518a06164499b00b859a5269c424c782de386a5ea97688b2516818e2a3a2f225146e31aa9cfa1b8494700b94891b8c6e2249c02e4c746e300ba60919bc43e00b8e269328e2619b86aa1aca4c647c8fb633f8cee2a0820119bc02e11b8f0a977818e5a346531b8a35d164dc5a516443f0b786aa78286c90d6c41e12b8b1a30c42eb7e0843d099d50e06bc3367109339008c02e1aa82de3869b4a1f3a35e266892a249a3a20668c4621a802104ec13a49989460ce94b104ed4ba00b813a25194b206b826653041af25194b20ce926652c832a0ba93a606b91564669eb65c794ae05691c652a42eb53994b106bd4b652c832a52c93a606b82670cd9c424c841af52c81ae0ce926506bd4b252e81ae0d6971e53941af52c94ba27594aa0d682ea06b94c236c94be19b94a625ca302502902289185923e2a25e51784b20998652155466f3838846352866e716945d19bcdb252c89d6771909271d838a93094090d6c02e77093a506bd4b24e994e652c9c4219b945e530835a06b466f71094c252c9156389865278a86c246694ad03ad0222ac951a5438ffa46583360ca933a4ef9da61a480ea08885a253a94fe7e8a3022968d4a35b94d224e95261bc866d2acd50e465904e53483360ca933a4ef93761a4a51e53f452b3408d0614a4aaf15e85621df85ed2a8c78218d4a8f00b94052a2c02e3c282252a0c07e011496f00b949d251c02e52048b31ae9ed63b8484300b8e1a38387ef3bf849d1f0c02e52288b252542c300b82c11cac02e4bf44e76a284e6633451f147822514ac5f2145877e14a46cb00b8c19115c046115841d19dc02e10c822634384f201189026eb85ee19d82a653386ca5298782158a5560ca91124ea46cb00b948619dc0461f887ee04c9d26141447700b9485115c2020f3825110bc32a543441700b86750f6c4be6f095f50e8d59698194b50e4c02e115438b00b8a810e0c3920e29dee0e0439300b9492196947206294190e2c02e3a883da3c1896e3d3a0350e0c02e0e88ea236c94920f694e2506a4c24358fe63788d4a7329c5a51b865a10b8b624608392105804a11d94f678a95120e081fe4cc94ce7768dd20e294b204293cd11dc02e50694924fc87c25338dd252c441736c8de2352a0024bc951253d8a763f343db0e8842e3a883d90e4c02e545949251b865236c8a7e4ed8a8e11783923e89c768e5a4c23128f4e40794e10e4c02e524951619483a210b86ca48483da538839290343db0639e4226489b20f698b646343db2d881c22da94b2105a37d0e4c02e09b949219486ca18395122a3845e0b783a22a68db22a28c6a93090d64369cca3df907a46f84b2251872a0f683922f0847653d815a2469e42402899e1d0884288994b25339f028a795092a3c02e2a0941925bc02e3c186a2687442f00b8db25248de64248f8a71d8aa251b8652791a396544896e10b8f4d25bc02e5248db2379909271d8aa251b86528e58c4a77b901e2a394190e8d50e36c918225b92aa) (ReplayFast.packedGroup 6 0x1da95010e5c96e0ce804a0ca93c20cd933e467912653b890a23f94fa1a288620e588a204e8106168883d0e5c40e0688395242c96e0ca93c246783364cf833a012912653b94d6242802254b897291d9425242c96e0cd933e0ce9daa012483f105838d109c42663e4813127888221547db181838d1eec1c227d46b327c813919dc6b2204433f0cf97a5195df2203f44ab1a984a918cc36a0278871189e22627d45ff02f922517ec9d627294f503dc0f61d145db1e08a1516bda221e09a39163c44e089457307680490e4c7ba04e438f15c838e0d0856216b85da04e8392215858e90086763438aa217e45db15c820215c8902163c36a0e38342011841e07b91ea0f2858d16cc83e4ea45af0e38342107857216b8392240879a0da858e47a81ed16bc38e0119bae3d18a7202f92b215c82e275380fe154c02204d438f0e384ae0e485525bc855204e85ae15f45530e3839215c84ae2c688fa4f4876e16b81c215885b215445c307c854d16cc3b612b45af0e383ca12b438f15c8bae195838e16b890a07d8b16423847a060985a0b38e0e1f685b20f580624ac45b30a99bce0f5808e41145af0e3865615c82a6089897a207881a23e82e204e85c22c69bda39385b216b93e212385e22c2854d16bc63217f878216b45b316c85da1e08625170c5720e3897a1958a8a20785c125ec5720e382261958c3e8478e6e170c61e94f83d50e3c65615c838e2458902170813a1279bae14a491707d91ea347438f1958572342890a07d80be423838d23dcb0634188fa616465707b8572080847a2c191ea1008d061538225050c33a05045c32068d0634285c1188c8f604e45c323d895a04e45bf38085d5163c5be170457f1588622163446b0e48d0a011846a15cc04a15884cb076856511accc607088fe2409bae04e8572158858e19585ed0e4c202245438f07d846a2c58cee2eb8c42398838e6eb83d50e3c1f611a8bae0a9838e0e484721328979154c58e15f8552170a552159491707980491c7c9161c74a030118b1210d49cf4468049270cd0a11341ef07b81c9266e53e11f81cb0728049264c27e211493b50693960ca8a8d188c78217b45eb008854d171ce6201441e715e81e6158452f15e858e1de85ed14ac52a14b45bf332858d16ec5be171878216e457315c85ea1e08621242c7b629a813922cc90204e48af0278525211dc6a46b482702780c91d4c94622a86bd1b0c4fe93b461f12b867e26593e110fc37216a4437011a32a12b42f31d48139098c0be307404b10f882649d86c220992760ca924e492843e20982f20128262153836a4a180ca36c92762758e0e716a4764979256817959e7ee91aa437a4aa49a42f316882f1098c82610d82610bcd24a2094263209924a2099276098832a0e2924d098c43e20980ca0129256211926e4a18db238392760ca924e0b782624d9926a04e861e75a956e49c8d4a29d82f1211c43e209928636c92762758e0e25ca4c249a90d63b0884510fc43e27d46cf22388ba1b3489b1688715221c0221aa836a2269182221489b0da889a0da868e221489b0cd9c4244188875868fb5166ca7e032436b166950a22193ba4639c420da48870ca9509073d80692c81ce614446b34591ea107402f00b84690d9c02e0d940f700b80f5210c02e470483f00b91b10fbc02e0fb414300b8141209c02e498442b00b84290f7c02e0f7481700b8ad11a5c02e1a547f300b9b811fbc02e592474f00ba3a11d1c02e955472700ba185027c02e027406300b80611b4c02e6da46bf00b94911a4c02e516454f00b8f05149c02e4e8441300b86bd0cfdad21df9ad50c6c6d26be427729c9baa09140bf00b82760c68c161fb92b202f82de1a6431b00b827602f8a4e708804623d92b22c9808e1cd8dea3bf88550a2c02e3bf42770a9827631c8bf602f9f1e149802e153427709d8c0e2c9804509dc0be0a2876602f82760a2ca4e28d8a4228a935a323889909dc41e12b831a33b92b220680be28a85320f183b6143853672c913a97383927288f4502fc02e09d8c1602f828a1048e1a3bf428b210828902fc27602f833e104c02e4ac82660189bcd0cfc28a02fc49e00b82763058b16206834e0cf80be31d8b7e43a841222140bf00b834e1a480be22143939739c0d09dc02e01192b209980620e488162028a5209d88551a4ceca1d1427700b8e1a09d43931158391153c0225f54393011833f0e492b10a2c67e01189966f342773838efd099c91e2ae8f4508ac4760cf813906bc02e4c7854e306902a3f99e0635281ae008828a383838a211847662d80f506bc02e4c78dba275902a3f98de67818aea4089c763e2826e1db81ae164838a2a3866641a82768938eb231a874d06bc02e4c78dba275902a3f98de62d89e063528f4a4098f9e09b8c1a06b859a5708902099826a36a894674e8bca11d89ce1e941af00b931e36e89d640a8fe63798b627819026306810a06b89461a4899277d41af00b8c1a3808d4a6d78f9e4c789d622a8726)) (q (ReplayFast.packedGroup 6 0x4d8072068825338385c9068c1360e3835e06880be0279bca7e6813a1e084f1068c07204d86d604d804600886ca0e38072282869e38885360328022012807219b86d603e859274e86be3528b9904dc02201281361278d0234284ae071908e0f541373028c160e3802201280720d383ca04d87164ac8606068888e34293d242e8766573885e4238e0e11784ce18480ca1af85923529a15068d2b204141370f28c16008813634281067bf8e221b241370d3807206891220f2806201c81360e98e0e87541cf3838611068cabe3608441041c7b604e810606885ae5db41a31de87865da41071ed810604e417717b84265fb410768e97721df9a25021c35e0e34023008841e13d80720218a9a38385d604182e205d82de2948bc2801a5a60b04177008810602185ea215410738380862a6802210784f6041807211594fa23ca006901408703f85a2040871603287da22b40230418086008817623e88e615480fe04081ee5ab81a105dc02202181062c6807205d89022ae985a8478e0a2ea89a629482de40380fe068c5a247f41770088086041813a6eb81a205d8136342a11e03f81020e3896a469878207341a30418b1a0a98a9a04d8d0a616a11e2418baa06382d504dc0725bf93e21d9402302181060a9807208081fa068807e0428102269876628780fe393818e05c8fb600882fe04d91b9073cb1a847985a5508a15021ddee041817602182521d980fe3988e2203f85a20eb92b21ba8205021c982267892a03f81020a982ca021865d05dc07226189aa28c806205d89a207342530418b1a01c8e0e0f181ee47a8402121899a08082a6094837e02183ca09aa62a847a3fe342851e1c5426b04182a63838252023845e1f88c1615384cd094d1fe702865d041c072265867e01184ae4f8838a12784ae011899601c867e4f880fe0419daa1608c16342813a210a292058410712b804603f899619f80724f8836a094810612780ca153a58609a410712b80462eb810623d832726683d509ac04604ea39e2da8679094c36a08081628bd8106565422b206864d073c2ca03f41331d3854d03ec47623186bd027c26a17b407329e807204c80fa0738a22107888e09481fa027836903ec13229d8a7a03e9efe01c83ce08a813a0e3826a1df835d09ad7ee10c9a2908ac0fa0738a7629e9efe01c8a22815836a032873a72a8631073ca7629e80fa01c888e01281ce0f39d0d073c04a050813a2239efe1b2810e1ed413329e80fa01c8e6e04c804a050813a012888e1d9a11e0738b8e34741cf1d991ea073414323488be533413303e8e6e29d8a7a7bf807228a8a2204c83c604e8b1a1d9a11e22381f624591ea11e916a2dfa23e0628486134a2920cf94ce4ea94da19a95e104cca7a03e8e6e1d9a11e29d9efe81540fb0118e6e127409f1ce91ea06386ce210407308a804629d8a7a01c822a0278a2a38988560c98e662a0814207a9efe0d3826a04c884253280fa563a0fa254426b7bf826a0d0432701c822a2158e6629d8a7a7bf8e260e3843209ada6209a832667584ea14c871509ac4326989a2a6238502417871614399d5050c04a05086e508ace6e09a822a0f1849d09ace6e29d8a7a7bf849d08ace6e1278e6e0278a7a68d822a2e9876508ac07239b809e29e87665e09a5a847878204e890215c409f1418e6e692407301c826a29d8a7a0119efe5fb822a0da85060278a560e09d3a11d86be103a15a04e902623b8f9e76489450e0cbe211d422b29d807209a8506240809e29e822909ac07229d8a7a39b981e1d9849e2e99efe8479822606890204e87820f1974501cd80602786ca0a88a7629e8e6e0119efe399980203297fa01197ee01c871635a9d39027ca7629e809e15998061818e6e399871601197fa1b298027bf82a25fb807314385325f880725ec409f18a82a60278ee609a8e7a215409f2958a7618a80ca17e83822a790223fb97f2032809e29d8a7a295890223c813a1a2876a103950613194de31a9dee505476b53694c636c9e9e77b940d103de5a6d88222352840d1a2d3b24ea9b564eb438318a80ca0e0809e4ed426b3b9826a6078cf242e43830328cc60e08886545462b18a85c2601462b18a88264ed462b0da8a7618a868a45d462b0da8a7629e8a2a18a958e881815a063876a53294c647181f2536476b0da8be21da94168aa94dd1dac36a856902e41ea29e07c854118aca7629e8a56288862a2a790263e783361d1932e2f887fe200813a1f290c51a2c0fe856902e41e90263e78a7a295832a2108be21ff8802339813a1f28b623f293ad103ca7629e840e39b80467bf8951103c49e7bf8965030c0c254443972a19ffe25f40c325b83360ca833a4cf93c201280c253583965099c425c7952e25c94ed0e5c96e0ca93c20cda4764cf40c325b832a4f083364cfa47625b832a4f083364cf833a01280c25c794ed030c396509951e103813a03080c9103c39654788aa25b94260ce804a0ca93c20cd933e4678106769937623e8222) (ReplayFast.packedGroup 6 0x29e88361f387c607f8d4a22380ca277848614381ee056859681f8de24248fee79c94e20ce8945082c0220dd81fe2c884ce082827a115894200883760f184ce083427b0bb83fa083c72a04ddf320b2827a04d420b20281b607f8b2229e89560ef9bee18882ee0e0820a08382fa3ae854d0d7c6b227b84550bee05214c42db1af9d3a2e685910b5c2d60d7839104ac4ce073854e173410f14e810e04a86b21ca83a504ac4ce04a8045085c232085828e853412b04381fe29e84ce04a88360f09ba104ac1b607f8b22043862234e8a7a08c880a1f487d611c82d61539ba204a91ce257828e14841b729e84ce28e826620d410f04385e2055c4ce107410f38384ce14c82da20287ae0bea3e6043866e1078a962a685ae174815606d86965a947af07f8b1e7e9464317486410b6c2da07f84ce1eb9ba201147af29e84ce008895e21382126ef85210b6c1fe34e888e29e8232260898614e8e4a1eb8d9e27b87b20869d320b69b4a1f184721ed872a19b47b70328d4a0da854e2da8dde4248fee1efa5861ed47bf538932a0cd89451edc36a1d0884a9568c622a3833650647b307f8d3a1eb8d9e27b80ca14e8d4a223a14e1ca866e0da854e2da9b763778c4a28147af07f8b221e9c4ce01147a316587291e7c7ce7658c2a20a8082115479b15480c11b5ca2229185d50a0c2821b5479716693b5189c4ce189478f1cf839110ecb1a0b38439184c81a1cc436318483611dbc60e1af476b012810a03b87311d6c37e0da475774380491d3c65e0da47373338d160da42631888d1609884b517fd08a17f8c1d1cbc44201881390e8c2961ad83a290d471f8e580c91a7c7ce1a7471b19a89ce068471319f84b51c2c67e0da46eb05c88451b9cb1e11546d70b889b91b3c6b214282c91b2c1020b246af05681ed1a8c2e60f0895d136cd3e136469f0bc887d070c1c297e468b070a561121c1c21214203070890d06cc1c206c41b707081b5012c20201241fb07e80490e9c3a601243870e1804903cc0f2012467f22c8049042c10a012450b142804919bc8fe012466b2398049197c8f201241eb07a804903bc0ee01241930648049062c18a01240df037804905fc17e01241830608049061c186012418f063804905cc172012417b05e8049195c02220444630d58461194ca961c7405f017857910bc02210b45470088545193ca5e1e946330d589ad0b6cace0b6462b469838d009c022009462700892ed187c88210e41bb70e81b900dc02200d42cf00882cd184caf22c0460700889bd0d2c0220d245fb0088fcd17ac02243345cb0089439170c02224f45bf008886d16bc0224f24583133a54915cc0224c3455f008855d15bc02230d4417008841507fc02207f4553008923514ec02249445331338989147c02230f450f008886512ec02212e450300893e513ac0222db44d30088c01133c02230b43530088351131c02230944871db8911116c76e1cb44571db873504ec7be04e44431eb813910cc7b204e44271c68139103c8de04e440323a81390ffc79a04e43fb1e781390f0c70a04e43af1c481390e9c8fa04e438723b813903cc0f204e43831e381390dfcb8e04e410b04281390d7cb8204e42ff1e881390bbc79604e42e727a81390b8c75a04e42d71d581390afc23211c429b2248fd909ac60e0e34253331805108bc54e69b4103040804907dc15a97641cf0088a7a30b85bd072c0222b781c900cc08e7bf8b2684283ca00c9bae27a82660d38062008843e78481ce15b86ae28d82e6411828e8d141cf0d3802210e83fa0fd83ea48e87567039ece0a38cfe9539dfd072c55e17541c70a68341069c1c6068c1f60124123345853900cc06202382667bf9bae2c9a10a00c812272e9e0204dc41e02981ed048cbd235f834e0088c02395855e36d875608b9cba7809f2207b804e0ed812279e8b5d04aca9637289b900cdefe6db808e2c9a10a6eb802204a8e0e175861230083521c9a05a00c854d04adefe0238b268429b6e0d38062091802207b8126048812a10783523838612043c7268f9406301881360439bad04dc06202081360439e3904dc06204da4ce0af8961018c0620f181370088459018e45604286c9008c0620f880620f1802101cc3c215e402300881a2170849d008c02212b807218783fe19f89963838c1606882de1a895b227e40230088d0a127402301c861e00881a6243a472068412f340849d018c12e01184ae2eb806204d985a2c180720c9861d04dc12e0118136069c80e265802218941370089d0e012412f04b8136018802201c8e020b885d62ff89f60d38b1a279865104dc136018a11e2698a1e01c8b1a6169bc60b781a300889f504dc13604bc12e018854d04dc07210781360498e0e17591e601880220bb826a06986560fb413700881c904bc766018807204ba11e094412f01880720b881cd018c13601c84f6011841e0688bc238385d62c8826a006812e0e18062294426b01180721078e0e17580221018ac61b28e2263a41a3)))) (q (q (q (ReplayFast.packedGroup 6 0xfe801602c840206f8426065801e0e082622478a9208c8a2602e894e02d86d226e41bf206a2c2065801604c83fa0bb80bb6418729007c0161ee881a02ea2c208a813202c83fa2a480160e082ee00e81ba06f801e26e41bf5a781da59c401f007872a16885961c584da3ab40bb04c842624780b21008a922068b1600583fe0fe82ee00e84ae0a995ce10da62a21a8e0e8f980260f590462d580b902cc1320fe801606f881a0808d0a0ff803a57384ae04981b202c83d506fc3ea0a041bb09f8729065c7ba00540d71a3833a46040a726684ad005c1320fe803a0e183fe0f583a60059b6e19f80d607b80b212b80a609da169035cb1e00680d612b804607b8a02266848285a8bae171a16e3958e7a11882de150972e294401704c83fa00e83fe0f5867e0e1819616181ba15281be00593f612b81ee7e0899a17985d2843820f150822d06fc03a06581ba15281320fe83fe16883d607b80b212b83de02941bb06581320fe83fe00e83d602281ba02c84ae01180a6090822906ec1320fe81ed065c1320fe803a0ff83d619f83860e9871612b804607ba0062668b1685ba16a02c84367168e0e0b783b28f98abe80b86420a7413300e87fa04c82820328266085803a083801602088060c98196197804607b83d62c58d0a06f81ba1169c5a81f828e0a4c0f61d186be538941a37495150a3c27e27b86c9065c03a0a0820e04c8806020832608581c22a487ba01181ee1ca83d62c5a27e09f845a71689ee125413300e8132065804504cc03a1fe803a011a1a62a480820a0821600e8b16116843607b891e3838a7698a886a20ea3fe29481323638e623ab871504cca761f99ca226381310a0c03a12b427718c85d27874263168872900fc03e006802a0988729099c01a083426326487b9093c31e1494217022820f06581cb00e8045065cb16184415f2a38c5e164413704980aa06c410f411863900ec10e0dc803a0a08b2604d9bb60a283b616a82b603f4137014828a0d3819616a410f0f1837200e872a04382820308716012881a0e9866e19a841e0da822618283ea1af89462a38a6231886ae039410f0dc803a1ca828203087160238b261bc87321da888e19f83860da822618289261af847625189da84c8bda87e864d00ec03a223828e0dc828203087161bc80ca357810e0da805204d829218286be275a132409902a6d79f2a24d83c274e413704383720a08216366410f0dc828203087160328d5e0a3803a2068b26023835e19b862211583c604d89568cb403b0a383720a087162c9808e0d782660d3820e072803a115824e29c9d4209d80e20f28d220a28a960af81a63709c1d00ec3720a080c21c580ca357820e00e837e0149a7100ec37203a828e072810e08387162c9808e0d782820d3813a0b8815e34882620a28ec61658039072c20e0a387e20dc87160a08c1e072824f0da80c2032805235782926be860a23386bd072c0c20a880ea032805235781ca5ea824e609420f0dc8282366828e0838c1e085c9560a383c20da83721c582820329e627d580526e98b6a1398225083c3720a09c323669e620a383c62c9808e0d79f320d39c2208382150afc10e20c87d20af428f0dc8b26023873203a828203087160d7828e09f82ca0ed83ca6db80ca35782d61829cfe73e86be164864615642d72a2846a0a4428f0dc8b26023873203a828203087161ee80ca081860a2a2867e012428300d803109ec4020da421f00a86e9085c21e013420f1078126069420b0da80526a9420729f852507fc59e1e085f5077cb1615b41cf80195ae10741cb60997aa0779af904ac37a011410f00d9f5601183ca043836a1c5803604a80c1057c0c20da812b0328052357831a6c08cd66c1410f2af8aa600d82323468b7e1cd8c7e0a2403700d812a2df810e0d284ce16086d600d812a7e789421c887d628b8a3a2af8a7a1438232011873697f8b4a2d3916226e82160a384121e4412b07f810e133823204a834a16087d205786e6023804504ac0360df803616b8036133810e04a873629e850e7d08cc104ac10e29e84ce083a0dd00dc12a00d84ce04382061cd8b4e0da80ca055a1d229e9f9e0f086a2252844100dc4ce04382061cd862608c820a29e8036073962e072420b043836a0328156081a1d229e84ce08c820a057820f0f09ea1082c4ce04382061cd862629ea0de7658cb5081c3ca1e941b70fa8451055c4ce0f8804a043c7a614e81fe352820a0e9866e0da80ca2da8dde082866e153810e1c1823207f81560088b2208283a60f1888e352866a19b820e153828207b827a05690a640c90923fb872606d8a7a39283aa0dd84ce06f9c1e27b835e20d87c60819e7285694e10a0ca7a1339f2227983be91a427b0fc89e60fb420f0da80ca2da89de29e84ce37790924288fee3f887be1d0878a1bc88361f186ae79c420b0f184ce0558a7a08288361f487ce28b86067d481b607f8b221ca820e18886b20b582be1538d320a081ee0fb81b1083c20a1ca84ce) (ReplayFast.packedGroup 6 0x3580de10388e20da9eb621a80c22238a2606686461ca87ba3af91f21c580ee0ce860a5069516567946d03bc6be05785921a48a62274a021039c6be0579b7216440df1e8808102ec72a71087b902dc02a00dc4ce4fa803502bdcfe8d780ae06c409f35780c900ac02a021c08200fc38a1ee402b00f80b602780ba00a8086020836a00880c22f781da5fe409f02e802a18880be021809e215878234384f102ec02a020843a11e8d0a57340b700a841e206862a25a842e34185da188402b00f807e0d3802900fc02212b8046265881e2eb8652270849d00ac42e238802a02087ba2a6803e2158766207880e177863100fc022342841e0a281368d7402b24a808200a804e13d8a1e11e803d00aca4200a80aa43987b9020c08202d802205584ce00585be14d804502dc0b60a980de020866e02e8ca232680e6014842e07b856a30a81b502ec0de02d808219b80b9029c0a60f540e704080ee96b80fd037c08219b858e02d80c2020866e113866a0379a6e08081b62f29392030871618282c20e286be16485961498a623908691037c36a1fc860a22684ed02dc08219b866a02d8cba150844e69b40b7020866e2a2812e020866a19b80c212b83562a580b6039860e0118e1a0fd80de07b83d60ba91f285a40df02080de03b9046013892a12340e702083a619a866e0da80c225186be2a380b229880e6056816a8d7852504bc0c202d808219b836a19a83a622380ca0148b6a04b851a0dc8a7e1c5860a05b8525034c95a3b180d1053da365e0878269640d307f860102dc166020866e0e980c20548b3e02d80462c1a10102dc166030815231280b62d8808219b836a19a83a622383721c5814e1078bca336908240ca1361af94e218287420349e51053c16603081520f3814e12281ed059c0b618f8155054c14e02d81b63898b62020866e0da866a0e9888e2f28152270822605d871618281661af417702d9392053416784d87f26ff415305380b62f1414f2d8808219b836a19a83a622382322f284ce05980c2339906e4208fee71d903284d86be50694e290e993a18b93b607d951502dcb62020866e0da866a0e9888e02d812f00880c22f78ce641b90823fb903284d941a538876e1d08c6221280d327f907102dcb62020866a19b83a622380b60f3838e008836a0308bde1db826a84d902e41e8cda31287f202ec6a620540b70998045020c0d2020812e02e828e153814e02d8185053c12e020854e03482a602e828e0808cba6f8a54e08b803a0f68876450882270a98e205e83d62d2879e03f82c624782ba26e40d3020812e02e828e20b814e30180d2153815232e8cb212f818e1a580fe040833d054c12e020854e034828e05d869668740d3054882e0538c2a2ca808204b80ba0a3854e05e841203f80d2061c19641f9e361d7a101034c28632e870e70a98e203482c60f5417b04b80820a3817632e870e06384bd05dc12e020854e0a3907e06395f5054c14e04b808202e854e08583ce012414f20b808204b80ba077854e1d9412f02e81be02f812e04183c605d412f06f80be20b828e7e6812e1d983ce08a40830a9808217f81be02f882e3038bf605e825e33b8a3d020c1520a9814e07e804a05c8082124414f48982a620b814e12b8bae02e81de30a89e605e820e3b5417b1aa8151053c36a20b815202e828e10e81fa063814e1728185053c17a014814d077cbae10e8572077817508ac47a06841bf307822d054c29e03f414f08b8c2a30182a602e828e12b803a4898b9e0858b3e05483ce0dd91421f381be0538719085c03a085420f05e8051061c31a23388a6538414f135814d05ec022133822d02ec186386818602e822e05e8c1e30a8c0613382a60148b9d061c17a1b880ba08b8c1e0a3820d05ec0ba08b8c1e30a82a60a3822a1a787ce0bc8186063817a03f86b214282b604e803a12b83ae2088b3e7e298e26ad867508ac0ba0a3815204284b600ea1aa12b41672cfa201054c16695f8b3e054a20208a882d0b3c18e0a0c59a14940bb0a080be20b828e02e87667e6810a1c440bb11e80b90a0c022030828e0da82820b382fe10286e218380b25ff9a52106844a10e99a90bfc28e0a082ce140a2021728ba21a784ae05e84050b3c41e1cd91ea02e42830da80220308bde0b3882e10785060d082fe06991ea18382810b3c36a00880c22c184ea0b386e212b83ce0e3826a02c84225ff431b00880c215e9a4218380b10bbc16210e80710a3c28e07e86260bb822e30783ea01484ae065803a440849a48985a50bbc2be032862603082ee0bec1020b042ef09a82050b5c10203f42bf0629de90adc6b214284310a7c102012428f0f480490a0c6be23386e21d442672c1812e0b384ad08cc3ca011422f072882d08ac03a16d42171989a59080c856172849d05dc16205d877a19e41bf1d8818621f41976a98d1e0da40bb04281a102dcb162c3873502cca8e3188945005c016072401f500939e1929395005c01e04c80b210085c604c82ee)) (q (ReplayFast.packedGroup 6 0x3c78f9a18685ed035c0ae01b95164358fe689a8899034c0b602b941902dc03e00d407300d802265080c101bc06e01c804902bc33a00d40871ca803501cc03647c808607c86aa386831602b406f00d87ba00d82de06e86ba0c1404b1ee803701282d600d404b00d806e93191f202d83e100dc0361c2804900dc07200d808203580de03485f204a8049037c0d62d8807200d808203480361b1806e6819a363b18101035c07201b803603586c604b89220379a3504bc03602080d1035c03602080d6256851a14581321e19a49035c036020822a03482160d140d304c804901cc036020806e1bc8072035812e034821616e83422e5823e18d878215d412f03586f201c806e00d892205380df04b8ec6030860a1c591f21a640d701b8b6203597821df9a4a037810304080c9035c06e03580ca2d8810300a8a7e6dd91f24e793aa4ed8dba2979dc901cc0361b182262ab812a15f406f01b80721e540ef03b80fd01cc02a01b94ce54580720568036063818a538941a1f2865a31a871e4368ff2214954a223810a012407301b951601b810277a941a00a803653380ca36c8162374807253841631c281f9040c06e1e54093747871d01bc02a01b884200a806e1d19eb600a806e02494c6536915e00d815a0588172062817e503865a31a871e43690de3fc90321d1827e04082461b388a278c410300aa2ee84f8101058c02a01b85b1024c02a01b8072063884101cc74e07e406f01b80721d380920b581a1024c06e00d924600d806e01c8192075874e03f893a03b8b2e4089c761c78c4a40a8fe603280362758db236480c2061a2ce1cd407301b807200d832a4eb406f0af9c5a00a8072024818e53c8036504865a05c81ce51981621c2804a142806d058cdbe459916e2a68a5e22d89d22cba0128079cc6409902a2848dee37e82de0308f9e3f9a3e600894de03286f67668bea1fd409300a807207e874e1c294f275994667908dbe09f829101cc03601c833603f838a01f407301c815a02481031c280ef1428049039ca9e031c9d6032407304081ed00dc0361c58162031804a07e80e203086be1a480ca36e82068a9818e01c40e30f18199031c02a1af80361c581621a484761c28b2e40a8fe603280e295e403700a847603186be06780361d3870a03b80e62518092011815a07b83ba07482fa2a3403700a86be11d804a07e803601c88b606381b5031c37213781b207e82ce03141b714280fd031c4de03181b212b802a25181fa056804a11d86be024850a03c80fe09d8399024c09255241b300a847606680c229b80462f2888e1d3870a03b89461af87ca274959240890263fb8f9e552880219386fa8719911031c02a11d819a0308046058869208881b6223874e1c280ee25186be06c89d25649d3a408824a3fb8926552826e05681ee03182b106dc19a0118bca12b804a07e807a0e6823a084824224981b6063824e1af41b70fa812686086321c186460d9419f00a86561d941637168281038cd4a3578d6a0309d3a29d81d901cc02a01c4083008826a030407f4c489724d0407311d8896251403700a802201c8162187850500ac07e00d802a06f403700d825200a9a4a60181e202040bf3b1828901fc07e00a81b602f81e612d80ea0a6407f06d80be079802a01f841614b407f07181b602f81e600a8082038810614b876e18388d2562868e1ee807e1ca902209f8ebe71d819e2a384c21a49386164846e1aa9035038c1b600a80be02081e604180e21ca407f01f8161071c03603041b7079803600a808203081b60718736141841e18388d647a869e08341b700d80c200a80820a388d60ae81b612b91ea1a782b61f742bb02088d600d80c2079802a10286e20adc60e08342a769c822638b9a65079c0821ca83d200d80c22d8802a02085a216587160328d5e37790a640c82a61d6958a1af860a07942a703280360308b6207f860a1a486be442808223686bd0a7c32e4cc403700880350a6c72a02041bf06f8369082ccc6082428f33182ed0a1ccc61a242673318541097ccc62804233331843508bccc60d6422b11a8369085c52a0da40bf02f8369083ccc61f04203331842d07fccc62a241f733182e9077ccc60e741db17e836906dccc617241b30a68369066c5c20da4197331851d061c3520da416f331816d05eccc63d341773319f2505accc69574167331a2a1057ccc68c74157331a11d054ccc612041373318cb904bcee60da412b343836903bcd0a0da40e733f8369037ccfa0da40d733d836902dccee0da40873228369014ccc6153402b00a805230a8129014c0b60148a8a01480d6020872a1ee808600a801630795a210784ca5638136158405303580821ca87ba02d80c2021802a00580521888c1e56880461079e0a563837204986461c580ae18280ca7098591014c0c2223836a16887160328052182a4c635780e5035c0821ca87ba03580b6030888e23880de45385a22a2871603280521828d5e11982d9037c08602d80821ee872a) (ReplayFast.packedGroup 6 0x5cf810a002c0860324003065800601197f200597ee053878201683863d7a0663cb809a02580025f297ae0a8847e07da16a5ff91f271680f60794007065814e2eb80462d88066004800615e81065db80aa2c5805a00280e23d68f5e3898f963cb80ce00a861a02280b9001c19602a8b62065814e2bc8012005805e0198bca011800a0478116850808e3d68f5e5ba96e25da90863ce8f2e01580ce00189e20aa80861dd82ae797958201380d268c8d7a35c8e2a38c8d2a286408f044800a2d881960538af20048016017a1423d68f5e3e590863ce8006023878202186f6560804e5df84fe35c861634b86c65d785d25d9408f065814e0e1a0665d283d6266812e85a977a018d1f2092405f158857e17b8c860284013053801201382260538196004823a389804e2eb806201180be044808e05e814e13e84e201780c6610988a01e8399031c1ea614405f01781ea60c821260a405f017821262240bf06580ab2bc80a1004caf2065801204480a1004c046004853e07a8579004c0460658bae018808e0198af2004984e13f86c28708f523d6800e3e08f9618586c660e85d287b9831004c066065835607a812669184fe1b0a1c23d4800a0038f82004404f3988239004c0aa004988a01e804e084a1ee673408f68881ea60f4047031813201181962eb814e023806217b9a3668b97ee63e8af201980d20db8f5a3e5861a1858e261b180be68140d317b84fe1389a320bd99c9023c88e1d54047011813203481ca68a404704c80d222381da68a91ea01197fa2c9808e06981e200a810904cc0d2223813204d81da47a984a05297f904dcaee1de815604c80d25fe4133065814e2bb877a05597be159813604c8e26398980213f817b01d8f5a3e58619055c1e21fa806a4b84137601991201981e27de4133065814e1de807260199121faa0e5018c0622c580e102ec0ba13e84fe6268e6262540bb6448e6219c403f0ce803602b80ca02e951600e8db21ee872a09f803e506817a07081b219690da1ac813683f907a2d894e2055809203a82f20308bca0b2839204c85cd082c4b24fb871500bc20a00b40b302c802d00ac02a1cc424f00a828600b424b099802d090c02a1cb403300a8031018c02a018423f00a946108ec02e00a825d03dc02a03d423300b802a08c422f00a822e00b422b00a8841085c02e00a8739080c20200b41ff07f802d07dc1f600b420f00b802a21c4207927802d077c02e00a81dd07cc77200b41e7316802d065c02a065802d076c68600b416f05b802d05ec17a00b41d7589802d074e33a00b41cf00a915d05dc17600b41c72ce802d070e43200b41bf92d802d06ed06a00b416b05a802d06dcf1200b41b3920802d06ad8aa00b41a3413802d067c02a1b6419b713802d064cbd600b416700b802a059415f00b802a05741877f0802d05cdd8e00b416388d802d055de3e00b41537fd802d053c02e00a8155050dcee00b413775f802d04cc02a6db412f054802d04ac13600b4123315802d040cc5200b40fb2f6802d038c02a6fd802d037c02a4c940d722e802d034ccd600b40c7334802d02dc8c200b40af232802d024ccde00b40872da802d020c8ce00b4073094802d01bcc6200b405300a8475012cce200b403b014802d00dc02a533402f00a806e00e859211d803600b894601c869206a8a8e166838a149404337c879900bc0361ca802a020804209e803a11d86be2cb902a3f990266d7902271d89d201b85920128a8e03280721a493860308022005808600b8899021c9ee574a1c9012db2a012408300a803a03e8035010c02a01b803a164847600d80b62a38042251842a31aa0e240886be031a301010c02a00e86be01089d211d8a5e02d8a8e021806e16480ca36c808203081861658692199a01e312a2b2048408300a85921af84762cb902271d8a8e4e185961a4404300a803a11d86be02d8a8e01b85920bc8082564902271d804201c80c24e18691020c03a03186bd01cc7a200d404300a80861ac803a11d86be297806e164872e0328b628e3403b00d872a00a803601c8142010806e00e9a4a0a283ca066403b00a803601c8142010857a168871600e860a03880c100ec02a00d80720508042020857a041860a00e819a030407300a804202b94ce00d807222794e20bc8092021875a03a8139024c0ae00d86b20a7407300a80ae01c94e20bc804200d806e692828a1ca86b21d6872d01cc02a03480ae01b951619694ce01c8035010c02a03480ae01b951619694ce00d888e010827a538807331aa0fe25d8091010c0ca00a803607080d202b806e545865a277804253d891e01c9e4a30e80c237b8a760c893b61ca827e73e9c36790407300a888e03480ae01b951619694ce43490d63e79c5e3f98072005808627b9f92352a1ca91f80c27158715010c03601080d61ca404300a80ae01b951653380d2196804203080221bd8a66223918645f8c3a1c78a1237f8dfa31980de2719a7e4008bea3fa40df00880163588d6a))) (q (q (ReplayFast.packedGroup 6 0x8e0200786460048eda05ba5de21a8009007c02268786aa03f401b00880fd001c022006802601f802a4cc932a00193120118066166930a032a5a28d7801e408402b000802216685524c2402703280224cc807240b907a40a8fe6274859a4c28086766931a009934290d8c4a01a40270008022019859a4c280621549311008c59a02693b60088072274902a3f980ca0218025008c09a4ed820e00686b21428202006807e4eb8046032a5a2408902e3fb907a00893c600c939601b804a0178b621cf802900cc0020808e0e0fa80361a985ea111821a00c81820dd86ed00cc00200c805a31283ca1e3805d008c202011a5a24089c7602081d2024939605680224e7409b006827e790a25e710818e00ec24a04a803a69b407f0e18009016c2020fa84a9007cfee0568059004c01e0044007004807e00140970e58005003c00e1b7409307c8011023d37a0044083004897200140732cb800501ac1be001406705a8005018c1aa004405f7bd8005016c186001405342b8005013c6f600140472978005010c32e004403f0cd801100bc64a004400b004803e07e859a06380ee00280062d880ca27780fe4ed8b2e40a8fe6009dd9a165939d002c006035800a68e40230fa8331006c03e004c28200186be006801216486b690d82960c3804e312815a82c894621d8051006c00200180421af80b6297869200880ca2758dba968902a3f980260068d4a376819a2d8802d006c00600986921af801a03280b6297a5a240a8fe6004859238085d629d804674e402700186921af828203280b629781ae968401b03280062f2801a1af80b629782820048592968902e41e80261ae80b2024402700186be02d8a5e968801a25190223fb868e004859213484c62798e020a08ee23b58c4a39ba0ae05699de067401b00186be02d8a5e0168c4a032a5a240b907a0068bca024401b001869203286be275800e03080b6297a5a240a8fe6574802600682821ea8309015db9226d8dc20c4855e1bf402700186be02d8a5e032a5a240a8fe64088f8a004859200380c2380869236e805a3278c96006868e1918ece3b1802674e95d61c58d8a1f985ce01585467448925009c4ba009405b0018042006888a0a08a4a1af80b62978692032800e96880c206b80575638281006c0421af828200680530638c4a21a872a01486b200180b629780ca003a5a2030902e090907a2d88049014c006297814240b907a07180c9006c28206380421af8692006824e21e800629780ca0038dba06480c20668bca35286d5006c282010818e1af869200080221ca801a00b40430a0869201082f200186be297814240a8fe608180c9010c006013873e1af80b625180421f29011013c0061af80b62978fee40880e5010c006251873e26c86be02d8012164868e0c383021ae8a2a02c90ae0368fee0b89022211a15a0689d3a276a252249403738683ea1a985a500bc6b203a8029006c00602d8a5e0328b622fc4013004801a91d8281006c01a24940130a080061af80b62978a8e00490de40c80e500ac13a0058391006c01a0a880fd006c0061af80b627695924089c760048a8e010a4720758945004c1ba7168691001c052001822a073801a037827e004802e05f802a27b82461b2402b08a802e063821600680de00a823e00d885a856902a3f980ca011d5d6226402f08a801a7ad80dd00adc5a08a401b0cd8035004c01a09f821d003ce26000c00200480c201c82a5000c002065802a03080ca35783721c540030038002011802d003c056065802a011804e01680c200480ca3578d5a1c5805e0d88f5a3d08062144807206598ce04f8236003a1c2608406301180c200a804e0328d5e004819601783623d48f82353805601680726a29822028800e0f9405f013804601c9955016cafe2be9945015c0c20018a6e00f804e2f286be058804e011802a03080ca01c8d5a1469ae23f19955013c002011802a03080ca356808600b80c201c81fe6448fc668d402f3128196005802d000c04600a80c200484ae08c8b160278716016804e0009a3a01880560174063035805f04284b5013c03e013405b030816600a804612b82322b8809e1c58262027819600097f6694990205da1c661140570208035013c7ee91f872900ac02a011cb060f2823100ac046001803e00a80c21e880ca1c5800602b803e1a48dba8a986bd00ac58600a80c9011c16606580c200481de011804e000822e12b8aaa2e883b60dd811a2a384a6128818206285261a086a6043869209c8591013c01201c9b01011c0126958196030800212b83721c5860a162402b1a48dba05486bd004c01214d8239004c0c21c5801218281fd004c15e030805203e8072699400700f8051000c19605380462d8800263f801663e80065d387820e181ee0f580a607da16a0189909001c196000814e01198fe00598fa2bb800a06597be00598fa01a81ea60b81120518f363ef80f2142870203f892e6449c6a095804e615893264340030018002) (ReplayFast.packedGroup 4 0x18022000800a007803e03f80ca0238552506806201f8039002c006010800600f800600a80ca51b826e36e801a00b800a6c790923e2855612c8705002c20200a946e004801a00b9182007800e0098016022800a682a5ae5388ec6506806e69040270008006003802a51b80ca4aa801a00b8d4a36e801e380803253d80261aa9a0500cc00229d9c9217582e62f2808605c402700180224aa802a51b80ca0069182007891a24b804e096a07a01f94e2009941a062a5ae01e81ed009c0060808dba09b845e01b8096009874a2d8837204283d6786977a8199909003c022000820200a946e0328012006802e0038d4a461917e007988a620801610f85aa3b186ba966988661584de624941a53d8afa01d812204082d1003c0060808d4a51b801e03282220ab80323e2909206d810a003976e24c80165da403300182020888d4a0328dba09b8556921820900bc00200b8552506402b00880fe001803e00a83a2002402b00180023809eca312801e4aa80ca5388026021800200182021ad80ca4aa801e3809eca31294e20098b620429d661c1831605f8eb5009c04a41b90763fb8fe642f8051007c88e0028215004c00270e8012006a25a06286ba372a3fa0154013)) (ReplayFast.packedGroup 0 0x18042))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28429 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u93 Z1083 93),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1967,Z1967⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R u84 Z184 84),(R (R (zp true [11,13] [16] 0 0 (by decide)) u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1326,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1326,Z1326⟩,⟨Z2094,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [35,62] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1519,(zp true [31,35,55] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.1.1.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R Z772 u80 80),(zp true [7,38,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1139,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1139,Z1139⟩,⟨Z2003,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2003,Z2003⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨Z263,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z263,Z263⟩,⟨Z1351,(zp true [14,25,37] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨Z2195,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z2195,Z2195⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z495,(zp true [7,11,14] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R Z1571 u78 78),(zp true [37,38,55] [] 0 0 (by decide)),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.2.2.1,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 55 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1187,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z2046,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2046,Z2046⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z332,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),Z332,Z332⟩,⟨(R u92 Z1440 92),(zp true [14,41,61] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1604,(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z926,(zp true [11,37,55] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1853,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1853,Z1853⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84),(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 61 2 (by decide)),Z139,Z139⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2063,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),Z2063,Z2063⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z353,(zp true [14,61] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R u93 Z1498 93),(zp true [25,37,38] [] 0 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u92 Z607 92),(zp true [7,31,35] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1625,(zp false [17,53] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1889,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,bk113.2.1.2.2.2.1,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 42 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1101,Z1101⟩,⟨Z1975,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,61] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u92 Z1336 92),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u112 112),(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [37,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1537,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1537,Z1537⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z776,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z776,Z776⟩,⟨Z1770,(zp false [29,33] [46] 0 1 (by decide)),Z1770,Z1770⟩,bk113.1.2.2.2.2.1,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 51 1 (by decide)),Z35,Z35⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2020,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2020,Z2020⟩,(zu 54 0 [55,52,22] (by decide))⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,(zp true [14,31,38] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2200,(zp false [17,51,53] [] 0 0 (by decide)),Z2200,Z2200⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1579,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2328 109),(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.1.2.2,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 59 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1192,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1192,Z1192⟩,⟨Z2050,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z336,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨(R u92 Z1445 92),(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,14,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1608,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z954,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),Z954,Z954⟩,⟨Z1869,(zp false [3,29,39] [] 0 0 (by decide)),Z1869,Z1869⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 26 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 62 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1293 93),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(zp false [9,53,57] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z358 16),(zp true [25,26] [32] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1503 93),(zp true [26,31,35] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [7,31,55] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u92 Z1658 92),(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 0 [52,61,37] (by decide)),(zb 34 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1105,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1105,Z1105⟩,⟨Z1986,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z1986,Z1986⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1343,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z459,(zp true [41,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u93 Z1547 93),(zp true [31,55,62] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1775,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1775,Z1775⟩,bk113.1.2.2.2.2.2,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 53 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1159,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z2026,(zp false [9,17,39] [] 0 0 (by decide)),Z2026,Z2026⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z309,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z309,Z309⟩,⟨(R u92 Z1387 92),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1589,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1589,Z1589⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R Z905 u20 20),(zp true [11,26,37] [] 0 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(m.sepC 51 (by decide)),(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 59 3 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2054,(zp false [9,24,39] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z344,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z344,Z344⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z565,(zp true [7,14,55] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u93 Z1612 93),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2505 49),(zp false [29,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u84 Z968 84),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1879,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1879,Z1879⟩,bk113.2.2.1.2.1,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1312,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2078,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2078,Z2078⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z368 16),(zp true [26,61] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1509 93),(zp true [26,35,37] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk43.2.1.1.2.2.1,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [7,35,55] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp false [23,33] [40] 0 0 (by decide)) u24 24) u88 88),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2522,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z1063 u29 29),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1943,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1943,Z1943⟩,(zu 53 0 [55,37,21] (by decide)),(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1115,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1115,Z1115⟩,⟨(R Z1993 u70 70),(R (R (zp false [6,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1347 92),(zp true [14,22,26] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2175,(zp false [17,29,53] [] 0 0 (by decide)),Z2175,Z2175⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z483,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z483,Z483⟩,⟨(R u93 Z1554 93),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [23,33,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 0 [57,45,29] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1780,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1780,Z1780⟩,bk49.2.1.1.2.2.2,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 55 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1167,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z2038,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2038,Z2038⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z328,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨(R u92 Z1391 92),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1599 93),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk109.2.1.2.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u84 Z920 84),(zp true [11,31,38] [] 0 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1838,Z1838⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20),(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1254,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2059,(zp false [9,29,57] [] 0 0 (by decide)),Z2059,Z2059⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z349,(zp true [14,37] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R u93 Z1494 93),(zp true [25,26,55] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z589 u28 28),(zp true [7,22,62] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1616,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1616,Z1616⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z988,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨Z1885,(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1885,Z1885⟩,bk113.2.2.2.1.1,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [7,37] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1316,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1316,Z1316⟩,⟨Z2085,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u93 Z1515 93),(zp true [31,35,37] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z750,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z750,Z750⟩,⟨Z1731,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z1072,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1072,Z1072⟩,⟨Z1962,(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1962,Z1962⟩,(zu 53 1 [52,55,61] (by decide)),(zb 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1091,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1091,Z1091⟩,⟨Z1969,(R (R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u70 70) u88 88),Z1969,Z1969⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z185,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z185,Z185⟩,⟨Z1327,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2096 u112 112),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [37,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1530,(zp true [31,37,38] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 48 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2015,(R (R (zp false [6,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2015,Z2015⟩,(zl 53 1 [55,49,61,37,21] (by decide))⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1353,(zp true [14,26,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2196,(zp false [17,33,51] [] 0 0 (by decide)),Z2196,Z2196⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z500,(zp true [7,11,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1572,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,bk113.2.1.2.1.2.1,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 57 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1188,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2047,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2047,Z2047⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z333,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),Z333,Z333⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1605,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨Z934,(zp true [11,37,61] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1856,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),Z1856,Z1856⟩,(R u84 (zu 51 1 [49,55,19] (by decide)) 84),(zb 24 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 61 4 (by decide)),Z141,Z141⟩,⟨(R u93 Z1286 93),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2064,(zp false [9,39,57] [] 0 0 (by decide)),Z2064,Z2064⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z354,(zp true [14,61] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u93 Z1499 93),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u92 Z611 92),(zp true [7,31,37] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u16 Z1628 16),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1890,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1102,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1102,Z1102⟩,⟨Z1980,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.1,(R (R (zp true [13,14] [16] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R u92 Z1337 92),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u112 112),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1540 u14 14) u29 29),(zp true [31,38,55] [] 0 0 (by decide)),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1771,(zp false [29,51] [40] 1 0 (by decide)),Z1771,Z1771⟩,bk113.1.2.2.2.1,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 51 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1146 u70 70),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2021,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2021,Z2021⟩,(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1383 u28 28),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2201,Z2201⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1580,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨Z2329,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),Z2329,Z2329⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.2.2.2,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1193,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z2051,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2051,Z2051⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z340,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),Z340,Z340⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1609 93),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z959 u20 20),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1874,(zp false [3,29,51] [] 0 0 (by decide)),Z1874,Z1874⟩,bk49.2.2.1.1.2.2,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 62 2 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1299 93),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2068,Z2068⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z360,(zp true [26,35] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R u93 Z1504 93),(zp true [26,31,41] [] 0 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,31,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1664 92),(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 0 [55,49,37] (by decide)),(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1112,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1112,Z1112⟩,⟨Z1990,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z1990,Z1990⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1344 92),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z474,(zp true [41,62] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u93 Z1549 93),(zp true [35,37,38] [] 0 0 (by decide)),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1776,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z1776,Z1776⟩,bk113.1.2.1.2.1,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 54 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1160,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z2028,(zp false [9,17,53] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z310,(R (R (zp true [13,38] [16] 0 0 (by decide)) u14 14) u78 78),Z310,Z310⟩,⟨(R u92 Z1388 92),(zp true [14,35,55] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨Z512,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z512,Z512⟩,⟨Z1590,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1590,Z1590⟩,⟨bk45.2.1.2.2.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R Z906 u20 20),(zp true [11,26,62] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(zu 51 0 [50,55,59] (by decide)),(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 59 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2055,(zp false [9,24,53] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z346,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u16 Z566 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1613 93),(zp false [6,30] [46] 0 1 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1880,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1880,Z1880⟩,bk113.2.2.1.1.2.2,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z176,Z176⟩,⟨Z1313,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨Z2079,(zp false [17,20,29] [] 0 0 (by decide)),Z2079,Z2079⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z371 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1510 93),(zp true [26,37,38] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [7,37,38] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.2,(zp false [33,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z1065,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),Z1065,Z1065⟩,⟨Z1955,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1955,Z1955⟩,(zu 53 0 [61,37,21] (by decide)),(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 10 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1126,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z1994 u70 70),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(zl 53 1 [52,55,49,61,21] (by decide))⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u92 Z1348 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2176,(zp false [17,29,54] [] 0 0 (by decide)),Z2176,Z2176⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z484 u14 14),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1558,(zp true [35,38,55] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk109.2.1.1.1.2,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1781,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1781,Z1781⟩,bk49.2.1.1.1.2.1,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1172 u24 24),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,(zp false [9,20,53] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z329,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨(R u92 Z1393 92),(zp true [14,38,55] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.1.2.2.2,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u93 Z1600 93),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk109.2.1.2.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R u84 Z921 84),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1847,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1847,Z1847⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20),(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 61 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1257,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),Z1257,Z1257⟩,⟨Z2060,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z350,(zp true [14,41] [32] 0 1 (by decide)),Z350,Z350⟩,⟨(R u93 Z1495 93),(zp true [25,26,62] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R u92 Z594 92),(zp true [7,25,26] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1617,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1886,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z1886,Z1886⟩,bk113.2.2.1.2.2.2,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zp true [7,55] [32] 0 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1317,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2087,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2087,Z2087⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1516 93),(zp true [31,35,38] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,bk45.2.2.2.1.2.1⟩,⟨⟨Z761,(zp true [7,38,55] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1742,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1964,(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1964,Z1964⟩,(zu 53 1 [52,55,37] (by decide)),(zb 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1095,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1095,Z1095⟩,⟨Z1970,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z1970,Z1970⟩,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨(R u84 Z186 84),(R (R (zp true [11,13] [32] 0 0 (by decide)) u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 Z1334 92),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2097 u112 112),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [37,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1532,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1768,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 48 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2017,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2017,Z2017⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1358,(zp true [14,26,62] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨Z2197,(zp false [17,39,57] [] 0 0 (by decide)),Z2197,Z2197⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z501,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z501,Z501⟩,⟨Z1577,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨bk109.1.2.1.1.2,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,bk113.2.1.1.2.2.1,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1190,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2048,(R (R (zp false [9,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2048,Z2048⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z334,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z334,Z334⟩,⟨(R u92 Z1442 92),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,22] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1606,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z936,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1858,(zp false [3,29,30] [] 0 0 (by decide)),Z1858,Z1858⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84),(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 62 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2065,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2065,Z2065⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z355 16),(zp true [21,25] [16] 1 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1500 93),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z613 u80 80),(zp true [7,31,38] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨bk113.1.1.2.2.2.2,(zp false [29,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(m.sepC 53 (by decide)),(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 44 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1103,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1103,Z1103⟩,⟨Z1981,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z1981,Z1981⟩,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1341,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1341,Z1341⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,24,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1544 u14 14) u29 29),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1772,(zp false [29,51] [46] 0 1 (by decide)),Z1772,Z1772⟩,bk113.1.2.2.1.2.2,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 51 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2022,(zp false [9,17,24] [] 0 0 (by decide)),Z2022,Z2022⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z300,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨(R Z1384 u28 28),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2202,(zp false [17,53,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1581,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨bk45.2.2.1.1.2.1,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,61] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.1.1.1.2.1,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1194,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1194,Z1194⟩,⟨Z2052,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2052,Z2052⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z341,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),Z341,Z341⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1610 93),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,(zp false [3,29,53] [] 0 0 (by decide)),Z1875,Z1875⟩,bk49.2.1.2.2.2.2,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 62 3 (by decide)),Z172,Z172⟩,⟨Z1304,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1304,Z1304⟩,⟨Z2069,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2069,Z2069⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨(R u16 Z364 16),(zp true [26,41] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1506 93),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.1.1.1,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z1042,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),Z1042,Z1042⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 53 0 [55,61,37] (by decide)),(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1113,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1991 u70 70),(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1345 92),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk49.2.2.2.1.2.1⟩,⟨⟨Z475,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z475,Z475⟩,⟨(R u93 Z1550 93),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 0 [60,57,29] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1777,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1777,Z1777⟩,bk49.2.1.2.1.2.1,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1161,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z2032,(zp false [9,17,57] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z320,(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1389 92),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1591,(zp false [3,29] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R Z907 u20 20),(zp true [11,31,35] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1833,Z1833⟩,(zu 51 0 [55,59,35] (by decide)),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 59 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2057,(zp false [9,24,57] [] 0 0 (by decide)),Z2057,Z2057⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z347,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z347,Z347⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [25,26,31] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u16 Z570 16),(zp true [7,22,26] [] 0 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1614 93),(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1881,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z1881,Z1881⟩,bk113.2.2.1.1.2.1,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [7,14] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1314,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1314,Z1314⟩,⟨Z2081,(zp false [17,20,53] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z386,(zp true [31,55] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R u93 Z1513 93),(zp true [26,41,62] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z724,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [23,33] [46] 0 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R u93 Z1070 93),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1956,Z1956⟩,(zl 53 0 [52,55,49,61,21] (by decide)),(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1128,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z251,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z251,Z251⟩,⟨(R u92 Z1349 92),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2177,(zp false [17,29,57] [] 0 0 (by decide)),Z2177,Z2177⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z488,(zp true [61,62] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1560,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1560,Z1560⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1782,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1782,Z1782⟩,bk49.2.1.1.1.1,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 55 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2043,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z330,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨(R u92 Z1395 92),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1601 93),(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u84 Z922 84),(zp true [11,31,55] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1849,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1849,Z1849⟩,(zu 51 1 [50,55,35] (by decide)),(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 61 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1258,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1258,Z1258⟩,⟨Z2061,(zp false [9,30,54] [] 0 0 (by decide)),Z2061,Z2061⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z351,(zp true [14,55] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R u93 Z1496 93),(zp true [25,31,35] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2241 107),(zp false [20,29,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u92 Z599 92),(zp true [7,25,37] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1618,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1618,Z1618⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u84 Z1018 84),(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1887,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,bk113.2.2.1.2.2.1,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z182,Z182⟩,⟨Z1324,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨Z2088,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1517 93),(zp true [31,35,41] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z762,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z762,Z762⟩,⟨Z1743,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z1743,Z1743⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨(R u93 Z1077 93),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1965,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1965,Z1965⟩,(zu 53 1 [52,55,21] (by decide)),(zb 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 42 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1100,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1100,Z1100⟩,⟨Z1972,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨(R u84 Z187 84),(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 Z1335 92),(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2099 u112 112),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1534,(zp true [31,37,55] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1769,(zp false [29,33] [40] 1 0 (by decide)),Z1769,Z1769⟩,bk113.1.2.1.2.2.2,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2018,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2018,Z2018⟩,(zu 54 0 [55,52,62] (by decide))⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1360,(zp true [14,31,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2199,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2199,Z2199⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z505,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨Z1578,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1807,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1807,Z1807⟩,bk113.2.1.1.2.1,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1191,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2049,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2049,Z2049⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z335,(R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,14,26] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1607,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [24,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z953,(zp true [11,55,61] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1864,(zp false [3,29,33] [] 0 0 (by decide)),Z1864,Z1864⟩,(R u84 (zu 51 1 [55,35,19] (by decide)) 84),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(m.conC 6 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2066,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2066,Z2066⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z357,(zp true [25,26] [16] 0 0 (by decide)),Z357,Z357⟩,⟨(R u93 Z1501 93),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z618,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z618,Z618⟩,⟨(R u92 Z1652 92),(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 53 0 [52,55,37] (by decide)),(zb 34 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1104,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),Z1104,Z1104⟩,⟨Z1983,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z1983,Z1983⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [13,14] [32] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1342,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,24,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z455,(zp true [41,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u93 Z1546 93),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1774,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1774,Z1774⟩,bk113.2.1.1.1.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1148,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z2025,(zp false [9,17,29] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z308,(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),Z308,Z308⟩,⟨(R Z1385 u28 28),(zp true [14,35,38] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2203,Z2203⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1582,Z1582⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨Z883,(zp true [11,22,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [3,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 8 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2053,(zp false [9,24,29] [] 0 0 (by decide)),Z2053,Z2053⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z343,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z343,Z343⟩,⟨(R u92 Z1451 92),(zp true [22,26,31] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z559,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z559,Z559⟩,⟨(R u93 Z1611 93),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2456 u64 64),(zp false [29,30,51] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u84 Z967 84),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1876,(zp false [3,29,54] [] 0 0 (by decide)),Z1876,Z1876⟩,bk49.2.2.1.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 62 4 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1307,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2076,(zp false [17,18,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z366,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z366,Z366⟩,⟨(R u93 Z1507 93),(zp true [26,31,62] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(zp false [33,51,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z1045,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),Z1045,Z1045⟩,⟨Z1939,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,(zu 53 0 [55,61,21] (by decide)),(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1114,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1992 u70 70),(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1346 92),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2155,(zp false [17,29,39] [] 0 0 (by decide)),Z2155,Z2155⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z480 u14 14),(zp true [55,61] [32] 0 1 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1552 93),(zp true [35,37,55] [] 0 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [23,33,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1778,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),Z1778,Z1778⟩,bk49.2.1.2.1.1,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1164,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1164,Z1164⟩,⟨Z2035,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2035,Z2035⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z321,(R (R (zp true [13,38] [32] 0 0 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1390 92),(zp true [14,37,55] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1592,(zp false [3,29] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.1.2.1,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z908,(zp true [11,31,37] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1837,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1837,Z1837⟩,(zl 51 0 [50,49,55,59,35] (by decide)),(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2058,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2058,Z2058⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z348,(zp true [14,31] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u93 Z1493 93),(zp true [25,26,37] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk43.2.2.2.2.1.1⟩,⟨⟨(R u16 Z576 16),(zp true [7,22,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1615,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1615,Z1615⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u84 Z972 84),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1884,(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1884,Z1884⟩,bk113.2.2.1.1.1,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z179 84),(zp true [7,31] [32] 0 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1315,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1315,Z1315⟩,⟨Z2082,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2082,Z2082⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [31,61] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1514 93),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z729 16),(zp true [7,37,55] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z1071,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u78 78),Z1071,Z1071⟩,⟨Z1959,(R (R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1959,Z1959⟩,(zl 53 0 [52,55,49,37,21] (by decide)),(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1130,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1130,Z1130⟩,⟨Z1996,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1996,Z1996⟩,(zl 53 1 [52,55,61,37,21] (by decide))⟩,⟨⟨Z257,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z257,Z257⟩,⟨Z1350,(zp true [14,22,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨Z2178,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z489,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),Z489,Z489⟩,⟨Z1563,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1784,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1784,Z1784⟩,bk113.2.1.2.1.2.2,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 9 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1186,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z2044,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2044,Z2044⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z331,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),Z331,Z331⟩,⟨Z1412,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(zp false [18,29,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1602 93),(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u84 Z923 84),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1850,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1850,Z1850⟩,(R u84 (zu 51 1 [50,55,19] (by decide)) 84),(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 7 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1279 u29 29),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2062,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2062,Z2062⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z352,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z352,Z352⟩,⟨(R u93 Z1497 93),(zp true [25,35,37] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z2242,Z2242⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u92 Z605 92),(zp true [7,26,62] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1623,(zp false [17,53] [40] 1 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.2.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1888,(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1888,Z1888⟩,bk113.2.1.2.2.2.2,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(zp true [7,61] [32] 0 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1325,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2091,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2091,Z2091⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [35,61] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1518 93),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z764,(zp true [7,38,61] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1754,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u93 Z1082 93),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1966,Z1966⟩,(zu 53 1 [52,61,37] (by decide)),(zb 41 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
