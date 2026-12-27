import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 319523) (lf 1116971880478523408) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1080980466318344238) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487591464) (lf 7674638246268285353998) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 79791760605869319544422404) (lf 878288798419763216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 7822239225953552613400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967755) (lf 9372062982216054931510) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210993) (lf 1071961175657136190) (lf 7584210993) (lf 7584210993))) (node (node (lf 44531361898505) (lf 11274838056) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 136347495383068) (lf 11879653521) (lf 11879653521)) (node (lf 1777875) (lf 950362884595482632) (lf 1777875) (lf 1777875)) (node (lf 136905708437720) (lf 855787290541670460) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671546503) (lf 1080969474624847936) (lf 10671546503) (lf 10671546503)) (node (lf 173727132655644) (lf 1008898681950552104) (lf 173727132655644) (lf 173727132655644)) (node (lf 123709958062288) (lf 8781316786604770230280) (lf 123709958062288) (lf 123709958062288)) (lf 3424537))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 7379562399781945344016) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877828) (lf 12885426234) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 792721505279934484) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793297612932) (lf 107212584632344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684976269) (lf 8265096191712208519192) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434513) (lf 1080987063388209210) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367650955440) (lf 6494019617145101828134) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114908697059465) (lf 109964249595950) (lf 114908697059465) (lf 114908697059465)) (node (lf 100067571941522) (lf 1144027563506122780) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901717) (lf 116009886548010) (lf 8120901717) (lf 8120901717)) (lf 1999036)) (node (node (lf 972865490711134356) (lf 1080987068958376032) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576082975) (lf 9150449844055423057960) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 7010609499510527197192) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 10200776728) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 116561655005256) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639371844329750628) (lf 8781505944386189901844) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559941) (lf 1335324) (lf 15944059559941) (lf 15944059559941)) (node (lf 61027123601455) (lf 92362064068636) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174948553) (lf 8855392024062220468288) (lf 16174948553) (lf 16174948553)) (node (lf 16712114389) (lf 6936768498711723900970) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 100066161770526) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 950367284923760682) (lf 14564270233) (lf 14564270233)) (lf 8523620417)) (node (node (lf 1302559) (lf 9150269686876188377104) (lf 1302559) (lf 1302559)) (node (lf 139650863194270) (lf 15033172014) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852564549) (lf 6936723446222775697420) (lf 7852564549) (lf 7852564549)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 10200924184) (lf 31339370061833) (lf 31339370061833)) (node (lf 114362766885004) (lf 139653010145376) (lf 114362766885004) (lf 114362766885004)) (node (lf 140203907735759) (lf 1071950180540858410) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370723237347941498886) (lf 819744752982736926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189333009) (lf 12214255644) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 8855392031758801862734) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 7231970450385677025328) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558434312338) (lf 900827140072210486) (lf 116558434312338) (lf 116558434312338)) (node (lf 66524279136281) (lf 7600923336363444011038) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056347) (lf 127558314950712) (lf 2056347) (lf 2056347)) (lf 3178761)) (node (node (lf 88521357598865) (lf 8855148803294062952464) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115624304816) (lf 927847081589604398) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040927463) (lf 87970460139534) (lf 16040927463) (lf 16040927463)) (lf 3211583)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1117015860944044078) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 846754799298215950) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 92919001325703) (lf 13087408144) (lf 92919001325703) (lf 92919001325703)) (node (lf 32438747488267) (lf 1143997876692008984) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 1080969471201902650) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 6936741473815424745508) (lf 7584194641) (lf 7584194641))) (node (node (lf 44533509398541) (lf 878307491728326696) (lf 44533509398541) (lf 44533509398541)) (node (lf 16174686353) (lf 954868679756480540) (lf 16174686353) (lf 16174686353)) (node (lf 1777815) (lf 1004417075240370184) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 8781532987974186729532) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 954873085252239432) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356244527) (lf 11274764328) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976446263456) (lf 6936714436824497684488) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 9150449830861283524624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147973) (lf 15033172026) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 936836693356052500) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 900827138058944536) (lf 1006739467) (lf 1006739467)) (node (lf 12684927117) (lf 8855446045267516456984) (lf 12684927117) (lf 12684927117)) (node (lf 62128917192721) (lf 1144050653250650170) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 7674638259462424887334) (lf 1990771) (lf 1990771))) (node (node (lf 97316510998665) (lf 131954482479150) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 1080987063388209180) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1004399484933111844) (lf 6510288921) (lf 6510288921)) (lf 115457101795695841518534718)) (node (node (lf 2080612379) (lf 1117024657037197379) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672815) (lf 8855446054063609479208) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 846751503984590856) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 1080947480969052184) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 139651399532616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 200118633341028) (lf 792723705108496420) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 1155211) (lf 10939219996) (lf 1155211) (lf 1155211)) (node (lf 61026049810471) (lf 1080956277062172700) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 9150593972437638709312) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 7674692304856976687146) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 123155906297886) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 116009886122026) (lf 761883) (lf 761883)) (lf 7584096321)) (node (node (lf 10551960982613777367054) (lf 9663905808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592317) (lf 864791188308672558) (lf 4362592317) (lf 4362592317)) (node (lf 15638241477) (lf 855760899175546892) (lf 15638241477) (lf 15638241477)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 1116976278525034520) (lf 97318121824421) (lf 97318121824421)) (node (lf 13960249484) (lf 864791188308705334) (lf 13960249484) (lf 13960249484)) (node (lf 1144046262788374758) (lf 936845490254381104) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113810124972175) (lf 900827138461597726) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688721) (lf 13825064988) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771141) (lf 9372062995410194464846) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372063017957968363702) (lf 8781496952580097933360) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 9371810767442782191646) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241820701) (lf 122608163848252) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 123705863954577) (lf 7084306408210998558736) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115489988768) (lf 1116998268757737518) (lf 106115489988768) (lf 106115489988768)) (node (lf 16577847527) (lf 1071944681774759950) (lf 16577847527) (lf 16577847527)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 1315106069458231330) (lf 131951059927056) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13490512007) (lf 1144050653250650158) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 7674692289463813898254) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325701) (lf 1080971122617221136) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736874783047434250) (lf 8855301930079440338968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 1117002666804314170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161841) (lf 855774093315080228) (lf 7584161841) (lf 7584161841))) (node (node (lf 10035389090457605750792) (lf 1080956280485314600) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 1144019866924613660) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 950352989393338382) (lf 2023647) (lf 2023647)) (node (lf 2056435) (lf 1044938474891575356) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560988180) (lf 1144024269602144328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 123156577386536) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 7674611221371986198536) (lf 942183) (lf 942183)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 8855364976076177129488) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 6494001592850987663380) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 1116999920173121560) (lf 9597722763) (lf 9597722763)) (node (lf 103365502861452) (lf 86864505847836) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027448465) (lf 8855337980866691924032) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 936839987327336486) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559501) (lf 139651063988270) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638441930791) (lf 1144046255204073500) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 950352991003951142) (lf 15101272277) (lf 15101272277)) (lf 1148555360443547838)) (node (node (lf 10671579275) (lf 1144050655733727352) (lf 10671579275) (lf 10671579275)) (node (lf 96114251527134608588390430) (lf 9372026945722454507560) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 7084261376612771282968) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695947) (lf 136353267253326) (lf 1695947) (lf 1695947)) (node (lf 62129856700463) (lf 792724804620124198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1155205) (lf 123158389325852) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 100059182383132) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 9372062987713613070400) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 8781505956480817807402) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 819741997492781086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007643) (lf 116010288349232) (lf 1007643) (lf 1007643)) (lf 3227907)) (node (node (lf 105014166282391) (lf 927820693310242832) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738222010417) (lf 1144014369366392878) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369543845) (lf 846753703007846412) (lf 15369543845) (lf 15369543845)) (lf 3178809))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556295) (lf 1008906378532044854) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144045712696983758) (lf 103364830920760) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394321764490) (lf 1116979577059827742) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62126769446929) (lf 16643981340) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109332) (lf 9372026969911710318676) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131065) (lf 855787287454646328) (lf 8121131065) (lf 8121131065))) (node (node (lf 3691241495) (lf 123158389325882) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 9371900839435329765406) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 7674476113383164837896) (lf 778271) (lf 778271)) (lf 3375377)) (node (node (lf 123708011454617) (lf 9150341744470226436112) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 1117002666804314158) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 747675607227482126) (lf 15503777959) (lf 15503777959)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 15369314469) (lf 8264961079325340647440) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 8560145012202737745934) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261243017) (lf 89620398440472) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685025451) (lf 8265042148516679974936) (lf 12685025451) (lf 12685025451)) (node (lf 62127843434569) (lf 1117005965339246650) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 7674692301558441803812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015053) (lf 1335342) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289668611578869858322) (lf 1144024264971190300) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002143725928598) (lf 116009215361044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2048244)) (node (node (lf 88520954912905) (lf 1080980471888609364) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 1144006672785031208) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 9150666003643397701648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 131954281152576) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1044916484390191124) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 107212987154460) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060971) (lf 927828389891653660) (lf 61026184060971) (lf 61026184060971)) (node (lf 132506252353743) (lf 8855365002464456196160) (lf 132506252353743) (lf 132506252353743)) (node (lf 1675405039932047444) (lf 8560136018197622521894) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 7674638247921714299016) (lf 1597498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93694038668630720082395158) (lf 86865311285278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (lf 8523817057)) (node (node (lf 10478164980977407000588) (lf 83572547584016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 12885426222) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 9002947931467330224136) (lf 7047258149) (lf 7047258149)) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128485) (lf 9371657641756916432920) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027415749) (lf 136353669906516) (lf 14027415749) (lf 14027415749)) (node (lf 140203907735787) (lf 1044926383753330726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43433863553039) (lf 139648916504604) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 123151745138716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 9371900862525073948744) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 855780690384846896) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235091) (lf 17046683683) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 864777994169171998) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 846773493344731184) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1143993478645252112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 131948912001070) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927751) (lf 738678309348737038) (lf 7449927751) (lf 7449927751)) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 8265042165009354391606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 936852087324147772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124835161333678096) (lf 1116992771199516700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 974919) (lf 9372063005305799114848) (lf 974919) (lf 974919)) (node (lf 136905775554793) (lf 1071960072789655608) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 9372062969021915398174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 6936642379230459625480) (lf 1826975) (lf 1826975)) (lf 3522833)) (node (node (lf 1008911880453079192) (lf 864770297587679248) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940559313576148996) (lf 1080977167783411758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 6936741461720796839950) (lf 62129453998121) (lf 62129453998121)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1143993478645399568) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 1117009263874179118) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205353373736) (lf 8781442890692871716878) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 79791760605869320014209030) (lf 878294295977984016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 8264961083723387158552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967751) (lf 900825483422728250) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 1071984265401319528) (lf 7584194665) (lf 7584194665))) (node (node (lf 44533509398543) (lf 13087604776) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686377) (lf 139646432919580) (lf 16174686377) (lf 16174686377)) (node (lf 1827033) (lf 1004406080123928584) (lf 1827033) (lf 1827033)) (node (lf 1121531563521933528) (lf 8781505966376422457404) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282224791) (lf 1080971125838446656) (lf 12282224791) (lf 12282224791)) (node (lf 1581245) (lf 1080956277062221864) (lf 1581245) (lf 1581245)) (node (lf 1013431976446263456) (lf 846764700003172360) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473689))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135164195684672269221896) (lf 13422362682) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 87970862792724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399558) (lf 10939990040) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12685025445) (lf 8855392002071987912728) (lf 12685025445) (lf 12685025445)) (node (lf 62128917192777) (lf 1144037459110920250) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 6936741474914936373286) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 97317584773263) (lf 123156241842222) (lf 97317584773263) (lf 97317584773263)) (node (lf 133053122240674) (lf 1080980466318344220) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385241) (lf 116010289201200) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 1117015865977405536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 9371810772940340330536) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892547) (lf 7231970428395444469768) (lf 1892547) (lf 1892547)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 864774695634042904) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 123158724870216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639371844329750628) (lf 8560226080294565445652) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206973497100812292) (lf 1597468) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 61026184060943) (lf 11274616860) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399313) (lf 9150539929242110165056) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 846770192461004842) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 14228414548) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841239) (lf 10603675678) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 950373881993625642) (lf 16711884953) (lf 16711884953)) (lf 8121098337)) (node (node (lf 10551960965571011592206) (lf 711647907975233552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139650796011678) (lf 16107044910) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564517) (lf 6936741460621285212172) (lf 7852564517) (lf 7852564517)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 900803493190025240) (lf 57728186064937) (lf 57728186064937)) (node (lf 114362766885004) (lf 136355548954736) (lf 114362766885004) (lf 114362766885004)) (node (lf 140203773485263) (lf 96767761121328) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723245044522893318) (lf 878301993499017246) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 475164) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 9150539936938691559502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 7674692308155511570480) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 954870335600754742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 7822284265248361283614) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126021966727823514) (lf 1044951124644003900) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3293449)) (node (node (lf 106113677910169) (lf 9150296708473952649232) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624304800) (lf 954868679756480558) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 846764700405825550) (lf 16577798375) (lf 16577798375)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 1144037459110920238) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 855761998687174670) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110511187370119) (lf 878301992559493136) (lf 110511187370119) (lf 110511187370119)) (node (lf 58827831894059) (lf 7379562404179991855128) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 1116998268757737530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194609) (lf 6936768495413189017636) (lf 7584194609) (lf 7584194609))) (node (node (lf 44533509398537) (lf 900827139132686376) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751733905) (lf 1008911876090232860) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728711) (lf 1044909887320645640) (lf 1728711) (lf 1728711)) (node (lf 8523833451) (lf 8560226102284798001212) (lf 8523833451) (lf 8523833451))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 105564391079976) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 6936723444023752441864) (lf 843877) (lf 843877)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9371810759746200797200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 16107044922) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 1044923084413141012) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 954870333587488792) (lf 2885787659) (lf 2885787659)) (node (lf 103365905563812) (lf 9371954879332323426328) (lf 103365905563812) (lf 103365905563812)) (node (lf 14027448521) (lf 7600959383852160712768) (lf 14027448521) (lf 14027448521)) (node (lf 7852679219) (lf 8781442903887011250214) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 136350381572142) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930803) (lf 1117015860944044060) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 122606552809508) (lf 8120901705) (lf 8120901705)) (lf 140204578824383)) (node (node (lf 3959660571) (lf 1117024662070427760) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672799) (lf 9150593959243499175976) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 8781496930589865377800) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1116976278524887064) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 116562057658446) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 90170691354660) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 107215269134364) (lf 9731940485) (lf 9731940485)) (node (lf 34637770743823) (lf 1116985074618007580) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353737) (lf 9371954901322555981888) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523817079) (lf 8560136020396645777450) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 131951999451166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 1071972721200316458) (lf 680011) (lf 680011)) (lf 1729448235124916288)) (node (node (lf 86441664369572064459407374) (lf 79168729743376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 954863182198259758) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 7010609501709550452748) (lf 15638241445) (lf 15638241445)) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 1143997876691910680) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 900819985864540214) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 1044931881311469616) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 711647915559436422) (lf 954870333990141982) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 14227767324) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 9150593983432754987092) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 9002857881465015205936) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 1144014371850010678) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242404392) (lf 7822320294045380313118) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 794719) (lf 1044951125986181200) (lf 794719) (lf 794719)) (lf 3293453)) (node (node (lf 123708011454623) (lf 7379454313390888255504) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 1144019866924613678) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1098966279539032078) (lf 16040911047) (lf 16040911047)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 136349106503696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 12214288438) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 8560136005003482988558) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001391241) (lf 1116982327450206224) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 9150449835259330035736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1144024264971190330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7583965233) (lf 936838887815708708) (lf 7583965233) (lf 7583965233))) (node (node (lf 10035389090457605734408) (lf 1080971124227833896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1080969475564830864) (lf 927851479636181020) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1826967) (lf 950356287928270862) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 8781695117560772362300) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988168) (lf 1008919579315667022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956087) (lf 131952670539816) (lf 69823350956087) (lf 69823350956087)) (node (lf 843843) (lf 6936768480020026228744) (lf 843843) (lf 843843)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 9150512881256066826256) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013061) (lf 113262583201856) (lf 119311039013061) (lf 119311039013061)) (node (lf 7181262891) (lf 6936741465019331723284) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 1144003925751349272) (lf 11476770955) (lf 11476770955)) (node (lf 103365905514636) (lf 10603446300) (lf 103365905514636) (lf 103365905514636)) (node (lf 123709085573321) (lf 9150485886046581620800) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 7010609516003201613862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 12215148598) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772698647) (lf 1144050653250650140) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 950356289538883622) (lf 14564368585) (lf 14564368585)) (lf 1148555359906676926)) (node (node (lf 86871821664394) (lf 1144050657881211000) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691372703) (lf 9372062974519473537064) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 139651802185806) (lf 1925323) (lf 1925323)) (node (lf 69826438094895) (lf 91270202982438) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 131952334995484) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 3892690972) (lf 61027123585063) (lf 61027123585063)) (node (lf 8855446076609906933904) (lf 7822347338732888768584) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800631) (lf 8781695107665167712298) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 7084369466302363254814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608356753915930) (lf 122607358115888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 105014166282383) (lf 1008885487810871312) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575929) (lf 105557411708974) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 8781496932788888633356) (lf 1892455) (lf 1892455)) (lf 3211577))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 109961363914776) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 1116992771199549494) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 104464342564920) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764486) (lf 1116982328389730334) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681310224) (lf 17046683676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 729159) (lf 9372062998708729348180) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 936852081955274808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175943) (lf 136350381572154) (lf 3691175943) (lf 3691175943)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843423) (lf 6936615357632695353352) (lf 1843423) (lf 1843423)) (lf 3408145)) (node (node (lf 123708011454609) (lf 9371702673355143708688) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 1144024264971190318) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 6936723447322287325198) (lf 1908841) (lf 1908841)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 864770297587777552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 8781505941087655018510) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6198790635083801870468) (lf 107212584484888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879669901) (lf 9150485864056349065240) (lf 11879669901) (lf 11879669901)) (node (lf 44535523123217) (lf 1080980466318344250) (lf 44535523123217) (lf 44535523123217)) (node (lf 132506789224625) (lf 8560136017098110894116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059469) (lf 1597486) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289920815357227327522) (lf 954876376337989660) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777753) (lf 950352989795991572) (lf 1777753) (lf 1777753)) (lf 16779215036)) (node (node (lf 119307817394325) (lf 1117009268907638868) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576148527) (lf 7600923341861002149928) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 846751500763332616) (lf 1990885) (lf 1990885)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 9372026932528314974224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 136352327729216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 8560136008302017871892) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 92369915805724) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994343) (lf 1080950779503951900) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 9150512907644345892928) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114419) (lf 846767996659007526) (lf 16712114419) (lf 16712114419))) (node (node (lf 7674638256168252850316) (lf 12886237248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 864777994169073694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950553) (lf 116009885696042) (lf 16711950553) (lf 16711950553)) (lf 8523817025)) (node (node (lf 10478164998020038606868) (lf 684626312090026000) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565935550622) (lf 13422362670) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 6936615359831718608908) (lf 7852630117) (lf 7852630117)) (lf 3326251))) (node (node (node (lf 79187223900077411688054791) (lf 3482023) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31338833158153) (lf 756688303369289752) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027415693) (lf 139652204838996) (lf 14027415693) (lf 14027415693)) (node (lf 132507192090831) (lf 1071947981517602854) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43433863667727) (lf 139651063988252) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 131948911902748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990867) (lf 9150666034429723279432) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 936845484885475376) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 17046986878) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023607) (lf 1080950779504181278) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 1004406082808283184) (lf 1728667) (lf 1728667)) (lf 3449251)) (node (node (lf 8191210140627843104910) (lf 86871082516496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421857) (lf 136347495383086) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927719) (lf 747685508603494414) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3211649) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 131951596797976) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 7822347328837284118582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211049) (lf 1044938478381236284) (lf 7584211049) (lf 7584211049))) (node (node (lf 26939175854093) (lf 1144021518340046878) (lf 26939175854093) (lf 26939175854093)) (node (lf 91882494649641645491159056) (lf 105557411708956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 581655) (lf 9372063014101892137072) (lf 581655) (lf 581655)) (node (lf 136905641238745) (lf 104460852903992) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282175639) (lf 927847087293972544) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 11274666024) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 7010429355525432049672) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 1008911880453079184) (lf 900799095143514128) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115941660810297348) (lf 1117005965339246638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 8781415869095107444750) (lf 66527500509225) (lf 66527500509225)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3539273) (lf 155655) (lf 155655)) (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 14295801989) (lf 1144030862041055278) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 6936777490517815869454) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79791760605869320014209028) (lf 107212047761424) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044931881915957384) (lf 954846689523875864) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405666967695) (lf 927847081589604410) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 6936723459416915230756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 900825483422728220) (lf 12953460881) (lf 12953460881)) (node (lf 1777863) (lf 936823494854443016) (lf 1777863) (lf 1777863)) (node (lf 136905708339416) (lf 8560172059089269456956) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6715326495144419672198) (lf 1116999922857476160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1144006672784932904) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 936836692550746120) (lf 123709958062240) (lf 123709958062240)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 8265006115321614434320) (lf 56628540137479) (lf 56628540137479)) (node (lf 99135754527527676485877768) (lf 13825065018) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 846764700808478740) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767399556) (lf 13087473688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879620749) (lf 9150539907251877609496) (lf 11879620749) (lf 11879620749)) (node (lf 53331750363153) (lf 1117024657037197370) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367650955440) (lf 792724797640802342) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114909770817679) (lf 123158389325870) (lf 114909770817679) (lf 114909770817679)) (node (lf 133052920774802) (lf 1117009263874179100) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 104464342736958) (lf 6510288969) (lf 6510288969)) (lf 8523800687)) (node (node (lf 972865490711134344) (lf 1144037463741677664) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705567) (lf 8265042157312772997160) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892515) (lf 7674692286165279014920) (lf 1892515) (lf 1892515)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 900803493189877784) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 131954818023496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 200118633341034) (lf 8781587009179482718228) (lf 200118633341034) (lf 200118633341034))) (node (node (lf 1206980094170578948) (lf 100066497314844) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 34637770743847) (lf 864783491727163420) (lf 34637770743847) (lf 34637770743847)) (node (lf 16175079633) (lf 9371900858127027437632) (lf 16175079633) (lf 16175079633)) (node (lf 16443547861) (lf 855777391849963562) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1004417077522071594) (lf 761939) (lf 761939)) (lf 8121098305)) (node (node (lf 10551960982613777399830) (lf 756683904920027152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 16643981358) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 6936768482219049484300) (lf 6778560549) (lf 6778560549)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 954846689523777560) (lf 57727649128457) (lf 57727649128457)) (node (lf 13960298636) (lf 139654083887216) (lf 13960298636) (lf 13960298636)) (node (lf 140203773452495) (lf 846773497706807344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 864780749256523806) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622097) (lf 12885426204) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762089264516544363790356) (lf 9371900865823608832078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 8560136023695180660784) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558232961156) (lf 1008913531129298998) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023577) (lf 8855301933377975222302) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 1044957721713770556) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 123705863954585) (lf 756683905322778640) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305052832) (lf 1008911876090232878) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257863) (lf 855771899660582926) (lf 15638257863) (lf 15638257863)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1117024657037197358) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803301) (lf 936826793187803150) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110512261111943) (lf 878307490117713936) (lf 110512261111943) (lf 110512261111943)) (node (lf 58827831861259) (lf 7600923333064909127704) (lf 58827831861259) (lf 58827831861259)) (node (lf 8191291231262545068174) (lf 1144019866924613690) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 7674638258362913259556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389073414974177288) (lf 1008898686447255592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132504104607913) (lf 1080969471201902620) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023635) (lf 950352989259120652) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 936852083834486844) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 1080973874818842696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 109962437656616) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 8855337954478412857360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 16643981370) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 87970863218708) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 1008913529116033048) (lf 5033271307) (lf 5033271307)) (node (lf 96768433094796) (lf 9150666008041444212760) (lf 96768433094796) (lf 96768433094796)) (node (lf 15101206735) (lf 7822320312737077985344) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 846767993437749286) (lf 16577896691) (lf 16577896691))) (node (node (lf 97317584773261) (lf 136352529055790) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339772796967) (lf 1144037459110920220) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 950362886474530852) (lf 5973286937) (lf 5973286937)) (lf 140204310388927)) (node (node (lf 3959676955) (lf 1144046257687216240) (lf 3959676955) (lf 3959676955)) (node (lf 69823216607263) (lf 9371954888128416448552) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 7674701293364533772296) (lf 1990851) (lf 1990851)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 1143997876691763224) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 123159127523406) (lf 7181295691) (lf 7181295691)) (node (lf 69826572574799) (lf 846766900637040676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940485) (lf 116559171977244) (lf 9731940485) (lf 9731940485)) (node (lf 61027123585067) (lf 1144006672784883740) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085524113) (lf 9150666030031676768320) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 846770195682263082) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 16107044899) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 136350046027806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679963) (lf 1098994318964588586) (lf 679963) (lf 679963)) (lf 3187075)) (node (node (lf 88521357615247) (lf 864770297587531792) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592313) (lf 1008906378532012078) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 7674692288364302270476) (lf 16443547845) (lf 16443547845)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806795) (lf 927841584031416374) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144046262788374734) (lf 1071953479075741744) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446953) (lf 15033171996) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109380) (lf 9371954912317672259668) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440295481) (lf 8781695110963702595632) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080579607) (lf 1144021519950659638) (lf 2080579607) (lf 2080579607)) (node (lf 94300641436780481776779288) (lf 8855392005370522796062) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 778319) (lf 1071979320820219984) (lf 778319) (lf 778319)) (lf 3162383)) (node (node (lf 106113677861009) (lf 8264898028930557345808) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 954873077803057198) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 6936714440123032567822) (lf 16040911015) (lf 16040911015)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 1315106069256880132) (lf 139647641436176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893165191) (lf 105565330604086) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 846754802519474190) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187435657) (lf 1116999919636250640) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654337392778) (lf 9371810764144247308312) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 954876376337989690) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 7010609514903689986084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1080973869248479260) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 950362884998135822) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 1071960072790048828) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560971784) (lf 1117005968225271886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356146207) (lf 136350717116456) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 819747502366670982) (lf 8855446040869469945872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035269) (lf 116561118134336) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 6936768486617095995412) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 1144021517937393688) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 864777994168942620) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595529) (lf 9371846814931498893376) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007157) (lf 7231970444888118886438) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 13087719478) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424767508519) (lf 92369580261406) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885013) (lf 950362886608748582) (lf 16711885013) (lf 16711885013)) (lf 1148553160883421374)) (node (node (lf 33537050976269) (lf 684626310076760080) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117047) (lf 12214255662) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852597349) (lf 936823496532164616) (lf 7852597349) (lf 7852597349)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 8855148807692109463576) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663115) (lf 123159530176596) (lf 1663115) (lf 1663115)) (node (lf 110621361578709332567834670) (lf 846768000148668454) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 25840603766799) (lf 131954482479132) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 105557411610652) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 8855392028460266979400) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 6936777509209513541680) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 16644333688) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 9150404802561591132190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 846773492539424816) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 105014031999119) (lf 1080943082922541072) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362543153) (lf 116553870164014) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 720657313769357326) (lf 7449944167) (lf 7449944167)) (lf 3227961))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 113259898847256) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 7822284278442500816950) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 127554087092280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394254614662) (lf 1116979577060089886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11216124835161333678120) (lf 864791188308672540) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 729111) (lf 9150666047623862812768) (lf 729111) (lf 729111)) (node (lf 8121032761) (lf 1044938474622779448) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893331) (lf 136352529055802) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 9150666011339979096094) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 7674485120582419595272) (lf 1827023) (lf 1827023)) (lf 3440913)) (node (node (lf 864779649745617040) (lf 9664053264) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 954876376337989678) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 7010510423617259749390) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1116971880478621712) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 136351656640566) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 8781695092272004923406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379382255801213173892) (lf 734173610880778264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684976293) (lf 7822347312344609701912) (lf 12684976293) (lf 12684976293)) (node (lf 62128917192783) (lf 1117009263874179130) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 846766897147379748) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 88520417992841) (lf 107214597963822) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920813158002606098) (lf 1080977167783411740) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 950356288330924052) (lf 6510288981) (lf 6510288981)) (lf 2048188)) (node (node (lf 119307817394313) (lf 1144030866671910996) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 8265006128515753967656) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 936823494652919816) (lf 1876163) (lf 1876163)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9372062961325334003728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 139650862661696) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 846758101054357524) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 107213658325020) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1116979577059786780) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 9371873836529263165504) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662549) (lf 8781496947082539794470) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 1080950779504082974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 950362886877184042) (lf 15101272217) (lf 15101272217)) (lf 8523751521)) (node (node (lf 10478164998020038606860) (lf 7084234350616960499728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139650863194294) (lf 13825065006) (lf 139650863194294) (lf 139650863194294)) (node (lf 7315693637) (lf 846764700271607820) (lf 7315693637) (lf 7315693637)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 92369177608216) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027366541) (lf 131956428636256) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735783) (lf 93469226237994) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81604190059559036492267526) (lf 107212987285534) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 136347495284764) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9372026963314640552008) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 96764271460400) (lf 16712130743) (lf 16712130743))) (node (node (lf 83572884127876) (lf 17047249022) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772715033) (lf 1116979577060016158) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 950373882396278832) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 711647909854298128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691323553) (lf 139646432919598) (lf 106115691323553) (lf 106115691323553)) (node (lf 7986798631) (lf 765699907113009166) (lf 7986798631) (lf 7986798631)) (lf 3195197))) (node (node (node (lf 79790579942186610048679940) (lf 878285499884830736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 136349643374616) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 8265069186607118663734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 103364831313980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898509) (lf 11274616867) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333628944) (lf 113254932627484) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974871) (lf 950352988990685192) (lf 974871) (lf 974871)) (node (lf 1121531563521933528) (lf 7674701321951836094524) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 864783491727212584) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385)) (node (node (lf 1008911880453030032) (lf 1008885487811018768) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11953940565910645915652) (lf 1144027563506122798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 6936768483318561112078) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375433))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 9664151568) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1080987063388209198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 8781451897892126474254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915941000) (lf 1116976278525132824) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405532717199) (lf 954868679756480570) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 7674593222366639472676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174817457) (lf 927847081589604380) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 936823495659749384) (lf 2023641) (lf 2023641)) (node (lf 136905574121688) (lf 882808888305942588) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 100066832859176) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709957996704) (lf 1044923083607834632) (lf 123709957996704) (lf 123709957996704)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8855301925681393827856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485861384) (lf 14227767354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579047833768) (lf 882793497827508244) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 878307490654584856) (lf 1138699) (lf 1138699)) (node (lf 12685025421) (lf 9371900836136794882072) (lf 12685025421) (lf 12685025421)) (node (lf 62127843385361) (lf 1144046255204073530) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506722107568) (lf 6936768496512700645414) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 88520417976457) (lf 131952334995502) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 1144030862041055260) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 950352990869733412) (lf 8120967257) (lf 8120967257)) (lf 8523735103)) (node (node (lf 972865490711117960) (lf 1117024657037197347) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307647519) (lf 8855337967672552390696) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 927825091356753944) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 136352864600136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 200118431989860) (lf 747687708834709540) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9731940491) (lf 107214597963804) (lf 9731940491) (lf 9731940491)) (node (lf 25841409253391) (lf 1008898681950502940) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 8855446067257749012544) (lf 15101206673) (lf 15101206673)) (node (lf 1117027414004498644) (lf 7010609518202224869418) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 116558836432926) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1044951123436044330) (lf 761931) (lf 761931)) (lf 8120967233)) (node (node (lf 10551960982613777399822) (lf 79167924437008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356260921) (lf 17046683694) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443580645) (lf 846753699786588172) (lf 16443580645) (lf 16443580645)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 1080947480969199640) (lf 57728185999369) (lf 57728185999369)) (node (lf 13557596300) (lf 139654620758136) (lf 13557596300) (lf 13557596300)) (node (lf 9372026984762366017742) (lf 855780696961564720) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87420906365063) (lf 878307491057238046) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446959) (lf 13422362652) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 9150666037728258162766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 846773494217146416) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558434312324) (lf 1116992774085738550) (lf 116558434312324) (lf 116558434312324)) (node (lf 66524279021593) (lf 9150449838557864919070) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 116011094081596) (lf 6510321693) (lf 6510321693)) (lf 3178765)) (node (node (lf 106113677910161) (lf 92368640737296) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115624206496) (lf 1080969471201902638) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257831) (lf 87970460565518) (lf 15638257831) (lf 15638257831)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1144046255204073518) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 7010609502809062080526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84122371432581) (lf 1008913528579162128) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380318601250) (lf 7822284261949826400280) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125297806) (lf 954873077803057210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 846766893926121508) (lf 7584161873) (lf 7584161873))) (node (node (lf 10035389090457605750796) (lf 1008913530189774888) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030800529) (lf 1116998268757737500) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728663) (lf 122606285078542) (lf 1728663) (lf 1728663)) (node (lf 2089211) (lf 8781587031169715273788) (lf 2089211) (lf 2089211))) (node (node (lf 10330573011789929414664) (lf 1117002671837872200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 116559507521576) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 6936741458422261956616) (lf 876647) (lf 876647)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 9150485859658302554128) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 17046683706) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960523) (lf 1071944682177413140) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 1080971123154092056) (lf 2885804043) (lf 2885804043)) (node (lf 103365905563788) (lf 9372062965723380514840) (lf 103365905563788) (lf 103365905563788)) (node (lf 16174948559) (lf 8265042170506912530496) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 855775192826708006) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 139648916504622) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424767508531) (lf 1117024657037197340) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901657) (lf 1044957720103157796) (lf 8120901657) (lf 8120901657)) (lf 1148555360443678942)) (node (node (lf 10671579283) (lf 1144046259834699888) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608856891438) (lf 9150666016837537234984) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1597603) (lf 8781505937789120135176) (lf 1597603) (lf 1597603)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 86871619387416) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 131955220676686) (lf 5302214667) (lf 5302214667)) (node (lf 69826572574767) (lf 1044925284241702948) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187981) (lf 116561319460892) (lf 1187981) (lf 1187981)) (node (lf 61026049810447) (lf 376860) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178546321) (lf 9372026958916594040896) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986896951) (lf 8781496949281563050026) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 139648580960286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 614427) (lf 950357389721616432) (lf 614427) (lf 614427)) (lf 3219847)) (node (node (lf 105014166282395) (lf 900799095143366672) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592305) (lf 1116992771199516718) (lf 4362592305) (lf 4362592305)) (node (lf 16443547813) (lf 8560136003903971360780) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 10201022488) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 954863182198292534) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788341966) (lf 1071954578587369522) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927820697673220230) (lf 1080971123556745246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695639569) (lf 16107044892) (lf 62125695639569) (lf 62125695639569)) (node (lf 972894631594852500) (lf 9150666041026793046100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131113) (lf 846774593728774194) (lf 8121131113) (lf 8121131113))) (node (node (lf 3691192343) (lf 123156241842234) (lf 3691192343) (lf 3691192343)) (node (lf 11511308769138242289688) (lf 9150539910550412492830) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1040479) (lf 6936606350433440595976) (lf 1040479) (lf 1040479)) (lf 3293455)) (node (node (lf 123705863905425) (lf 8855193839290336739344) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 1080973869248479278) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 6494001589552452780046) (lf 16577781927) (lf 16577781927)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 11342749829) (lf 819734300911386640) (lf 11342749829) (lf 11342749829)) (node (lf 8486430125394151096454) (lf 116560447045686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 8781496933888400261134) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261177481) (lf 1144021517400522768) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879669925) (lf 7822320290746845429784) (lf 11879669925) (lf 11879669925)) (node (lf 53331750412361) (lf 1080977167783411770) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 7231970443788607258660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992845) (lf 1144006675268616232) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284424723) (lf 1117002666804314140) (lf 32439284424723) (lf 32439284424723)) (node (lf 2023575) (lf 1004417075643023374) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 8781695128555888640080) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954929289) (lf 1008922877850550356) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956079) (lf 139649252048936) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 8560081958509419560968) (lf 1892581) (lf 1892581)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999074) (lf 9371954874934276915216) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455598217) (lf 123158187999296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 936830091722686484) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 89620801110044) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 900806791724777500) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858284177) (lf 7822347334334842257472) (lf 114912858284177) (lf 114912858284177)) (node (lf 1675405039932162148) (lf 7674692302657953431590) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 114910844690577) (lf 1335354) (lf 114910844690577) (lf 114910844690577)) (node (lf 65424633258023) (lf 819741997224280094) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 950356289807319082) (lf 14564368537) (lf 14564368537)) (lf 8523817073)) (node (node (lf 10478020865789331144716) (lf 684626311284719632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117023) (lf 475182) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 8781587002582412951560) (lf 7047258181) (lf 7047258181)) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 9150296712871999160344) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 131955623329876) (lf 15772278987) (lf 15772278987)) (node (lf 110620845065368920025317422) (lf 855775199403425830) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43432789811215) (lf 136352529055772) (lf 43432789811215) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 113254932529180) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1745107) (lf 9150539933640156676168) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 846773490995888176) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 16644595832) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 9371765731446508404766) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 950362887279837232) (lf 1728715) (lf 1728715)) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 1116971880478375952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806208975238779568176) (lf 123151745237038) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 6936642382528994508814) (lf 7047274535) (lf 7047274535)) (lf 3277113))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 116558433779736) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 9371810780636921724982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211053) (lf 130852622024760) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187857) (lf 1116999920575774750) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 927841584031383580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 680007) (lf 9372026976508780085344) (lf 680007) (lf 680007)) (node (lf 113643491687329514818043960) (lf 103361341259832) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671562903) (lf 139648916504634) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 9372026940224896368670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089183) (lf 720657313366704136) (lf 2089183) (lf 2089183)) (lf 3457297)) (node (node (lf 1008894837821472912) (lf 819734300642885648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042054213) (lf 1008919572671741998) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 8781397854696597929998) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 1143993478645497872) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 738678309751390228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11476967565) (lf 9150512885654113337368) (lf 11476967565) (lf 11476967565)) (node (lf 53331750412305) (lf 1144030862041055290) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124957360) (lf 8781496945983028166692) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 97316511015049) (lf 107215269134382) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289920815357025861650) (lf 1117005965339246620) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385289) (lf 1004399483859370004) (lf 5973385289) (lf 5973385289)) (lf 16779215036)) (node (node (lf 720660063086346376) (lf 1080987066810892384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 8855301938875533361192) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 1044909887320424456) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 83565970948120) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 113263120072776) (lf 119311039013001) (lf 119311039013001)) (node (lf 1126030764498567338) (lf 8781496937186935144468) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944059559947) (lf 10939121692) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026184060967) (lf 1144001175226662940) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206729) (lf 8265096213702441074752) (lf 15101206729) (lf 15101206729)) (node (lf 16712114405) (lf 8781505954281794551846) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1116979577059917854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 950363986388828202) (lf 16711885001) (lf 16711885001)) (lf 8523751489)) (node (node (lf 10478164998020038557708) (lf 8855121781696298680336) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1144019871287656606) (lf 14227767342) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 6936714439023520940044) (lf 7315693605) (lf 7315693605)) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3228021) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 8855193843688383250456) (lf 57727112224777) (lf 57727112224777)) (node (lf 13960298692) (lf 136354475212896) (lf 13960298692) (lf 13960298692)) (node (lf 132507192058063) (lf 846770199171924010) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370651179753903570950) (lf 13087522846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416622121) (lf 139646432821276) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 7010609521500759752752) (lf 17114783987) (lf 17114783987))) (node (node (lf 954846693886673028) (lf 878307492667850806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279136297) (lf 7379562407478526738462) (lf 66524279136297) (lf 66524279136297)) (node (lf 1663131) (lf 1044957720908464176) (lf 1663131) (lf 1663131)) (lf 3522823)) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557105825) (lf 900825483422728238) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912794663) (lf 801728704132038670) (lf 6912794663) (lf 6912794663)) (lf 3244349))) (node (node (node (lf 79791760605864921497911300) (lf 107212047613968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 139648178307096) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644899552838074382) (lf 9371900852629469298742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211025) (lf 1071960076145508412) (lf 7584211025) (lf 7584211025))) (node (node (lf 26939175854089) (lf 11275624488) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 131948912001052) (lf 12953460905) (lf 12953460905)) (node (lf 103367511432038938879508502) (lf 950356287525617672) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905708437736) (lf 8560145037491505184828) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 900812289283047464) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709622460577) (lf 8559955857719852957704) (lf 123709622460577) (lf 123709622460577)) (lf 3408153)) (node (node (lf 303139) (lf 1080943082922688528) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 1008922871206674478) (lf 14295834821) (lf 14295834821)) (node (lf 108807456308923179341512744) (lf 7010555459613533536270) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p27173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3a687530f821d4405383d11b4a0aa47ba8d71027e05240558009006235f20b1c29d1b22080c103829101560c8c6b886af05521c82053c3fd053a03147a8823f1b2a0bd43458db480b30ff46c680c51b3a0a747a88d91040608fc6ca8059000602ac1138d710f520aa43a68da51b6a1f047bb405987fa085c6c685d30b26163c2c58d9d014e0a740628f511b22080c11f8d95040e0a4c1488d990f661ed43a6874f0f821f443f987ab044e000402880571aea055c6d683cb00b20bd41b583691afa19cc37581870292058c7aa802709be10641f783fa82af029c14e80c51ea20ff411f8d95176a0f541798bb901ee0ecc07540599b1a0a740628f511b22080c1fe823f0b1e0a443da874f0f56089c02c8057000a00043f087b30e9a1f443e0877b052636642ee85df050a172c6ce8d951a0e34141e582f506d60da429784ff10361d6c3ca86f10dd6341c6dc86af0d8e1cdc26f83af0762055c0d581c285270a740628f511b1a364410183fd047e163c2c882910f6a1edc3a787531b3a1eac3e5832d0526089a7c3c29d1b22080c42fc85f05213dfe3db87ad1ebd3dd61038320814f36741fe80a7053a03147a88d8d1b22080c11f8f751b320cb46da862d05221ed43db874f0ea61eac3e58229044e16441494f759eea0ff4053801d053a03147a88d8d1b22080c11f82071b6a18b414887b50e9e1eac114832906413dd6053829d018a3d446c882030b1e0a44684c7b30e9a1f046da80c51b2a0f541fe823f018a3dd46ca43498b4e19a2160c2c105e90a761fe80c51b2a0a7c6b8829d016e35d47bf813901f636341368db30d220d2214ec0c51b2a0a7c6b88db507fa3e1c6c6826d1b661a1c14e8d75027203ec1a4c6a714210a760628d951b6a0ff47c38d8d04da36cc3438d9d053a36941e882071a12019c3378db70d422f0c61c82c11b5a3e2c2cf863d047a0ecc1a480f50916141438286f518c53e2e10382949f0f081c3378f869f130804196831a9f0f03146ca8db71e360afc3518bc29f071f041794f7f853e35c40628d951aea04e407d82bd13e91f7e43087de9efb0754075467d8cfa17f23e4c86110991e1643387c88ebb1d743c243fd87fa36726d8c55d08c91ae6036851887fb013c0628d951efa36941e886b91b7236d47bf8f831ae2081c6d883fd1afa012c10d4f858bc2188a2ddc5e10c410ff601a83ed0b7606d4270838107fa3d943ef4f83840e011c7bf821a9f03190417a8f799ef2212a7bfcdb5018a36542e58db30d0e098c3538b929efb013c15484689ec702ac7b14f7b80ce08e27bcc8690f85214611a8237002a167c14a46b990a20a7c2e782070d72086a428c5cf018a081c7bd8d911b6a18b40628f7910a2080c154804f1ae236c405585bd1ec73d8c1484f7b855e011c10d48519b2203146ca8f51056e21440338d7490a336440628d95040e3d4415c82390bda36da3acc75910a1174643387a8809f081c02785d104353de66da868b1b291eb63a987ac89132124321406987e201a424485eb082d3dde1e88f758d160bd21fdc3fb1b613dce17a8f718f52219c3e0428f851e217e3168db48ecf21a43da46b9809e11a2323c3ef009e1744203446390ce1eca149c0050639031610382a3054a0a5c6da8da51ae2364431680ab0ece118c6d885d1043609a413b8d8d1b3a36cc0628d7d052605942d984df09d636e437986b910be1d4c42686468527080c09f81491b320dd419682930f6e21843e583189edf115423240c59b6616cc6b880c51b49213e4278646818b00c40da80ab0c5a191c062884f0ed720ac3b54f6590c21fda231c2a51ae200d46da85bd07da0a8c6d282971b221d9c055862d0406081c231821b0b36173c6dc8647109221343a687530f661fdc14983fd06ea13846cc8f651af9118e1528db50b7a0a8c14b8d910c5a081c11f826904ee0c046c68db30bae118c3a684879092191a231cdb51ae216f41fa83ed015618b41018da50f521ecc41d8f5f05220a4c2ca8d7505920dd43548db71b320c9400b801d01de121c2314767815618b41018207001e00a4027804b1b6235f41f685bd036a03143b387690e9a1d4c3d987f705260ff41ba84e11b323d9c6dc4f6d8dea36727b5c84d1ed321843d04f678d5e0c927b2c14906493d8e3218f618f66219c4244f5f8406015c163822a9ebb1dc47adc86f0f2103ce27f879510ca206a078c0f1002a03ca7accb751472035c6734f5780aa175c1154f55850a09f42e5861e9ea715cc2bf872f0aba122a401c85b10053d466c68d95056a3642314c01b0016173420346278c52165c3134f4f85e20b945334f4d8ae614ec2c244398ae612b4228848c885310e421485189e9718e43354f499e8a199a794cf2903be3d1e0d880269e8b18dc31a85629e87115c2b1863509253d062a081a29e7f15040d2460390d6204a300c6030b16180279ec81510ca1e2a79dc567037215f479cc78910d620ba79bc6db0dae1c4c2d84f358aea103422884ab09193cce2b984bf0b013cc6228845e8cdf18e414a466d8cde167c3364f2f83263cb63c8886f0ef91e662a181a4834f1e6441b8876833f069c284819e9e5718b43204f2982fa06bc0ef4f278b8e187a792c57103523c82791c95712aa16c2790c3911e393c7e53e8c3b06b2307278ec17103893c6e6db8db50cf2365278cc1ff0425) (q (ReplayFast.packedGroup 6 0x1bfe2bc83b90dfd12462bc866101d21cbc28a84909ff313542724ff78ae616142c084d103e93fd62b48ff382aa1f827f8c7890fcd3fbe29e8f329fdb3f44088880110ca1dd27f5c40b08491ef642d87bd05b53fa6403877089e314d427847d38ad21f4a7f3c5430e013f9638285e50a313f8e36c87008eab002441587549fc30df438e4fdf82da06427eec07503253c762b883ab1e393f6e2b883a71e393db62068f6c8ee71e243b947798fe21de27ecc7810ee93dd629d8f338ae63dd2403c86f100d065629c8f32831b065427a818c9f930ea47e44fb18ae607947d84fd7898211a27eac7810fd113c626b84f09fa712543534f2d89ae3cb23a7c4d70e9d3f462fd852b00f2102c24d84249f9f0b7c1c783d69f9b142428b87009d571b6c30286fc9d43146437e8617082d13b67508def059e3aaa200c40109d93f2e170821f1d4913c636084f09f4b148c7d247bf8fe21efa7e4c21f067d3f1e42d87bc9f8b05540dd4fc38bea10927e0c6b50e410d3635e85b086970d2c28b834c9f7f1b946c64fbd82f614dc0d04fbb8ae6131c2c34fb9890a03c279fc0951e7d3ede2b98fa0810f023c04380269f6b0c441f44fb38aee1c3c37283b50e611f6e43587da8f9b21bc3e64fb18a7a161240cc86f103213fa7d7c6df0dc616c27d6c573099614e42c047ef8fe21fba7d5c875101b216c4064fa9899211927d3c07703253e960aa81909f4715cc2c24fa189a2161a7cfc0bd021d3e762f38622892312f42484f9b8dba1c027ccc077031d3e5e30686051f2b3e3c2d887110e313e4e29284a50af93e4630685b11f1f1c4c38c479b8fe21e6a7c6c4c70b053e2e04a86228f9f21943e74f8790621e0643287809eef1b6c36b85b09eeb13142c04f6d8cc2122a6b8c577076e07642b087308f2335c43c84f638e2e1c542d846b389b61c543594f53859e3ba27a8c4d709e13cb61ff84ec9e3702f40de4db989ae13b241ac837106936de0d5837f037536d60dd8dad8f121dfa6cec1a902da1dec0e24d999e5a0642052c16d1025028e051800b0149361636c85770d761afc3878d849b2b05543e9c4d50fa5364636c8d8d8aee1c3c3984d858e5e35f632c865d0b6135d62a181a09ae321bc41647b78a861eda684c1b101ca075a3f0c52309aa1f82683c6dd1a0b14fc30b870490db20b442fc86f10d9215630b86a6908703e40dc4815881a1122409c571071606b40e247f9902621ac3ff47d18a861f423f9c86510291f8627381910fbf204c435877e8fa7139c40a88650f1606ea3e8c1e302ee06823e5c5e10e5d1ede0bd81a08f6b035c08847b38d761afc2d8478990d61e223d4c79110de1f923d0c1a91e4a1dee0dd875b8f2221bc3c347538a6a1c023a8c5290af9084e01d82128e9f0ffc277474d8be217bc28c47078c7219a237fc6e50e6116d62da86ef0bf918c62d5859f00c208e22efc7a110c2213432045dd8dea17f22c9c7df0f410ff629f8518868b150c0d14157841a1ac41a2815704750fee31882cf015e0a42193c20d064d0f462f382711ef50f2e35780c4864b015c16381ff079608ac2c5858f04220c941b543cb83fe1ea43d5886710d21e743da82110b1a0daa1d8c0eb00ca14621d7c5050a0e3d4a1b9c14906430834190436b815e0b1c148434983a60eea192c4630f390a7641587f8852717443ce428f8cea029a146c411004d055e00b8326818b0524055c20d0649029e315864080b314cc28c4031818a36541fe823f053a3644101803104da36746d980ab02ae36941e880591b5a0dcc14787b30e9a1f0417a86871b6901660628d9507fa00c46ce81571b4a0f44055826d1b6608fc02c80ab0062081c0538d9906820c8419180170b4208f20abc0ab07fa00c41368db3053a364410180c51b2a0aa46da8d710c5a1a1c2d98f6281570ff4018826d1b66367414e8d91047e02ac1948157051a0a4c1458db50b660d241b587d30e9e212c321434987fa00c41368f6d1b650a4e062815707fa00c413686a718550a360628d9507aa3672112c6ff0a0e1c1a02cc7b30e9a1f0402c416390c2210a055c031053a36440628d95040e02aa0abc031018a36541fe826d0d2236ca055c2b9056e36dc6ba85ed00ce08f202cc69105e900c614e80c51ea236346c8820307fa08fc6ce803100b2366419682290f561d3c3da80a7853a3644101828f1f0e0dd40558da5055235c202cc0311b3a0a740628f511b1a364410183fd047e01646d6833104521eac3a787b5051e0dcc6d282a91ae236d4055862d052101660188d9d053a03147a88d8d1b22080c1fe823f00b236dc31880a7045208ac7af8329000635d414887b30f6a1d343a787c110aa055c1e28d8503a63c6c1df87230ca9055e14e8db707fa03147a8823f1b2a1a0417a40a7853a36446db863104060ff411f80c51b2a1ea43d5874d0e9e1f043da8291015635c41548da51e360f4417a405987fa00c406282851b3a0a747a88d8d1b22080c11f85e100b20ca411487a90f561d343a787c10f6a029c6ba80af10bd029e19483fd053a03147a8823f1b2a081c0ab83d51772005c17a83b5064a19cc1a44059818a0a747a88d910406016414780a7051a058a053c29d018a3d446c8820310be01660628d9d053a3d446844031818a367414e8f511b1a36441018d950b1e164c02c8329065a08946cc81630f66) (ReplayFast.packedGroup 6 0x43de17a87678ece1f0a831cfad098a418c38e50f58f1206f2879c16d20f21e5437887811f49059e3c890dc82c3059c00781609f2f3e5c11250f18a7e185c22150ef899204e2876c53b1f35210e0b681a90a4605542b48f8709ce204440b8f5b0f1e210c0e140bf903e1e1a004c0bf07f21fec00450eb85d20442874d06908f93f761b38fdca1cf1f343be50e580c24092871c30d07c1438603c8110a1bf05a41a750dd8aca15f286dc661091543667ad882d1075435e3878d9107b61c7286ac2e901aa0442869c7310e6a3f8c38287170e2a17842e385b0a1a306b4867c3a1038d43367ad9078a0ff035c83f847aa197187438250c981ae070a83cc1ad20f121a603a8868a18f1fec3d350c58cca198c2d850bf8e5e1cc43258385217e11f278ec1a91e39430e0d481c4a183105c28c50bf901e1e6c0e350bd9eb6071a85dc70f0e3142e638785371ea24084854872ea16f114c31f50b588aa119a851c6c1214542ce206848aa16306a40dd50af811205e41a250ad8cc21cba855c4c90d4d42a628b81a0a14f0124852c5cd080d428e2a18ffca143035c0e3509f8a86427630c8704a137019c11e5099a0de1c7a798c4af1e61425e3c8857ca12b1f2c31150938e1e424636c872ea11f024c0d2508d839e158a845c6130b61422628b81a4a10f2034419508582ee0692841c4e70c0620bc2be5081892a15f281bc39d035a40da83fc54f038541f62628586a0f70ee40ec5079874a403283bc16d01ae063c83ac78120ad41ce30c8224a0e3102c06b907120ad3e1e7c384e6a0e32004212506f8aba119a7abcf57031941b602e809ca0d71cc439783850c96072423d9069901a1e5a833cf3d0ac541966ca8446a0c71574232906188be0124203505f89fe200c212505d88ae196c245505b8c5616cc2ff90598c861fe64158840884f109c3fc84e2a0af1e544058862a0ab3ebc3975053881a1232828cf3d0e39413e7558f3d0e3541360b783610325412e2058478a0930fd4271504788a6158a822c16d0352070a821c5311f4541060a381d69f87102c7e1503f82fa009a439c75f10e61ca281ec5f30e0540ee228848aa057194423e50178a9e11e27fdc17d029d108e3fc84229fdb17b411e4fc99ed23c627c9c70f0e65208e3aa88229f2314e42c04f878fbe063a7b6c5310b011d3e299874e9eaf1bc42734f438cc23cee387872e9e531c3c2484d9d8ace40d26cac5150e0921be29d858090d73cf4397486986ba3e1a433c0630a31100e2018db890cb18147c848638ada40aa430c537202d216e24d8fec892312447fd48598ae2367242bc5691b29214e2bc8f2890a315ac79d484b8da63f22423c5751e8520f625a8f6c907715ac7c942138b8a084a41bc20b10a10a3e2d9828e86d708041b547f184a63d5a0e3c571038d089e1008226863b081418e431b840a0c6a18fc205063d0c661028318845708041154229840208a2148c20305210fe61f683f8842307fc108421583fe085223cc56d08f1139e26a84e689c7135427141cb8ae2072a0e1c571038507262b881c88e5315bc394447f8ada11fa23ec56d08f911de2b6847688f715b423d405b8fe2016a3abc8370ead1f5643087d48feb21a43fa47dd90d21f723cfc8690f3d20ae434884a8eef216c3bb475f90ca1d7a414c86510c52076435881c903f21bc40f47d990de1f623f1c7e310b1209e3f188468ff71f8c3fd476f90561dba3b1c82b0ec51f5e42b87d68b2b219c2ca482590ce214a3b6c8670ed9165641d8594904720f42ca45539052154a410c8270aa5207e4118552903b20942a944ff903a13fa40dc82109fd1d7e40d84fe8eaf207c27f405b8ebe016a004c757001140e62eb822d840208b281bc171038b15c40e250358a5215f62b5857c9e5b14cc796503382ee0762790c5711e411f2e2bb87ca9f1b15cc7c64fff8a863ffa2c2c5770b09055e2f7815687f7080c1fd4f7b84123dea7b3c20d1ecd40c62f68f4a8cdf082c337421b840e086a203c3ef080d053e26e814e8477082411d423d841208f22c3c5730b0d16062b985808473082411c4237841208da11ac209046913be26b84ee891b15d424645898ae6162220bc3f1082d0a561058294891f15d4247448b8aea122a249c57509251cbe2bb872e8e6715dc3994323841a0c8a817c17b0f3107762bc81dc83af15e40eb41d98af207620edc57903b51cc62bb87308e6b15dc39a45838a72160a359c6df0d650f4610483d083bf15e40ef502d881e1462815c1c30a9e11e27c3c16f0ea314a42b581931f0e1d42814c45108c9409e29f86170df9409601e809aa0471684310440189ae1b1420047cb8dc61f2a810c6c50d7a35f280fc70f0dfd40762f18624a0371c3c38e50198aea103428c5017834206940ac80869a1315e46844431886214623f0c35d02de1f822c1c573097e160a3fbc6d90e091f2632187c90fed40560bd81a2a0271ad438040e581ca039c01350119b6a0632807c4ad08bd40362b8816d0389402e2b481551b6d402624b8feaa00f05440d04f3d8e261c442d8480190ca2002272c4d502aa36dc79e84e4a00b3fc41eb478f8fe21e3a801c56902aa06346d68db6a0030df438d4fcf86ae3f3a7ffc6dd0e093ff67558701044a1b5c7c84fa18ae607a47d04fed80f23fb27fdc5770cc21cbc39986e507753946170821f1ca1))) (q (q (ReplayFast.packedGroup 6 0x4152916c30707c148ae1da83e0a453082c155522781ae42fa912c061013d2e9e4f78077174d44b62cc912ca44703540e3522180160034075521f87e2136428c50a98a0e42a290ec17900dd30fe622864d187d486e106820906a1486628684db1dd702ac1a848cf9dc23bac2708e34919b017401e809e918f23344678026810b231c46280268107020c000808491c705ec84748e191c2238c013511ba23607728b2c35f22c93f762978fdca31b0e4c8c65153807e454a841c56521054136297904ca163159c85852118aee48428e7c5cd239d439613790e4a29b05dc8a6434780d60d1a90bc53b1fc541ee0c1907a907b15dc41e421383fe084a90ac53109dd07c629e81f0a24f07ac89344018a66100286bd0d71e991b7e37186df1ec635f4399405989ae016223bc497081611da909c07721d5021e0f08177034a3424043521189b20fc42a186d90a31483e1c483871239482e1ce83a11239403e049862289770fbc1f9900e88870fcc2d483f10b4612ec905409787de0fc42d1859d0a7213342218445012e1882906c6d91a51482e334848aa41319a424952078ac21c72902c6510c9a24c28f5c4cf23d5480e1f783f10a82111a7c5c27b0b4616741888f8aa4030c3430c8284a3ff0e0c18283e8a3fb186c34f51fb899247b2866d0cd102147e618683e8a3ef05c44b251f5a2c60aaa8f9c57709b20fc48f1c6e523c542861d290a0a3e312bc8f651ef892a47b61f783f308bd47ae1f783f1012a150422251e9897a436a8f3d1e70e8e1d044d951e7930a1ce44c351e187de0fcc23350db87e60fc486d50f187de0fc48784f398aca3ce46af51d5a3aa1d242d891e1127947962a184d907e21b748f1c17b0a3147868b0873d12b9477e0bb8d74a3bb1c3c2b1416782ce07128edc3ef22d1476629f90caa00b401480551d78a863f8a8eac94b0b61474e3a1874512fe1cdc8b089a4a3a31c3c2bb915587e61364012802122a9473e2758406a117182c84548578a46215a8e6c5e10c6a16c2869c53b0db2434a8e5c53d0b0945ce4c3897f0e7226123f8c05722e5080610087f0a1cb04a487251c9a26a17f28e3c12301e147162f38236a3871d045d5500d835a40328e0c7a50ec601f28dfc07f0ec61e928dec4411f0946ee220809e93a7275c4ec873913a53d867b08f2aa3732c2c5878739162146de06b8d0ea31346245b451b5874a31a28d9c62d052146c65988b290e722cba8d7cbe517d61ce45f451ad8bda08da8d5c067046946a62ba857913fe2cf406b8bf8a34f2f8406b89f8a34b018411c51a380c208d28d0c061233f179c11c519d8aaa1c728cdc0fb05f9466639c8ac6a32f03e4029807ca32b069c3945193852645f28c8c5251959463e5638741159946361d5839f16b1462e02a9174a3130e7464651878bda08e28c2c2cb015e0a428c1c055045946062ba857900ba03d28bfc5750aee19b28bec05705aa45d62ed822aa1bb162c2c78f809ac302dc3374d5f8a3a43726a9c8270f6134be05782f3856e45d41794d2b8bda3dea19dc33b1ac2354c12c8d2a9a53150c382433b8676357c12e8d28867709541318d2e86730cec27e8338a2f700b478c517980da019c24645df8b7e177c8bbc0331e3145d63b38290a2e70af417b8f71045545c62c5858f0c8545be3fd8764a2db14f40f78f8ca2d7102c24b8478868f145c39787310bda0d1c11e51698a6a1b046dc443b8cbe104c2454147887617240218406816b051c05a8026a2cf13cc27d857d0f2207128b2c6cd0bf61bda8b1c29501660aca8b0c70f22bf0e0c38e515d8b9a1c828adcb930bea2e328acc48d0cd5455e0e680b501d545560d98562a2a7066404d49939342262c24c8992a107147484151518dea371a8a7c779107145360f181d882cf14740b3514b895a16020f8c1f11f4545268858620a1eb43d43c95147a12e070a79ccf390379426e0228164837f17b484d41b7836e15240df51458d8a1c628a1c47b2283151c2be513f8d4e121434f46a5895e1a9289ed0210d453d1e26086a69cc31e5c40687950ae2035c205875f0a97152c23c4dff9b723d44026815c83b703646ff4181856e0b0c73040e582fa03940be81dd03b606047a3513b9f5e1cd2435c0b101dd1a9633084510d4a122c30386110a2a21aa3a8c4a50ea144e625a86610d4944de2cd8322a26b209c3d351338aba117a898c45f0aba1c62897c293045544b62d386c682fb06bc0be81d8a18f431c1fc4ffb835e3fea004c0c1001121163b188449f930bf42df8fc90f8944ae39b8af2a25305bc0b68b40a07f060481f51279f46141c2848d70a24b0edc398505f8ada102c82f4ff38ad205bc7f9512383524032890c52f00ee413288fd0e9039510f6205843ca23b3da43b4511b8a123e8a83bd10b0c3e16843634d9982da3664806475180ee1d42439c40b10e517965518737154d10f603b9076885b10f421685188bc717942f18518a23315942734a998a3a148c28f8a98a22f05b46cc511594fe1cdc53d511396961cdc5a751118e3a1c84388910f8b9e1b1a886d10b1e7944268849101a202319c39e8c62a217171c390510998c2317439b8c5ea20f284439b8a14a20b30b461787371855164e10885930701440e07481d6a20344043a1873918c9440662e873718c143fe0b78190a1fb12e42c350fb81b6343a87cc2b91f01) (ReplayFast.packedGroup 6 0xfec070876f0f714ca62dc8f18a6370cb498d47b184863c62148c7b10f7608ac0018290a1ff15840ef4fa7873221627c8c35921fd13362668f90851b14b47d3408b8a820a34013808b08894b2e02e886a99f305dc0d28087024206bc0eb42ed85da0bac1778be685db27fc17689f899eb4b2c67a873f0e9233e267accf50e8233ea993ccf7199e1ce46634cf78e761d143a38cf6a5974b2c6645325860a0f9a991d1d313414c861c18720a63f19ac397531d816e0a528a3c1a90a4e159c8a34e6b83da47fa5d8cbb1175a1cdc5d44bb18e721d0c5d84e499cd6392298dc5d10f0a460c2c8831ca2df16dc20e808322de0fe298cc5210a4e315298bcb970e722e426b8c1e302ee1b646b853158a8602d60d281a100ba00fc05a531380824c462e5821aa61f087c5c8515b89ba135c0b245f78bee456c2fd8c448d5f1abc191530d835a05c41ce81ca869b45141a68718a61716cc2eb841f0d0a17fa984c78f036d4b0627a84fb084943ce29684fb03121092866c5230ad243cc866929a8daf1b6c36b85b10f664b02983c66121254c1605480c2a607015c15e822a9c93392472582631c9d39ae735825904aa39d2735ce6b04ba398a980c74d21814bfe1e292631e3d484e369833ea10f129c90944f7894a421a238c4f708e2207297ec6e5052a18ec39745518392071c27d84fd0a9e154423f8fab0e514bee24f92df09e64be64169166a5ef10741fc52b586420c8c00b85a1047932be07b92b5195e129c66352f58db2427a6ccc1551b31238e0f688e2a5e7024401352f182aa2162977c1ad0716071a958c17b0dba486a954c6171ffd4a9e6c290baa547130430b869c994f1d2465351678392071c27a92a6a2cb201c7ad92a8a1c30bac87044f38f2e4a8c40684f308f941fe06b8f5b100e4afc1c287350c9641fa201c6c30a6a100a88cc52b22c9428628e9118919b1474958463d822a233205dc63d01753a867558ea09cc3126c73044278a3e109a7c3c5231f0d11e61d281ad01ae127c850916708f14bb63258728a5c3149497044f989f21ca2970c4a501ae4b82796c6c11e594bae29a86c11f3536562828d94a5d34ba43a0874914754ba6515873d144d4b9e06b80d517f54b962f687068f7b0354170821f0f7a1e5a835c731070a035c24f854909ea13cc835854f223d4b8e1388312a5c3102c23c52df893e4afa96ec0db0a91218e24f80d70a4a20ec205882d08f2201c43152db8bda19aa96cc6db0e094b5e8458286a5ab182438252d389ba136c1935275a4ea1ada968cc0d0c9a2fea967cc5101b62f12966cc3d0e7a30e2965ccd10e7a3332425c35d109510562288414a593127406d865125460722963c075258d21a62548868a58f0d740c952c58b9a117a961c01b00420fc4075848ca583183411252bf900e3d6c06b90178392071c27d9016a4af495c53852bd86ca29fa95dc5e90dd14ae61d08c68a56b4ad451084a919614ade233846908a2134a938c17b24e14ad625284a3144d4ace260845e9e83022c7a052b18aca138a957c451095e1192956c07103454aae20284eea553035c83fd07f09f611f28a0c0d52425433e0d690cea10f01dc08844798f2e3d6c406882d228211e216cc1c705b23f1c3cb45498e5e1cc432583852546071c2a4854f0afa421c23d5049a09211a2953c5490af94a9637283b50e694a8e3cb8f5b101a20b48a150cf81aa433a41ec45110794a86097812d0d4d069e0d381caa53f3d4438d815106fa42c2359c70f228a40843598d7ca113141c844529d8c9a2c1a94dc15509cd4a66008802302b94a5e38791450dbf1b7c3985295973a1ce45d15293805a4a462df8f188097012c0b2528f8ba208aa946c5bf04213c9e3e58f270e31473e02691ce8fc71f8c3d8526d819e49b2945c171072207221aac20d04120d52944c4c90d454a1e2c285071b194a16125918a90273d6c4095283809644e2940c04502bd49fe24c840b01b60e84328911ea057102c8154f2f82da3cbc0e1527d80ba009a93dc21d06a149e6264813ca4ef3fc40de52758b2a217287ed0fd038d49ce2648468a4e30f041a7526f85ca0442936c45109621192935c1ad214149a603380ea9e9f3d3c4db82e7137d3ef60a88fbca4cf0b9c1728a108b1314f42c450bda17a1f92932c4cf0d4d2b0656082eb138d498e1ad836514d949861c58391182546d61d591b497ef301c3308bf6a05b1b9c816525f8e1e49761dd8730a4b7036c85f52599dae0a6c761428d87e20a3292bc361182949563b88110a1fb3d7408743af8cc212e487e83af0b01494e372872ea4a3494460382ed1701494616f82e71751493e3628f50a49b0e541c88bcca497011c89c5229840e48a2924c74d0475491e2d185ad0dd2487a922c59d0b46187a921c5e30c3d48262d183f10b520fcc9045241816248fa0bac175004d48fe02e80ea8dc30d4c1a586e101553f6617f83e88c4f1f2c8a4437b9fb20442102c4410c4d080e101820506f548f605880eaa47708d411b806b0e9902ee05d82948bef19cc2fb915aa47329fc1b08c1e88230c1c1f4408d88220234223523781ae11e291ac05d013505fe1a5835302fe02aa919c16d219148c637287348a07140c2b1522f86220f9a89cc5cf0435183e330860e9fbb1e543c08fdc882b1054249505585561c4c8b1460f907a44e42ae84570c1e)) (q (ReplayFast.packedGroup 6 0x2edc5df81ab02aa1f4c39e86b50abe2f0a5ddcbc70e722f122afd0730ea605845df8b7b02aa0d74711441387662ed208fc55f09be05dc0f383b317762ef43cc85431aea104c0d2808f23464f4467c811f16f63a1c988913904494f460128164977b2f145de81f117812ef61db8739178d2eee1db892f27a2008c008855f09be05dc0f385ab82ca35d22afcbbf03ce05dc68483b3076e15e429b855f123221822afc3ef22d2491a247cc111e9a302a209d3d303ce05dc79f84131776125c5de4413892a05dc0f383b701d2075c2af81af091a123c28283f10826021c2d586690622033c09d53d3978212542c45137a26e086a9e8c92b0e721cdc4918fa1124d1e660bb8798a5370c3c93ac6190d4d3c9e3878f26a13b4e147fc85c124e941c60aa8f989fd71b7484e4f5780ee14ac0b690710dea41d2377c1550ad214ac7ab8feb0dea1bbc0c687df25353d5e3ff88050c061d747ab44238ad214b42118ff8a79f035c93053cd8816193406b90e921914f2e03b80d720e2415c2f987050d921536730875f0a9a43227ccc52d1f313e9e2b4815507323e9c1e98d98a77f0e546cc5231877248c283ac0d70936102c0b690750519072e0b680d5277e072a9e3c52d00ee41c2945c6cd278e4a2a9ddd3bb1fe54f262b48fc4a78f05c473053c581b20dea980cd9907a64bc297cc1d301e10d1e1a386b98d724c02970cdd30cee3742858c3591fe51d6e0d48856838b06a4858875b0389411e0668cf68a23144428690469f2b114c2334eb182f639661e583509c8f396412e8e469d5305ec8d281a49d27035c97092df25f13a3636d86050e093a1e7438edb1d6209047494e879d523a341248e869d53090c12a8ea8909705bc4254753a2d21b0427882250ea60fbc2e492990db63e529e1c5a10dce02ac1a753c18622079c1f353bf9eba421a9dec5350d823ff29ddc6b521753f6e2b381a9212e3f6a9dcc35902de36b68058dad1f494ede0f6908e830b006c0128185243d3fa603b840b01b2126c0888fe908f94ed67ea828ca7674d646c553b1838620b427a857c8f530f5c3d48f24a75f3a9c6fe82c71d814eb603481dea75705bc1464d998352148c6cc52c782de4b1a827d1690d82457482753a9846e46b43718f3aa17b42f41eb53a781ae459492a51438a5201d4170849f01b204443b88777100e20cc8a152f18ad24bc281ec07720790dee03b837b05194e9629d8ff6a747125c6af53a18a0e3fda422c053083a01fc4228600a73f2f9c60387470e8230348498c0e9e93158c3878f48a73b175c1288057058e354a98dc5d50bfe20fc2e882c904014bde0a0931a9f3b00bc97b47fb84e23e723b2c7fb0eca02029cdc5d71aa51e6604987989fab3f541eb501790121e4c80b51c3a3862eca832c53f20c9432e29f86dd21954e6603380eea0f741ec2b086fea72f15a40aa838b06fe2162960c077093604323bad03f0a31072625390d501aa1dc43ba8f5b10024b040e4526182e21b4c1d59260a72b102c24d847ca2d7112c8b5539385be2f029c8c7410e76317a937c73918753546038926e9a9f35446a7832d1a653fe60aa8ff8a71f1b0438c538d83e63eea9c5c1e91f754e2636085351fc54e1e0f98f4ca70b15a494d41b98ad205540dc53838c3a4db29c0c53903d63e8a825c49b20954dfe3298728817f15bc2b484d50356402c38680bea6fb1b048b48fe7044a1b6c2e48f94a6f707bc7a6537987ea4ada9bbc0d5253f0eb40e34f3788021b043a98f37253d4dd60f291caa6e707bc8e553718126068a911c39524454dbe1d186530e1a1ca29b6c53f08914dae242866c86970834104834aa5ef16dc97b4007800e000c196831d26d31644116436b8ba2118c7af858f06d54d9e7658eb9058e384a6a9c22b1aa617f29b2c3ff08bd31ce1c8838b18e5007e00c801f01dd4d8e3668171073a14ac06b81ad24c339840e54b51981a0b9451c4b3998a219445e24b37a4c22ce45a88389166d2ce61c3838f1671478e2bb91e290cf05e4433442f885e018c20b536197a62cec1ce8bc8a6bf05ec0bb83baa6bb14ec9adc4c70b0140f6205856d0a5a13540aa85691f0e063c35a877d0f06206440186c9207a3faa40dc4c51ed9188626a900b0f1e206a1fec6230c421b741fe5041825a04640eb411f82ee0694043811f20814d6612d824f1d094d5e75b82431d31189e3878626a167196c859511f8816126c06b911e902713d440987868b1307942c453558a86432a9a9c5670f41471e0e991c6852700b48c182931e314d462df9176a69f102c297905f10361bd43ae828ca69b1b741a7502f8f6e40bc01f8164a62b4c540ee534b83d63d329a4c16503454d1e1c1922ca67f4cfc83e53458a0e192c79d534380da08e29a0c53b0fed4b1681787b702f6150c36c870f1fc642447ff86bb0d7e0f2c2f085b106a209cc318419182de0d840c85063898a1c7439090630aba4b1299fc3c503823fbc0fa533d81920344013533b85ea1f143d6917ca6731a0c2da4f7f9efe0daa39ac6d90e694cde15a82b9056e394c73b8d2b1bc14cd62f38f7a99ef17242034cf588360fe2665ccf519ee4c9c3a1873719954cce6338c3d0e8e318210acf6b04294cc610f8ddaa327464c78c532f802a003404f532d8e722bb298bd3171729029e33c80a6a6571aac18e47b98b8600dc78c40e1815e) (ReplayFast.packedGroup 6 0x257c0e080d7261a21bc8aa84950e121c3c4c383bf1eea260a44dc1f1030b250405281851136453c45688a92696227a456d34b11d522a64a08185014a226c8a79387002600940af857307e6136401085a300363dd40ca8f4d013a07ac0d988b91102455447788e902aa1c3c03b8f4911f619346c0489b8a76239c4538bf1229e232c4af897d113622340f48f8c913705bc7ba8983094214ec43784bf207a25e227cc1e91e9906164378185098e22220c2c941035a3dac0ca818502da43243ca878109f24f549d18f9902aa235227cc86f092a15cc0d6816d21921e543c080d703824554384870f077e236c9e9907113210efe3cd88790f2e203432683a509f211f20c2c1951ed6035c4378495038215cc45788a90816455438788b50c9a43a493540a5814a22940c2889b0ae647b48f291550e1e25b439f8f6b183506164a080a523da265c44d8185065215cc0d683c526f6455438783bf115a3e9c7ba80d7274626bc9ea851f24c122b62b991550e1e006c01080ed004a06cc1c5894107e613642d186730e7e3d2444b80d7240a386a0c2c3290a7615cc0c286d9116a1cfc908489b913616a42d685af0b46167445691d5134122b68f68997113623441bf80a5115a06b41c583c51282008400d91fb03f603b444780d7038e37946878f5b23ca1f944b283bf25ea243c1ab82eb07ad47b644d80a523da487c827894a9f4f45b47d3521f915a48467ba88aea3db226c05291ed115a1cfc60088b4a3db16a42d685af0b46167482791d48f3307843cc504f83ca3d324cbc89b11da15cc7ba88ef22aa1c3c39f88fa915745a4475489b913622ac4cb8543078a13641f8874111f61b648f1925e932f226c455838b035a1d048f7904f132e4f4a827c16702d248444ae499787e213642a191e312c71b641e2925e9157029444d889f12820fbc8f791690e8222ac45a851d0db21c3c96e88a091371d0444d93d311b647bc1bf81ab12c5226e05283ef08e6226c8b491ef06fe06ac45589639e721e3605e91e088e705dc90840a58b5a16bc2ce85a90b462504052904f23aa15e491f816909fa05bc9c08963134225945f890090a7e265c4c5900b0f1a1ddc3c3885f06fe06ac42b86b5203e47b438c91e1134a132438480bd071a02fc394888f08e64b024b1c0a5209e48fc0b7938102d21d044b1900b0f1220bc8f78d5e92c715e49e986d9243e14d480f8962a47f48fc8ed8944a7470fbc8b48998a47f16b42d7859d0b52168c4a080a5209e4754291923f06522fc429f938106fe06ac42b900b02aa15a46d686b50f161e2427283630f0220bc112818f27b618644d093a313194f6e487890b0836357a9c0c8d10e824e0446d523f8b5a16bc2ce85a90b46029482791d52626230c1bf81ab10ae36b435a835906c641cc482504f830e14ec5f8914f1eea4f6c91f904f262723549898c1aa09f15ec39f8c0111b64c4c827523f93321cfc4ce8c018db248fc60053db8a762fc42bd816902de300460d86d90e7e413a9eacf75032a26327d3cf75112102967d393d5014a15cc8aa870f27a64e5c46d40a5814a4f1c9cb88d0814b02947ad882d27b6231c9eed1ef1b394f6e0d6838b02da4f5a9ecc3ef22d228349ebd1ef02cd4f567d391d111f53e9e0c383c50e821cfc7d388ed274a23ba7d3c73f030e0f149ea853b229e4f5c7d38ff713314f5e7fb88d4a7ab1d044688fa7278d133e26790f0a7a70fbc8b4899ca78f0fbc9e3504f934a25b40c1904ea5a34b4442b53c7a2d2265a463c3ef00260094010801b22d2231a9c0c013004a008400d8085077236426cfc07b1b3d4c4e1ac8daca5a31ad490b523f9b2207447a6514f87de004c012912782ba4852886c1a91b6a3f7a827c6dd1801402629a86dd243d3dae26291ec9d0f449c607c70f22a930062b9853b243d2ff6055934c97f7476c00993d097f309e49894bf383ce168c00d86dd03060ecc1a983e7061608e25f8c6dd17df15e40c1921e97bb16b42d7859d0b52168c8ea4bd18ab2155428c4bcf8a4a40225dec49718a52eee3158bb58b7e19047b5917a89ef453c27b4b7fa21a1c72535c16d278d04761f083e9023a299e0e9923e94c71a3408482fc90e70edc209887303d62f045de8bc68abf157c6034923925e1cf4491487388262f0c43983b7178d21ce39e8bc1091f160c439848f08260edc5f7873717e521ce2478f4d27022fc2247c57b076e21cc24783b710e6298c0f88a6a94c70ecc1db887317a21b342098c0f0bea047c50184a716fe147c26a816f00ee417c5fe84ad0b0d21ce5bf84d50826047c1d9856f10e6306c4ff86d31e9a30340f88a670b0e05bc03b8495095a4d3c5fc487387661cdc5da86d314c61c342b78b7f0a3e135420983851e9a07c4534858702de12b4968887317f52ed67a68bce96ff410c20983b71802301439b8f4d1805298e1db8bdd08262f647d1853b0e6e2f6a209c41303d641f252dca6314b601dc5bf4a6380ea01e45314413978210441db8bbb03c629841d98bb5159e078c3a983dd07b6104c2b38fc10e3a1c4c3908bbf1232246c84187e10f6612545bd860b0d4d10461c1841099f3476c67c441382aa2efa08fc11f1782079c7dd411f823e29840f383b708262f1c7da8bbc99f314d48274bbd8e7a2f0a2afc7390e86303a209c413023e079c1db837d159e14a45dd8753178e)))) (q (q (q (ReplayFast.packedGroup 6 0x3dac4bf41a5807226144a0849f0a4e061446581ab0afa20bc3c4901b23c20df478d41858ace232a0c0c3b90dfe060c87f40a5905a201c9ca408581ae1c3425083be807306144a58039114a25040428185014a243c49e849f07de45a44a29035105e180c3c48529118606ac0dc9385017a1ad41c19098823f06b49194085810a25748b080a5111a00e405288a7030a25fc4a085a90b5a16bc2d1859d1196047c4bc84cf1135047e1f78497023d021601c8185014a0fbc042897f114e232c8f7811fa2d225f42b2852907de06ac0aa8d9d10a2420c41780bd0d6a1e240dd837d2131021617c8203034a06040428723007206144a080130b5200942d1811f0cce0cdc445888110fe22440c18bf10af2127432690090a7e28340af84d302aa391219bc33717e6247208fc8850682047c46e4341a782237a17cc181040606940428889030a16a42d685af0b4616748ea895305f222e443993c085f306144a0870d0a521b4c1cf890f02de15b40d591ef206a20b4417885f0e5211c440c84d505f2079c4398d24840702140c28924834b060404290791eb620b40c2890f124a14a48f7857c8303021401c88a081db217c27e8728810b021439185a30b5219c401082951282194c1d1801b01da03d40d281810406386c6fd83db07ba385c7018375056a381c1a08df68407036c46f41a58b52008414a85a3003608f41e18e1b1d7e0b1c76841818ca616a401082951bd206041828e6c81db194c1d181e701da0ecc74040ed83ce194c2d680250b46006c193823d126a39dc737832d1cb502160768085110103b60c2888f007221f41d181ad02da4f62042c0390e46168c2d486711282194c1d180850af221f4009802503060ecc804887f141a057c0aa8e40810b0614447803910fa250444586d326de21dc41a93dd10fd00e6042803903c62fec8ef405ba2d2059201cc1850b5216b42d785a30b3a00e4101803900b606940768185115a16a42d685af0b4616740b891d513424f5c9d1403980b606940768185007222b4042894111be05c41ce93d9111d0e7648780ed11be035c0b888ad060e252c24f886325f6059c32589890c2e1a7a19bc5a90b5a16bc2d1859d0407475447741a5a2c20212076c39d073e23ea042c0a51279016e01c8543030a02944a080210036016c446895f23ca2fc447380ed03f646da02dc0390a8606144a085a909b20fc401085a30036016c04291e323ca1b745f8909f01da0a54338820309a606944c98497093e127451642038132187490141a59ada345c6a29205059e46a2042c5a90b5a16bc2d1859d010a16a42d1861925ea0c34338869e80b700e42d6802500b60cdc10185a30036241411d81a4866f008400d81e302ee03bc0ee41a5911606144b2894100260094010801b01da238490580d7093e382c6fa92df049e092492a405b80b600e40c2894100260094010801b070a0cdc4b2888b093e069428b81771a0a23847498960834b00e402d8337111606144b283851282004c00d81a5013e130487841a5893e150c00980250042006c0d281e311c23a4c4b0861724050cde2a180130b46006c0bd86dd1a0e3e6c04f8239065f3ac40d1405b830a16a42d685af0b46167402d8085a3aa306a02dc5ad004a168c00d817b0dba08e477540398a86061405289410042006c45481ed132e243c3ab803900b60cbc0428c1b23ca2fc4477892901ea43ea042c38503da004c01280210b46006c8f58d8112c202142928497066e05a40bb88e107d7425c861433783da0fbc0098d7522d24f42197c1ed245e16b40128c1b040705ec5fe405b8a86238c6878c1a807302940c288a903da4c943ab8997128202940c288a90072016c8f5895d118624fc6b88525092e237c7ed891a80b723ac4d740398072265c02d898923d64e8a02dc0a5030a22a44cb890f0eae230c01c805b065207b42d1801b27460c441f4837d1a1e08ec36989410a4a102c24b820305f2425c78e42f987de22aa101c70d0e460e144a085a90042168c20982950ce2194c9b7887110ea1f6c406837908fa034c15b82c709d9016e0d588c6807300e40d588c280731d5c1c28185014a22a448780390e1a016c03884df002600940b2851d09aa07b44a08d75215205a469493d70be611b44b6405b89be07b4009802500b500e626f8185014a22a40f68013004a00e402dc165033d00e64a080a5030a22a44cb83290eae243c0f680210b46006c0498095047600e448589911ae223a407a892101b64cc201cc4df00b607b42f983850026009401c81690b55016e0f68013004a34a40b290a88073125c20583290b46006c049823b00e2147426a81ed01ee0fac5e7905f0ffa1ffc40286c90c0634a47f38f8b0d6a0fa4850842706fa054401c83f71aea477c289805b0e12455202dc7d90daa1b3c2b6881f04060de41bb844d089e165418b832f066e208c3e08ea500b60adc17c4757830a252a236c6d3081615b482f87570ebe21dc410846d0e5136062a186dd0f6e3aa47588f9a9a1f150c84f8517276d243e48788d10ad24f1a4cbc18517b926261f79169131125b60f6819f23be0254474490f8ace159446348eb8e1e1b642d485a3263d22b60d681ab117122a62d485ad0b5e168c2ce91d5113f47ec4c1489ba3aa260a0c2c0a51282061444d889f26f6223244fc89f209e239a44fc57323ca) (ReplayFast.packedGroup 6 0x486c69c8d31065a24ca454c4d709ba4a02453cd1d031633fa281c5010a052296122802d031647043d846578bb645f43f186568b2f165c2cc866881d7006c01080ea8f231e4486748a18a2a1cb4245489f889e07ea44dc017003a03aa44bc5c70d8d048e0e9812307ba07d40fd853d2296471a442c7ad1099187e1dd92530781162610992911e0d12ce1378588885f10bc17282f1180d10be4fe82e7146910ae207842b085e117a230d0c52125110e01c91f10072225c25685870072225c25683ef07e611841f88439088615d426c801b022e455c8ee4443912e008400d8851088603ac44d891f03d63d3401c889707e20fcc2d485a30cd2122c25989210886221444f88a100ee006c009809d00422144075889b123e07ac494859d125a187c2fa8d86913f225c44d81f1123d226e494873f1261225e5ee8928912b02c408d84852731038616780e0911f2cdc9b0488b805e45ba2cac03b0b2922060159196832314bc0c8443d8a5a10f243ec5231ff121de3ff92a690eb16f467a487181ae4bea3c6c4dd0f19123e0f5848e822b045492048638a464e1222bc45721651d5e1f9875690a3482401c4443888600e2427d0db007120668f48038897712ec01c47ffa3e200e23f5c0391d4100261f680088f1b143c90c4757a58600e2378c39923691bbe7d593948dc31b6c2f38d288dab130442a43eb8ace0faa367c7710eee3d6c4199166838b05c40e2466794fe055457945fb98b61ce462a43cf8e6e1d1461e42c1879e0b022d5c18b0101166e14e884e8b2b171486382128b1301848c34539894e190a292c3bd10e60f0a289c2b7015e46ca07ec0fd223a4d4207ec03301fa030a0a6c14d1ecd13f659c8c6283b315e42b1850f03b113ce5d88bae89db060c37044cf85ea3dc411444cb8b36408a238c54303c64212236c0db072a071a21ec49b0879113e2c385810a7a07d2226c5071e75109e366816f1031104e0d481c687570eac36991951e390fde06d8653075a13cc2a843bf82a24ab21cec0d9210d00e601c893886bf145c84f4337870a430a179c0db253d0bbe0aa8f908477192c9ca40978ace06a424f80d709e645949d840398072255c04b82ef05e608ea17cc5671f890bce2bd85a90b5a16bc2d1859d23aa1ce48b089ae84770bbc04b803912820bcc0f8823b115e23541f78013004a453c17c815f133226bc86688ef03d6161c2c18495248a26340aa8e271c561074377423b8e6e08ec17c88da8477453c39b8013004a057c17c88b5133a055411d8583248a26442fa8e2a8477055429782f90ae607ac0f9823b112e210c08f86f1222d0be62b98e8685e74c8c177cf6b1296025c39c916112b908ee60788fa81431d1460d40978142025c1f783f32565080e0f081771e7d025e10180a1012e00e417982ef05f213641f885390e8a0cdc1af88af23c608ea1afd3970e7623bc4d786e517dd0cde60d873b135e0cdc457816f26250be63a288d485e7080c04b82f30e8a2662179c0a1012e080c01c80130a660fbc277802502ba1cec1798745135d0bce19b82ee840700e42d485ad0b46167479140a1840600e4050809705df2f744d587471341080e01c80a1012e080c19b82ef0e8a15cc1f78013004a235c458870f22aa1bfc4b4835902de36b4893899a85df49144c689ab066e23540d5837f0a56004c01288af06ca453c4cc815f0ad205542729003034a106c20e8891098e390a101c0390142025c10189ab04771cec4d74203812e00e4101873f1365080e3a2809681433dac05041a586ca01dc80841858992033c23440a1812e00e44a080a1030a1d1c39d898b134a407c468920f124a25941ad837f0e8e47ec447849b05ca03641eb87eb0eee3e7c8f041859346263c292849711ae0dfc0d585670afa20bc3c4878d0379028604b80391282061405089410072025c0c2874723f6223a0c2c1850e8e1cec4c588ed134a1c3c295840b09360e2c0d680d7038e42fc36486e523ee39820c2c9a311ee263c24f838b1d2502868fd8894812f00e44a080130b46167400d8985034a242404b888d014225e404f8625093617ec03c8fd11b6620044188203098a25fc0c2883a8407025c44681a5121200e44c280a112f201e42ce85a30c4a17ec009801b013e260c17783131b2d02860508097034a00e44c28203130606548e94203911a24244c289410042168c00d820312fe0bcc4af823b123e03bc1af80d9043e37c2101c3ef00260fc400d85390996162404d84448143239c01c80a112fe47448f340a1807226140d28909012e22344a080d7111a3dac0ca898312f20bbc42d4097834a242401c89850026168c2ce801b040625fc8b688a706ce025c4bc8625014217ec6cf40979f5a025a101c039130a15ec8fd91d3130506960d2888d0406227a179d01f23cd080e17c8673034a223411f8039128216a401085a30406106424c9245123e0a5433586511da63c5c145828906023bb41798e1d024a3a0a1a0c1ad24fd080e3398039130a0694101888c85f319cc0d2888d007226142fa820392f2025c8e941a5807226144a08013003603dc0d289830942080c2bb82f9066e229c297870f22aa1bfc4af86cd02de06549228979013a01dc2fa8d0b20bd0cde2bb870f1f62455217cc1a5130600e48e989848407260c01c89850e6e261a0d2c039034a3dac8b941a5834a)) (q (ReplayFast.packedGroup 6 0x3022032c0651ef9136631a871c8987130c5f387471819130e3a1874917d1112607f82b70a261d9c17b44478e2a1c5c6be913a888b1ad442b43ed8f220c721edc1ab0ef6433a107c20f1b150f1e12f8e4c86d314d41b4437187e200e440c80eb0cc2124a1b4c3690d861bf2126c24d1f350da62e485c71b710d2627b831c8657003c04f432780f2072218ec56710750c6e0e98e0886330e541c48b42853b499c4fa82f117850a1e02b85d7057a354a126c5c70e09083e1078eb8845b0b1c1678ebc842b0864155420f84be3a120ffc4ad08a2418481441998a863e6a0c5c5bf042a190a0afc1d3024a07ea0a0c50d0a1e0d3a041d0590bf90136126814080970054337404583a63ee2002c0051a4e01145fc80051a4e136c26b850d0a02012c6a685cf0e0a1b1a025c04b1a82011469081991a36138435a8d4709ae14342808d3b0e061bcc62c404b800a349c04182a909ae00146938647008a10dc18d40459a7633f40028d270a1e14040258d1b0346062c0ff8d47009a34340af804514e501360ff8d4719fa0014693804b1a36062c280850f0346013469b84d70a1604141078647089213042618d490d0e26fa107c04d1a6e33f408281ff1a8e0014693804b1a36062c130888b1a8107fe67e80051a4e012c68d81ff1a1a083c13680051a4e155c114c04f08cd083e69880550056013469b810504c2062c03e876107be4bdc69c41ff800a349c154808283b3135c26e850f0a024d220afc50b0a02111c22e84488097135c26e804a809b001469384db09ba057c67e82a50546343469e81d904d20bfc1808d311a7602ac3c68d39009a0cb42c58a0483b3001469382a30ab21c7c69d815f19fa001469382a51a1a0a8c69e850f0a024a0c68d81a3036a062c520415f800a349c0208275054644e42ac871e8283175c981411b857e4a12002c0051a75020e2ac871c809b34fc1e3850d0a1e34e41a78371065631a2022c41d083e350422e8d42807710642ca4029a2e217f2002c029041e0014698803b19fa018410484d909ba0ab401e80c9004d00a601d8cfd0052346c01b80051a6212cc6a580451a8e16e412e93290baa1e9c4138d490cea1772022c26f234100ee0148d1b000a34c426b850f0a0201c412d818b0346297453b803b1a9a1ee427087a51a821d8c02282711a6e013410782ac809b135c0248cf708ba10646a1810b010501166a6850d0a02351c38186f314f900ee28080290a1e01c40d18d1b0316096c52e8037000a34c41078d4925261e9414e8763007634340228d1100a6020403e810101fe350c69b827108ba351c20e8d40808b352403882090ab2155c26c84dd0a16140403380b1004e01246a088751a86225431f804507a2351c223841d14e5011626d84d909ae0a1c96b88968077096c6a492930f4a1d8c28080290a1e01c40d18d1b031629740028d31041e02f44408d11055a0c0c1e88a7b0d06351a014c4d709ba001c0b2804d0aae119a003c04522b500161168005065a34e426d832909ba0c9a002c0071a1a00a40af8d4100761e943b1879d0f0a17440ec8243043a083c0a08d3d000a33f402a9183044e176c6a5811b1a220af4114411b99fa350408d81ff04530a9c69b41ff85ba09f411481ff1f7108a667e8d410a1614046a184450836042c4f5411b81ee046c03f841b1a8500161538d37063208a41138591000a015c18e8d111a7208344574319857a344408a81ff83a634820a0cd21000e3434014815f1a8200ec3d187d70f3a17440ec824307a60da40c388a91a3622ac0c58cfd024e22bc6888057232640e41138d4b1a8e0af469b83dd0d2e09ec189400784860764014879d0ba21e143d2815f1a8200ec18c81ff000e050468d81b507a6164a0a0c03f22b5001e69e8d2107da0f6c0cc8d1b07be0874286850f06a234e400381410eaa015c1a48d1087bf136c26e80aa8333135c26e803f03310c66014815f1a8200ec3d2876303b2090c26b8cfd00aa162c452807d1a36061c0b0415f8f4a1d8c18c8d0d0b561e9c413824309ae0f7c0af8cfd028e10dc6a390a50bae353499c8d4882bf00cc0ec824309ae137402a858b114a01f468d818702bd162e07c858a8b5707641218043009a33f468d805503162294440858b820a344469081231a6d0f7e18c831b8aae119218cc7a7104e1e943b1824309ae012422e8d430632351c0a38cf719fa10640168055010216ac0c388a91a350c6626b8d490092175c34285ff0bfa106437990a51a9900a6116802883b30764116c5bf1a9107660ec87ab0f3e00a63d88029005a00dc67e8d1b115a34820eccd3f0662090c26b81d90f0a1e7418c9039045a351c2c587b1007600b46a0814719f90c6612184d7000201543d8932919fa17146a381471a81076669f83310486076411482bb1a6e0c6469041d9863634f469f83310a1a143c10e83530486156c2ac85570b2222c469c831d1f12001411382bb07460e241d08d37182a0f7c39881d916ad22c6286850f043a0d4c9694319863634f41ef8d3f06621434287821d06a6090c26d84dd045208b40028319064e34e218ccd3f06621434287821d06a6156418c83a307121cc463b431b9a7e0cc4286850f043a0d4c12184db09ba0c9c69c837106320c6c0029368915f00f426c84dd016249f2456c4d709ba06660cc815e91571434287820d0412) (ReplayFast.packedGroup 6 0x102c24d90be91cf12bc798915d08751bbe9b7865301b21bba450c55718a9202e33d87668ee723845fa4767894e102c9ca880b101e20043bc84250d220442376ccd911c2301236fc3b307c11a860ca8f4d1f46161c7dd907d0a3612542568a0d15462db466a8cef19c205b4535811f20ea1bb473040498d4e117c0248464888f111c36f4113836e1dcc089462999ae2384601455780462baa07ac6e50aee1c3c85d8f4301ea1cc2226c17b0ffe150c95886dd0f723a3484f8fe70e26114c0a68351120a005c11c4023889a008c47340a5814a0c72226c02311f9025e0bb84c9030a033c0f080968853114425786611e8622847c94147801a0a5204bc3091e7e025c22640f589920c24067818508ca0f94353855708aa03d42148628827b1b6492f413ba5621ffc4814097827a04ec0a38d610d41008e0118096889b191c15643e5899206140a386a6812b02548074023a2c21d9c48583e50fa211c401f85431d1a15e43ff915b02ca008c0d78ffd0f721afc22643e587ca242e18388eba2be0e0c38987110e42443c8fa43e58a863a3410d92b10dba09343ff838320a1086e1e19346812f086c473821b012e3ecc3b3421b812e309c2bd821b07ca23ac387901f0dca494c0fc8f430c962434506890f12162d8a487d06b189524362648185019e0c24855814702790f961f2821b977e3ecc10d890f1a0e032c506890d07664d1a486c1ab0ace316c620890d168d025e04b88e722c21d9a04bc09711fb0f9462c874718690f961f288fc923b22a415643e5928621da04bc09722c2086e2bd821a85af0edc0fb40978196283416b86d90e1e42b439791250c962d1c04b8c4a85af032c50683e50ffe159c183838322be1b54390855d0e261afc8fa82070c8e237416b8f771e62117c233869f092a02f406480d1249617b42f5903f24022f449a380710a3621cc2be88390ef2043406c8c4a87cb15ec1e181f7060e0e0c1f249038dba34143dc89031ffd246e06d902a921f0ed46c8490da1b24dda482c5431d1a427c48048e9920a23a2485c74716dd241e26080992705144628887b89207114c48149058e8e1d2467748f7899223da481c4c91f52411c22f490184724694005934891fb30d43a08c5a8927124c01c48fb90ca0892475c8fb0e8223aa47dccc30e72331247bcfa90d4e1c6422982d691df05b41ca90c291db3ddc28c48eb998a1d1c67948e999821d0c66148e798ae1d2461a48e389363d5a470c4a701aa45047ae904491bf011c98848dd8f661c8246bcec3058e3822374c6e92385231e46387470e823042463cc0b0e763022461d333272249bc61b48b9972e2e2c3a08b9091631d043a389b0915f241c48b8741121922b694a8ba08dd31d1c39d8bac8d5b1cb435686e891573b3c1618df8908b00bc422448b8c0e414219bc3f107e6122c01c431182da218c40883e11eb60cda065c0cb07060c441f481e711170f8480d83c281970c441c180cb20aa457a3c6c6a30bc21a9a2fdc7110d7a1c6a10dc5fb18b1032e10391ff07063ecc188919d240e1c842e788ab2542045c09780cb0d46086c2f0826d0f1a457c7a2855d1e7a19c41f8888a91570e0c18882af01763ea2454c1391ac21a8a21dc55d08763cf2452c2bd1d45223e0b092991045222e25e848c90d70044011816490473cf41a647b98a863a343d986d71fcd1ec67ad90cf17851e4600b800b02c91dee7bb87008ecf316c39e8c568e0731748218c568d532efc567815514c1170e60c8c1f0e7230722d3c6dd1f9a0d4a226c45320cd0fae39e8c2a86eb1ad47cd43238bc618920a6c3df02990b5e30287b285131ce456c414d829a158a024c04919ed052e00b814b218105760ae8e471ca505760ae8e750486393a0aec24704a2392a09fc44d1f4500de0b6852907d5003e38186f307b20c1418382ff05ba0e145c989e716f62e2459a90cf01aa1e5c7e38767172e0ed45c3800f006e488444d813f05120b5c0ae8b35170e05c45c481ad070a2e440b38b8f16f6433c7ad882d0f261e2406a88ff120614dc561831d228e2e3479b8b9485af410c0b24289a19e1e5c3bb813f21aa01c47ad882d033e2b0c52e91411b3a2e340ca8b90827f129c2548b8d0b062e4201bcddf1bc2378c1ba832d05ad003e5c989e716f62e2459a8767172e0ed45c380d5120223f43bd832106464ad4357801d001e04fc44d85a70d520a546ee8deb1bb63754144828b0442088c01b91371bb100de2e1803710451dee5c98373076a2e5c3b3c7370e7a2e547a68b908eab1cf460d471fa5062fe411247038de60edc18382ff172e2e4c3818b910e6e3d345ca470397261cf45cb46f387060f8a361c73d17091ac65d38a5e8d0f1a1c5d78bab0e7a45845d94687a2c22ec20bcc1791e811a162ae872b092519d638787ca8c7f14d46dc45ff83c605dc98a90328bbb1d2456441a78916123432580d3034e1ca22e4c3230d5e1ac47f34345868a067c0bb81fa8b5714ec8a5459b86c6293a2c9c6b906a1143e2de859b0a1d164693b83d68b172bc41bf8c2c8a1b31cc5aa838716b914065788c5f169a4d4c60e43a7966e223c280839b074e2d62280d2b916a504862868f451eed017602e848502421402287c5bd006a0fe2285c67520b5140605b80ee81eb43bc09e81d301e913de2dc825f1e31138608c886a8987130c5f28c070e8a))) (q (q (ReplayFast.packedGroup 6 0x1afc35d870508e610bc9aa90930bc236442bb8a0f1292310c8458461094e18dc2698e691aba073c7a4446d86ae2e4204ac0e70a8615dc2b485850ab61c3c27f909312c605ec95891e51ffe06643e586b50d761afc04a90c5034605448508811102e3d6c3c78db716b6325c5ec81a908d919961bf8c2a8cc70d5c5c945858e92156e0738543078a1c3c6c8935f066613fc1dd8fff03321f2c35a86bf012a068c0a883548a97156c0eb44ff8e1e475c35f84fe8a8b3ae43418eba89ff1e642a186d90e0a080c84a44fb9b6e3fc47e7435596920d54614447fa0261f4a1aac1a90ad206ec40987d2866b4c3c60c433386fe30a2073c0e709f614ec1e2854508fe0d547a78c0106660dfc5374333a12636441c292170d761afc536864b09aa26e453088a3218a29d42b680d9032a29cc28f93950816203c40687ef0f7e0f5c16d8333066a13fa23fc53b078a11fc2a2c1f50b0911fe1aa870f08fe15141bf8c128a8b15141aa8c128a8b06ac96843558a761b640c183b917e20d5486944fb89f6039c2a587490a8a4e5c980839517b1151607385450e1e1c0a2a5c54516924e5c980839517ad15161e281fd20f615143768c1a8a8b05542918749085e1c3c6c89093070a151433286630a96402c0d5837f0f161e2442b88010f021f9c35a8f9107ae28647f182250a7e17cc63c8f99094e43ca2a5c97112de1ecc38c4545a126192c38781550a46151480581ab06fe1e1c3c58857100e1e0435a8f91179a31f450c80d91fc64e5429f8c788a8b31c423fc3590a963fca073c54509f21514073847f14f2039e36c80e70e921bb43b98c1a8ddb0d649dd40e782aa148c36c86ed133e32844d0900b03560dfc3c588570f021ad47c88c1b03060ee491886ff0ac21c540ef8353044a039c2f682390c264732376c6d90dda1dce0c183b924621bfc2b0871703be0d4c07492da8ddb1c3c6c883850ee61bb4638477382aa148c0b783591f223fcc6d687810d6a2f5c3f482e720020f5a2a2d35d0a8a1c3c3818a550e92294a381cb490e922d6c376c1ab06fe215c2a5c6b50e3115166c88385260213ee53c847f8e9229ea212cc59084a13ec212847f03de1bb404283411fee142426280f5089d11fe62c842503de1bb423f8a8514ca15143a38aa08a8b0e241bf83af153a407c7d08fad1502283454b835b05ca0364205849b07ae1f944038f33268a11f223fc1ef084a151423f842509f71d1c62a447f8dda0ebc80f8fa11f5a283423f8c9518de1794647447f9f4228347d6870f203e0ebc83e8f330a0e363479d81cf0c96140c2258c4105ca0dfc1b2838907ae1fa43c087e5100e10241468c7b09f6036423f4545884a07bc3768bd50a8a1d1c5ff4545875e2fd42b6901f1f423eb45e58a0d17da05bc3668077081244842a5849b269e1dfc07d85450f120e9a376c73b18b5179606c854b8ada14bc890849b08161df4403854b084d10960428c3488130dfc1b29121070e3f521a0d3a124bd07be62b8341010a07bc66184090bca4dd421246a181b24e522f2cc0316de330c0d4853d0b0212548b68a0d24461e5c0ca914b101a335c48d8ce2881302140f78409198507be3a281ee874f06ac1bf81bc83df02143508341010a179429e91cb03ca07bc5b181a916c628345f180d50b021c3c25f914b195a3c9c65b80f10bea194447e8e1d0dca1cb41d38e188d431cdc66243418682315a314c37d20350d061a08c58884b1cfc67943418e8a0d02204c8e90e8a33aa1a0c0851986330439b8cc50bca0d0454781951e4e330c0ca8cad0bea1c3c2b98c750a5e321c3148a0d224201dc253877d0f063d6c40190370b5610945b18cb7081212b422884390b0e35ac0e685628c53131c7dd858103d2141c92f45ff8c9604fa2f2c085198633043a18cbe868302146608cc3151e23a439b8cbf198a407c5f18c8716c617940b684cd195a0d049368cb68bcb02145478a0d038207d42c18cad11c22f8a2d5c52f00ee3f0a2bfd07b0772060c37284bf0afe1bfc9188561275a2f422abd1e50bfd103e2078670891f4b1c873884a834f1ee408fc7130e3902162ab808503e23152042c8a1034e3d3483e848f010a047a247d1610bc9047e5918b250e6e458459340859142069c2c384ad1f46146c7dd8a0d20fa3d340ca8557010a458408f870318b61cdc66b8ce300ee19343b380d301b2123c88d411f9e9a18a43504085834e22847dd8a0d0b0e12b47d1850720fa3d340ca81c103521a8437687730b5632746718cf3010a047a3b9c70f11fa1dca376cc8f1016334a350d07d0d42326a2d5c8e31205069e1c188a1032a07cc0f59063141a069c6478a9719aa2dac4058cd30b56335c39b86ec9017047c04286eda2c233620d3c3831142418c0f581f3032a202c25684510b56452c28291610bca069c5b68629920a2dba2f2c5e51549069e506816d0dda18a40d38c9b0e6e32720d3c1ad0e1a0e940d34629941a1b2c677862916491bb659386ed19e1202e450838320c607ac405886f092a2d1c0f98a0d21ae24345428aa3154e2a74487c08524d5243629d8c4b02da14b42b8840b2795202e45081f3141a0e0c83181eb121a33bc5528b6f19c6129c296807701ae202c535490d914207cc506838320c607ac8b085e51206238c5b689058e6e2dc2481cce10e6e33923b9cb1b19c21dcc54e48fd81ae) (ReplayFast.packedGroup 6 0x29e21a7d2a310be4bb218cc1d7151206ac1bf8aab0a3a088e11186b50cce1f4a111c8b511663e5a0ebc1d70e82075c0c6c2230922063435a8857035630ba0c6c4910dba148c2b4871920e6409c2ae818d201613943c483f5105e420422f418d82aa15a45cc8c9306c601ec0c6877f0f021e243018831036e21f441d80bd07ea49cc50f42238922088c60f42a98d6a44c20ebc33309be058418c81d70d6a215c0d58c2883af0f141a781830dba055433985690e32409c2ae856106ea1e2c3f9886310fa0fd42e0818508ce07f415482a701a238b40eb8e1f1c4241b43248d77109a095c7b4917a86eb1c6438887ff1b6e25bc47d434f82aa1c743908e250aba1ad40fe88631f52205c05e930886330ccc60c822382aa18ba0a1c397071a2f5a062c007078a088c2b9853b10de0c640a1834f26f60f0463283ab018a306a1a7c14308fe088a19ec3c505df4d6c0fa4143800e088c18c82ef0a763ec45e18a7b1856050c0d5837f18360dd442b414394f625344a881428633088c003833d0e7e11fc9bd886f178e0f141e08b4f142a0c6406a84ad0cda03c462986511c35031636e817b03323ffc1a783530d760f7c062831f04e6068a23fcf4d078a4d740fa433d8446001c39f82ef9f6214ec17784910cce29fc6178c1f0a4606ac36e847e85df12443814223800e20046328741100231720a1c3970da60bbc1ac90b102de4ee43be877f0f0219d43e6885f0c061704909833d0446050a0a4c1770af2150c0f08087029206bc8814801800e10a639f874918c10eae50886d3169630ac79281710e1a0eac25684bf189e10a461f470b82aa29ea381c66714fe18be1778359216205bc3bf86750d6a1e241fa81b70b2702f4837871889230dfc61743c989222aaa0ddd301079206a42b481bb0f161e042918859079a3f7a248cb73272e328a214c51f1cc10efe256903a863f14643a6934282871aac291856f0ad2135484e86b70e16217439487850c5e0c7c0a18820840705dc2a190851aea023c43583bd01c905260bb85430dba1edc817820309ba05242c942ef8a460bba003c703085214f479980070922284c61684290e0615a463182f126ea2d344008c1d02f60efa400c429000e1244509870326ea2d3461681ab0a7a1c3c7908171229606546288801188d124638193730853202c0038b4d0352317c2488a130e1e1d246318bc51fc210a2248c813000e202c38783c5169a06a45e283950e92318c24892cf038e1e4c30190bb0d6a23341fa81849027001c62f461b8c364992405c00718be2f143a48c631016284c61681ab0b1610a638787190d6a204c2148c50902714742b4849f01b215f479c882d105e02f44038603119a0fd47eb846722d6311a405c00718be1d24631870309be025a401c195229628bc24c8a32877f0e2c0d5853d0b02452c24a92e7038e1e4c3cb87890eee36dc1df81109003147c47e86c91cc11fbe1638e5e8f072d4417382f114011c0e003870314f9126606d840b093242fa381c703000e162c80f87830f0e3d6c5a6939711de2f6a3efcb3f07122d723c1c1550ad2402c0dd81a916b91dce24c891a8e67306c9dc8ca48e07001c53e800725fe4eec60e46ed87aa0f3473346758ad23e943ef887c8ccb15a40dd859b82aa29f22c2c7330e2e4c722a7cdfd1ea63b021b8d0b71f5d00460d488fc800f001c00883708a9319bc006913880231c3c84886590cc2137c008803925621ee2008c6d91a0a0f1438790910cb219846c892f50a8649749af85490032004443581a31aea078404f454980721ee21dcc3b91ce111de155924b055d0dc600383710e1e424429d87f70d2a21ba1dcc3d51cc90dc600383711b220e14980870f2122198436c8d05153229e45308a7514e6036c24b854886e3001c6c8837107720f140fc8473113a21da239c4df02c20554711859b07aa2cd41818e2086e3001c239837121761c3c84886610072228c6c244738e1e4244330803906fa0dfc49b8d850e410dc60aa86d91a0a2a6438790910cc2192c2b490bb0d6a139c3e98811102e153c0d588070eba3e446368c7108ee31aa156c3f306e1039e0aa87e0812b3ec45a5400789be039c04a8fb10a861b642bb83c50e1e3644397847301ee21bc1a2915507764d7c9588fff033219d435d87b308c218e431b814d06a24b8c21684dd120209cc13681a3000e0ab22adc6891dc511ce07380951b221b641e2870f0e5e3ec42a1857708e64dec437834522aa0eec9af8fb925623ffc0cc86750d761ecc2308637029a0d44971829d13ea282c06d8d13085b10b435c44739f624dec4ed43458d7e1c6204ac0e70aee0f1404a83450ab611cc0fd8d910b0a0eea331cf632121188e1728b3c88e71994508829d1b221b641e284730fda20d46af831d093e05dc2a18c45189e4d5480c8f350626074c69144738a3a284414e8d910772306c1c2909308e605dc2a186d907ae253c6158bc30cc606ac7f187f726aa1ad435d86bf188a1f4c86284a502a2313c26981a1034603640e9827b1c01156e3a4834598ba02540738577078a0d140fd855b0b0b4ac48f292c48ab7258c1a2d01f18321b641e2870f0a861c04382871d0ab60c4c153827b26aa0d148e792b68ab705dc2a186d90e0215dc21790930e0a178435f85c90ab64ea423686231a9e3b7421686891db5156e2a186d90e02)) (q (ReplayFast.packedGroup 6 0x3040e693a3129e4df20e6d38922d20fbc9be873f12b5030608981af018214ec1e282ef208506be08980c1000e06bc62b853b1e9a21bc36e833d168e0f149bd8a0d05e207340eb8199092a1cfc111914b19c9088e1e292bf01ae1dc40888071202a0f2c93841d7872a0e6460241cd83321aec35f937b141a3ffc2b991e5256205ec36e886f0a76424c38787cb08c23ee43d98637029a0d44971842d1a2603545df41af8182001c62b896303ad044e0608223022614d436084f122d23e3c75583ef039a1b740cc81ae839b07342b3828d0e824e242788151183e256c3d0837d19f10a360e69389051a1d0447c428da2d20fbc9de41cda2d20fbc0e64113800e044a111c00702264e2411187410e923192111d38918c21cfc62e420387221ea20d8c15b2555059618a92708183001c060816503623ec43a941b18362407c7ba8c5703af1cfc62d41b19eea21bc7d881d71b220e140d88a0d14ee305c14e835902de0f5c3f48781051a12fc62041d7941a21bc0eb873f18ad075e6788c7f154e327c178838706b205bc1bf83d70fd21e0414684bf19b1059600381650e824f1c62a873f18ba07364a493bc8377382416a8ef882cb03040038113271205940dd856709e205443a48a15039a36dc3c4882f1076075c36085351d563e3c8b483ef12b63124200882283af3cb466e41cda2d20fbc4bb90a3194d06ee089938918c106be1b4888e82cb45a41f786c10af2100c0b28718828b17ac28c40c189f2030400381af03761d040e68579028a05dc0f08d09031a30620a2c1cd09e245a41f786c10a6a135c2bc8dff25322a0c00b81450dba1cfc55487eb06d24e3c25e843a839b1d0419483930e460f143a9879903c211b41de8e728377001c06081af030e1d4a0d8c37f184d06be3a08c54831b4ac48f288608287306c603821f1751039624680388183001c27c85790286030426b853508061b048b493d3080a1c640b2879903c2066407241658e2613c4360853509ae37fc94c81451e7a3ddc2f186fc82874e2427c811380463152072c579078a0ef4288923b01ca395c4b5892f043e245a060c02319d9001e0b281130a7a3ccc0608007017f1cfc6314007818202fc0628165000e044c8b6853d16f228f46088cfb24461e5c0ca914b101a06bc66f4113817e059406083c502261cfc0c6844f02861314556418d8226050c0608a8702ca133454d851f017e295c0d4873f155a166c1bf84df0fa61ad40c64143817e04840e64113836202fe0b281d7028606ec7d880c102ca137c0ca906306fa080c05f89c1150e29a454d8a9f03560364329939510121e2433240bf82ca3ccc28d8195098a030405f8a1d17b6324464c82e50225080e8318195098a07e622881dba0520a9c02440bf8ad202fa0ddc1651f62075c0608007147a30441728ca906fe050c0b28569155e148c27283f5147a13140ca8cdf02263cc4674411380ee0554205849b0846044c1fa80bd08d1050e0eb81651f62076c0a1832901821cfc65289a7135206ec55641db82ca065400380c10f0615a46548cfb155e28f466f81ab06fe055429184e500ee129c42b83f502261ad42c941d7a716059205fc4e5017e062e1fa818a839b06c406088f511e2295c5ae93b9037702fc1c6870d03560dfc80587870fb20de4319885706ee1aac3c587f310be15a429184e50b8215bc35b909d10ba1b443c28729265617640b58620836303040038ca9155e4e5c5bc41438182050c39f87331559050e06080071952050c55741af8ee633a20c5c44b08bd05960b287410182317a0b2c0c1000e319a0a1d3b9190104ee1c6839916b903160d481ab16b903060628f750316050c06080c50e820ccc0d8856909be0f140b281990d6a04ec1aa416586660f1460c8f250f423d6c0a887e502ca06bc5c841b18e822d220d7cfcf1781062e0a180c1018a001c7ba818b0922137c1e28b4f0352066435a8c610a3a1f4c09dc1510f6e04ec0fd418d89921c642ae83090091062e7ba8c61169e062c2a18e8d0361062e28e909f0a2a073460f895b12ba2f1c62486d71fb60c6424a905c82cb0d7c2a1937103f635d20a1c0c50182001c1e293a502ca050c3a08a78828705940a181a9078a4e941e48a890a3a0dfc111416582860f149d2939702ca1d046144165878a4e940b24143878a4e940c58143078a4e940fc847283170f149d28a5902cb06341e441438e82294a090c1550375030606281d70af2137c2268007018a075c0d781651f6219cc1e283bd02421d040a1833305d611fc7788ed9054e0a8c14c8dc91df63a4476280c10c5a062a090c007018a075c1e283bd035e05943a08fb1072e04820e6c515120d04867d890730d7e427c30c85791782252c4a482e50f720c0c76c86ed0d3e048432d81cd03b631320d7c57909be113424885431d1a06bc0d8c237078a0ef45cb8c1f178e14441ab41afa0e61afc35a85431d1a3ec40bb8c2f18c225744ad81ab0a3a3cf43e9820302a206c40d781a3215e4bca288cc2f070e307a23fc46d18310eae181869e872f0e5c1c987411799080e84f895d12b614420b2c16504063ec41bac741141d059626f83c502c9080e26f83c5142a05960f081770a860684842886b011e0594012814904050d5e1ab8363843e3aba175c2eb05ca2e0218ccbbd18c1075e0628f75018a001c18c874103ae) (ReplayFast.packedGroup 6 0x1c05f80c1084a04ec1c4829c827705ac08980bf0182109433989b9277204ea0b5c113017e0304212870f000e26ec4ee83650dfe4eec50b4113834a0dfc0b580bf0182109400383951f7e407c1c2811308021d1452a4395817e03042128007072a0e269dc80a0834b05ac0038745185505ae05f80c1084a05ac1bf81ab034a06ce387901f0e321ad442b8a4e834b06ac1bf800724c60ebc7d680bf0182109438780070e321ad442b8a6114e629d417280d90936216c52e84c506063b6a0b5c1a5075e3eb40b58006834b407c5a1416b94de2edc6098c230bca3092039c00700e605ac3a28fb116ed05ae7f78073817e03042128569000e1484617849114fe25645e38a150cce4af40d59003036606946d6838905ca1f4c03985c102d600242c843e587ca033c48e440186ca40121cbc44b209502fe003873b017d04ee5a08a051f42306a05fc0070e8a0654298813b22da02fc7998a10817f14c400380bf03520e5c1e9cf33229631146328c4f0e1e0f269b188fd0dca306a1cbc5311e6630aa04ac745012902fe05f813b1f62206c5a5413b8a624d6c09d881b000e1d14508429d8e8a26fa09dc1950a620f1407b813b053a206c003901f0e8a0314632429d800e03dc40d83970e8a306c6158c45053a10221cbc81b072b02fc53d42ef881a10aa149c2450525031e06382ee87270c3c30d43918bd21ab2126c6dd049903f605480fc836715a40d9438d84a64c2a1bdc0cb1e510de601684f686e715a443e4369805e21d21afc085161106c629b81b086af12d422b43558e8e001a060c6eb01810c6632e86590cc200e42d84315a126196432e930700721eca175c4a12799047605b811c8447094c98d41e5857a4cea0ebc84f2279073629784268367148c272415b8baa142a0a5c49b14d5044e1788622818b1cec00340bf8e8a001a011c0a1000f02fc00380c10226008a05fc0230a623ccc011853122960654060815b0366410c0a581e5018a02fc2868b4d188e31440b884fd223d052e0d980230a62056c7b68495018206548a581cd06fe0f4c0a541cd817e03041e28f1f004614c48a58195036603dc0ad8f6d092a052c1c3878307ae1fa43c08a7d2756311a0a5ca87194a32440b782f102960dea0d9c0231eda03042638a1282b7030405f8c1c8297326406c8bda817f008c0608007017e044e0f78fef084902fe08980230a6202fc011935b00460f1409dc1f51f4502fe05f80c1203e319a05fc0230a62008c79980c1017d044e011853101823ec409d916d1e66088c01185311e66044c3a7813b01823ec490a8581229611640e6853109ae15cc38786e523c6494c2b185eb0296105c00a81b282b3035485e413b8182008c0898fb10a621d3c799813b004645b401180c10e7e452c6068b7519b63d6467381a9253e194c834939482771cfc0ad411382b2044c0118531018204ec8b681d7044728f44f18a3914021c3c37281a91005075e09d8159022605ec011853109ae15cc06081952296075c0e6c1cd1821075e38786e50e321ae472c41cd818233ec5bc8cdf19d206a491190690ee504ee0ac8023022614c48b680c10276008c39f8c0d16ea28e406a84130f2e06548a5880d19b6021c673415ba2da28e20accfb10045044e40d8022810f194c35040238182317c0038023018230b40608193010e056408982230a6e3d4435784ef07de493c2bc84d7039a03043878955252e1acc79d8faf08a6423485c4087810e1d04089822302b205dc2bc85370ace0734060815102b636dc3c4882f10760bac92388b103ad0bae043856702a236dc3c4882f1076088c1b9837f039a030418a8bc512ae255462384fb0d660bac5ca43158182088c60e42eb860647f2043c08705d50a8e17288c68447056480f82a283af337c045c4c101164d920acc15902260f1404381fb0a6e0a8c92f8517200e0564060858b0a01056606081cd062a044c29b8087039a03040ac91f30dca3d0c14c82231e7623cc4ca88930c9621c20acc0c10b1603041e2808703f6159c08988c70e822de451e8fbd07b5021e003802302260d540bb81e11a1203049368039010e25cc430408786aa044c0f081771a1249b401c80870182044c4958860810f03040898355063214dc0eb81e102ee056493680390b16423c06081d702a2159c043896709f624521aac3c506320eec06081cd054620644aa92968633001c18c8022862b25cc4ba829906290c66089817b039a0c6440c833d8dca486c14c431981821d0463343158e8232a2177c4c91edd0bae0608a12811711543a783ff09820564045411382260a8e0608193878a230a089c1cd000e0304212819302260ab44aa82998dca3cec32e86590e1e0d320c9d01f022703040e68007084a0a6408982a305d60bbc18a80c1078a162c78f856701820f5c3f387e90fda1e243c08835206a30742948567018205bc0c98a13185a041c1d342ef81820b9450942eb8182073400384250532044c15182eb05de0c560608a7c85df001c0608425183a14a4314856701820d641eb87ed106a15f424a89550612206489e90ba85d7073400380c1084a1c3c38c895505ba2064264913c85470e141c7896912ce4a5a14cc0c117890a361f883f30925088e1c587de83af05dc0f081a0839b044c060874918c5044e62f80c182263dd406041af8d820662060c1af000e))))) (q (q (q (ReplayFast.packedGroup 6 0x93c6fe863d1b25050e2ed814287a741d455d43cb8c8e119a1dfc31b016e2bba1d7c6db20a10eae4ea88e315750e9e1df850522950cfe39c833e816f0b9c34f86a3095e02dc114c7210e3a15749258228858321cc0e982f6816f00e42e58207091501fe05b82c0805700ac03f439980be026c0cb83e886832c341a08b2e85870b0c75e82bd1c2d0e5679d8cca80cb02dc032438f93e227cc39c89ec8713189c665424b86fe4cd401c81051b82371c6de824b07aa4be422388ac821335bc084803086ff0d6c6b780fb1ae50d6e07f81051b750d562af8c0c8697027c051854310cd0d0639d833fa0362cc2132ca3514721ce451d415b883a056a08dc11b057e3dca131c0ff1b0509861318da704c23bd2131c26504c6366a17bc8ab05720adc70b42599dca097476b424984923a3a12bc2571b12099474d425784b2095c6d342c183a649a2053c2c11d6500060538849109a17447b4821325223ad400082bf22e909ce22e82731e123af410982bd0f3e1f0c17b82f485870afc1618df2867b3ad46f9821305861e7c3e182f507aa3ab219ccf131d3e3c2419ac41d0b29029e2df80a68667042c07f8e1086371a2c3408f14862f275456d82e516190c3e70b8bbb1c290bde1ea8ef885cf0aac8b1863b0e390b6616282278662089a156c63923e90a763468103057a1fc417b8f7922e109ce030827305150a663e48f9c851700f409591ba8503211c2b186850cd108ee1e282df05d908864ef8b3b05d22d92101c4851e95054e03a815283674a7458841a5834a2b5417889c6834b0ba417389cc832718ec98e418b8796068a0b9c9fb00f627920acc159234e035406d8a2282b3277c5b080d91675054e03b8ba48277035406b8ad6818b031457d83a5162103d64e680d7160d03161cc838b1605030626a83730316154a05ac0b503b902862788c348117476c9be40738c9e194c627402387660d2c2bc8556801339fc1648e5e800f008c050808b000e00241b2818700e603043a287471782252c4a48b4918ba4efc14c8424814301cc060819281170f1406080730046407c4614023800e1d1c0398c19000e1d1c3a28009004603141bf818700e603049dc842518ba0e1c0b7852f06ca2f04630894b129242ec35a902101160f5c16e82e503ae1324507408b8d9a1f943f487cd10520cfc37b83350be60eaa011c0070e8e080a004c355000e1cec0b986290012008c0b9823b00e6001c0a9813b02f6022c156833d01e9024e7658eff058a3ae2011c009044205cc03980a10476024c01181590349024e09d809300e6022c1878c19078a497c36483bb055a01cc9268007036605c479287950f9e0cfc10e8949088e184410c8280847701cc50740a180e6001c507823b24a20694050423b878a01cc92680070366022c1dd830917224e4c76c415997820b9c62e4009800e022c03983c501ee07ec11081a90012318438786e50e8a494c398864b070a056420987930f12180c5e08949129630a462e82e505b20a6438c8f4305164c6462a86b501e231342b484e31bce23f428783a682b3035406b8bf6801301cc1108c610352001c03981b30666022c07b813b166e00245e682e502b100260398333034a0024217422180e62d24045c0070e76022a0d8cd9301f237f20a9c74518b9050e11587e30ca9022e1aa808a82433f04841408b8116407c0b940bf9de20c6c738408b8276022c003874500e6318462e81e1000e1d1405f800700e606cc9d48e5302860c247318bc1266e0af415f8e5d1bc2358473b40bf81260482045c13b02e6022c0398c188117001c3a2807318ba00260398bc100e6080c00482e5141d00260398a0f000e0d6c1c786cd00e60ccc1eb87e50f9a02fc3f488290fce180c3c4880701160c0c0d889471292252c62a931921761a942b486b5189a0e9c6db86f709c603640a985f30b6e1a7c11d80088363001c1ad807306660f5c3f488290e1e1b348a290bb0d6a1af44a4831923fa1a7c62185f30a561bda045c0730fce1e24003835b071e1b343f287cd017e1fa441486030116251c5c8833518aa4c6485d83390ad21ad418b83a72232138c37b85b70011022e3f4882900e6001c85d86b51292252c5c881b12232022c621420380e630a20d9c35b183105ce0398c60817f088405f413b800e1d1c0398a7882430c240679278817f05cc19f4073800e1d14003873b017e0304039813b22da109409081c1078a29fc53d83411fee142407a413b800e1cec0038745027505ae2cb81fe827701cc0d481c1078a05ac09d870f089e0a7437281b313fe1254256820324b628c214ec07303820f1422780bf141a001c29084d50ae206cc60d86cd1e4a05c43ca875f040706542568a2d081628c20b5c16b02761c3c7f0807303820f1422784951f7e0e142628073017e03040f792f10ad206a45e18c2b14f6035491183db0a7a05ec3cb815103461ddc6a841b3a67e01ca0d2c00706b6080a0b5c07303822cdc039800703820f1422781a9017e030426281ef18564c040ca8a7b0a7a0f4a09dc07303820f1463284c5089d01ce0628072812b0b945c14073800e02540398745169501ce9c58072812b01cc05f83c509a23e842c085070a120254089c0f524bd02560398fa1169d01ce039811302760254003413b9fde044e0b5811303560dfc05f80c103661092089c16b0226) (q (ReplayFast.packedGroup 6 0x37e227dc2d105963a8a27cce0f1d660b1c76344f79d123a141638dec848f091c237428f9b5236ac1478da682b73a7474f8e9b1b12056c74b44e989d23a6c6c482671d1d13a6274825b04ba369a277cb7d170a1d045c044e99dea097c6cd42518aaa156487291a3234a018404f817b087e40b2123c251048e3a3a272c6e9115908b61168dc0899b040c004c4570246002225fc4bf0999136e6de82531c99136626d84d9048e3a7c1698e9489b73c4c1698efe89b313641698e9f04a6374a26cce9504a6372a268c5d50979133611682df08fe094e2eb85b90bfa44d48bb420f84a6083a25fc2df048e11fe78982d51c25094e23f824704a63622111cf151e223a747668da91d7616e411144bd8b72097c8e48378896b363c1fd8d728927363c6d582cf1ae511fe74d8da7048a3ae2004c0091ca9115e23f84571d7a0b14767447f9d8e3c0c1648eb288df3ae4742825d1d59115e16982cd1d4510ae3158641051e16fc74d42df9d3e0b546f6422d9ba60b546dd40e187a2179c8d28e151b52014c237810101c107fe75b8d8b020237ca081c1031d7a3a8c1678df28207040c11682c91c2d040e76782d51bf102de05b81030e3a0b7c38781fe86671c4488591cc85bf040c23f80b702063eb438e855d0d2a3db4024421784b6090c6c991a51d4d040e80d821702063b9c16f8ee50d062bba16fc2df042f10ac05b821704520ab210bc2170e421b0433986eb02063b9c05b8619055a3b943538333055e18e424984588857085c05b865d0cb248a4330803911b90cce11f85b3053e3b04795884d02c618042fe84190bae429c7538ee104d610746c94289a3b212d401c8f76842f040c77380b7042e0ccc80d828923621a0c3448ee51dc61784215936b0e0e115a248d01b1995115e13693ae87731a0c77241b18362371210bd01b0666085c0818d571ab602dc14487210196274c1dc8dc5055e18e422b86a7095e19c42f485eb1e8e0f2c14a8d61216a00540068dfd09d203e428c8d931cca065c04e4457816e18e439085cf2452178422b43b98e42173c065867302063b9c91480b7053e1ffc760862d07723b9435385b3095e414422e85ed0c863b849d7884d25963d947ce8d9287731c842e785e120a10cce15680b6842f406c19941038772085c081847f898a1a9a10bc2170773040c2138aee842f040c1dc84172156085a21dd18f1589105e23b8720842f1c8410b86c1077202dc21d841708a90ee69148721042e02dc18a81030772032c8fc90e3089a1ffc23f8524877348a43908217016e0c5408183b908da42ac23fc4910bda197c249847f055d124e39086c1082f105c1e5c2ad01760a7c1e54491a4521c84245c6bf20a111b656c8adf0e822b5210bd01b042d0b9689c814708ed085e19980cb13a60a2410b82e105c9085e39080b7042e173c156421785120ccc0658103016e085c157846d0bda197c23fc3ab25960a12236c7ff085f48a482842178666032c4e980b7055a11b42d085e90bd618e4390871d0ab2155414a842f042e005436383e107d211cc0fb809d03a20162239c19d032e1462236c0b70c72040c3538459895e19c222bc71d1e7a008414a4333a3720ccc3a3874116650cce595873b1659040e80d810305bf0a8c05b4103820602dc2f0869506660b7c43780130556115c40c84548027178446f9311055e004c22a4457819602dc15584550773232c468874111b50b7e065910b0bc218947d683b920360b9416f91b88667406c19943b995ba2b543a38ad88667186408180cb221602dc2f0845705560abc103826d07723edc38e833308863cf21dcd1b9118e0ccc1dc4457816e1a54081845704f20a7c45444578206033c1594103a036040a217cd61053e0dfa081c0b702060a8e2f084d90cd1040e1519161221602dc2f08721020610bc21d847708ab082c31c88dc887722f443f82e1088510be3128fad13a60b94170828995ba0a2456f42e5959646645664103a21602dc2f0810304160b9443f905082070a8c05b869522161784155820704da09e41f083e90206074c18bc75720a10b9634a82ad04f20a7c08442a3816e1a5417286192036442c390842f05463db438e87110d8d0a8e15191b8834b069418b42e588762b0417282df13890b5e97a82d6889b1b7c7ff81f6855b0ab41554333853e045c1d5410986660422081c3ab0206271a21dcad5158a0b844e6442f93ae276439d89cc85db0a141f08a6707d108ee46391ae83ff06543368597095a3db40ff4095812a08ec17682e1144d02564f78095173d10b634586931e1910ae2e585ba884f1a2c3488f10882f14fc746440982b2378a1dfc5790ee90d1e33080390cba19642bb83191f5e3d8c26d834687570adc6fc82b51be50ade15b88a48667042c0828dcc82070ccc6d281031ae5098e1318de2867f084c9468f06816f0b9c10383bf1dce3ba433b80b7067e12ec1d38b1d0e421c742e7870f0e263cf459887270ca63b7c1d5853b1eee08a430587048757065458a8341165e07c49c688730756292219fc0b7077e3b9c774862b0cee0b9c103833f0dd6235439086bf0d761c7411487131e7a08fc84585d31dca16cc041433f816e0efc7738ee90cee2cbc19f8b28880b260c4d787411341100625783d7807241421eac5db0c56117414f8ee11d8216f4164864310921d64231829107f6) (ReplayFast.packedGroup 6 0xc475d8ea70d16000419982d2800308a400c8241000200c434a8eb7016e001c6c58ebb1d4e1a2c0858013063508a600c82410062362c75380010d2a3adc085822886373a9c75d840f1d0908a62f08695245210344418062800300c400c82410d4608a475e8ebb1d4e0acc742845d000100c6120801900620c6c199c3230bc248a439086bb0d7e105c31c83bf08a90c8e1248b9286370064018831b00260ab218dc22900321a8c2648019048200c41919229016e001c199831a8647364c745922906950c6e306860512124142018c241003200c416982490bc24522124c31b04923b9a169c62709e500c6018824108190afe79d84e4806300c414ec5e10032092e9148432806300c416984070b96090400c9229016e001c351829d04960f841f482bf095e4be215fc35b05862792125c90909ca27a420a860f04950a7646f840680630b4c20386730482006405b80071b52366c15f86950062237c08489e9071e0a741f083e90cc24be46b942bf9b5236ac15f85db0c560bd426787c106520cc44128da10caa1c8c29242d385a6006420383230d2a237c45482ae8647006494442d38032364c203824105a61a5446f82a285a73b5c02a8ee70ce63ba4351862b05a63b7c19183e907aa371425792f91bfa03e416a838f0e46050a1eac67309820f52219d10b08631ffc82842d38c561c9c1698142881b032c191433387d20f8491480b7000e0cca203c0190482101c19183e1081a0fa2207c02d1f91103600c8241064648a405b800701960cce88586730e3a1ffc82888e70666174c97c82c305ea1f143d6822b260601546b9440785560acc6c98ee71d1619cc0598bb50c5619bc774434b9dce19cc38e87ff06662eec7744323a036139212ac6f90df610c41a542498cee3ba2121c0a3033a0c8a120c229003209047538e8504aa3ab2120c0190482092474542418486090476b402b80aa00aa1dfd1d512250bbe02080d0852b1b64906859a81a344e4390401984521c841df82ef01a20064158820b060a1c748f0871320de0a54006840d22ba154c34386c11eee101c21984350e09103621b932e87fb3aec3448eb6877f006415142ef860e034611480d0848f0bbc0038b9e83ab040c236939f000e2fac39e8be4826f39e43448e7c81a300640ea8247026e406c06842ef958a177456341378e3a157409b8464848f075418940438e3a15742328467086e010c122809e83ab075414b901b11720064151869b048d0a8e6d8871c851737046c581071d6d08ee5148a2b0e7228920eac01902eb08a4158415b808244e200cc29b019e006202fccc7000e2ca200cc2a3007a05d4152805f240e0064058863d259648d408a91810e3a10348b084ab207615048a681d50ab21c4c1df85e30cd100660ba805f00321a1c00783dd1b2208ea00cc17522c20a8c0ba82a500be0bbc1fe84f91786091c428857702b6006414543fd8e421afc0ba805f10a20a8c15283bf081e040c0ad892307f9103e8de856e87fb040c493815a85df0bbc27c83550a42165c2dd824685df0efc2dc910b06aa16ec08142a380be0a940ba82ef22c2154c34382a31726157c9b58516854705d4390805f054a45842a986870d7e1aec1fe82a30abd0ff648889130a1e473438e42efa2c2154c00783dd047713e45c28b830e7a2e020bac05f0625056e39086f90d7e00f438e90510ab21554304834a81a310ec0038b9f173a1cf45d1405f85360a9418483072036017c0ad86990d2e1c8435f80c901a21c741fe87ff0aba1c4c29f823b05de05d48288247115d08ee29f936d102a103a0adc05f0d2e091c2724063a0a21c748ae913280bf0c1c184823b0b8a1a6c8ce84c10e421afc3608673214e056c01e809f01461ffc38e801900be018c2a185590e2623b22e2c23b0d3a185c1fe423ba03608ea20acf3b2216407211dc4cd04750ff638e87210d821574853845e80d701ac1fe4245882a134a09bc137026a09122dcc577040a154a290c5210b2516de2f6804b0471166e382853f014516562ca85448b27164c78886771e25148628a82050a4116569b386831d9a0b1c70a45938cf61a0c78a45918bda34ac8d68239076a1b9403687310aba18d48ac458b825200f491245778aee1a2474e8ebb04863bda2bbd3571de5157e00783dd05fe157c39a86c3170115be2f0866d0cd2165c31b90531f09143e17f800f0a1e2e0a2afc4570a42157a122ce551b060914726455f87ba003a1dfc3dd048e003a1d8c3bf0761155e4cf89810e8226b22a9c55327663ab22a9c553048a4d6474745539b12090c6cd45218a4219dc74e8ebb048a36a2290cebd1d3e09146d545178a2e3c343418f0a8a2f1a243478f108a2b145478786771e19145633f86891e2905d62d285e917a2017c0ba809a8a2311448bc450f87ba115a27dcd95270511be6c782c51b41091e23782471dea090c74d44e19e2a3aec1698f00896b1bd49ce417394b605cc4db428f909221342318f6904460a3c7448ecb04be084a147c28f06f23a7c1fd8dec851f3c4c1fd8e12844712d46d5420f80ce13820adc20f02b6088c7838f091776368a111c20f042617143d38759051e13ec788841d044513ee2158f2b1d9d13e627d84f88a1b235c75640fd9e223a6c07e8dce8a1716cc2dc8e9c8a03001468a82c71a6913f66b982c71b1d13ee27d8df3058a))) (q (q (ReplayFast.packedGroup 6 0x40c70a82ff047e3b3478885d71ebe1eac3fa81d504ea36a47ce8f0708ba145c78681010409075611f8ecd1e22175c7af87ab0f3e0b1c74e82d30a2e11741098f068207000417f82a5020500366d386830019040e06f8005000208fc08186830bae16cc16984f70a1a1bd42fe88410f3e0842081c23f1d96384c1928e9a81bf0c0c00040b9824639ea057c2811b41007e16a939a801b369c6c78d73053a366a002c00106020014000827b015e0034181801f053602e408183fd0516081205cc01f015e0004002800d06060a6c75d80b9077d007e0008005015e003418182771d0a09ec6c58ebb047e3a8c31680df003e0ff45da40df8002001475d80af0606090405cc6771d7902be17f8000801b000413d80051b1637cc0298ebb04ee02bc05c829b1b82003407c82048173000400280af04161a6c34b8607066e018a057c27b1b1637cc02982771d0a00b469a8ebb047e3a8c94880af06061e743d284630ec60fec8d98ebd09f2178406f80b907f9037e6c58df300a634d410281ff0173090c72a4005800209ec13b80051b5202e41588dd106060bfc18080df1ac20004002827b1b5209dc05c82b11ba20c0c17f830101be082c73e812309c2110c1dc84c281bf082c02a823f1c2a03e40ea85e11e9611ac73e80f9015207f40fd81870382037c44041d5840a38541468f1505aa130c0ea860b0c26198a0eac9fd0e7a280a05cc00104f600146d4805504ee3a740168ef7047e0c0c17f830105363b3405c8e1503aa089c786845d003e162478a879d0bb60b2494742279cfa048c78083cd058a27e42548be483ab0014000827706060bfc14d8ecd01723854071c2d3058a3c040918e7c81733a7411f832480fb04b473e4005800209ec13b823f06060bfc180807d0d1219dc00282b10172015400680e302063a7c0818ef906020bfc11f92930f461f5c73f812303fa1614781818719960f3419886eb06d9040e2f0820281c709dc1588d610a2900361588677000208fc071810303fa07ec0c381c1001a3a7c6f68dbf0bc23d2c05480f9110211ac06fc0df0eda1d82006c177030e082c33b8001047e00b4949840d0f4a1d8c040841909a607542f08707090600320ead2e101f2385a081c2df1c9a4a4c3d2876b005a378c9828dbc81c71a2411f838f1d32103409b818703f902e66808d031b1235bc6d28dab26a217843838f4b09021e74101846b0eda35cc02b80a91b0607ec0e080e30cde0b4405c8da10e56158a002c07d0cee1a24000830105fe0c0c13d8277047e0a6c002810300aa075400f8e9f1df24a4c73f879d0246174422b82271e05007e18085e1003d075602a868904ee08fc7648ef31d324a4c3ce85d1026e048c16c8efc820736246d28dab08ba12146d1803b8076134a002c689000208fc1168055020617841ea845d03aa07f40fd817703be00146968e971bda3a24017836b0ec2090a002c055005a4a4c3ce87a50ec6090c68a836b0009077e90381de881b00b48e0929283ab08fc72f8de303aa3932203c9f9000e271a1eacec91c223a640eac36b0f3a4a4a081c10303aa424c261422d9b1235cc6c78da506d611743ce82131b4501f6000830105fe0c0c13d827700fa0ac41168d61077f09dc17f82b104160ccc0918585199610141dcc60b0c264142199c23f1cfe36f4726862b0bbd0c3e9a887a70eb216fc324422d840a0ac410582d3000208fc199838f045a17843838f4b09060b7c0fe81fb02ee003690e866f001a0084149885285bf36f407c8de2845b0b7c11680f9061d0e3e1c78dcd01f238421c7c107020236ea199c2d31ae60b541688dab1b42178438382938e561c7203ec00105fe0c0c14d807d05260cca00fc4850072134c00f861520a10a4e069829b06060bfc169830104ee0b7411f838f024607ec05f83ab1d123b1c2df929306621e9c149875922e10eae162862d176a3a5205fd259058a02fa1c7c23f06b7393472f862d17690cce169827b05df11bc140c1231b0501f6000830305fe0c0414d82410bc20b4c13d8277047e13dc27c850100fa13f402a802d25261e943b182ef048745fc0fe81fb030e073c040841909a61204241828080fb16fc17f82d304f609dc11f8243005a4a4c3d287a70ec61d6403e8e11058e3b2203ec05505fe0b4c180823f05de07f40c3807d0102040429c862d1bf10bbe3f78de285a72b6c0038be6848736246b98d8f0b7e18b41b58488848313349cf420593aa001c513403181fe34ba00cc6790235000600c8241048600041918b9280030004121824100320cca000c2430002090400c8205064600c2102c20505a60a56216855b1dcd090e000801906b61a9c1d5838f06b6090c000829500320d6c121800105de1a7c35382ab0c721b5425780a30ce21b6c69443ab80320d6c34f8243048248a405b8007121222e432c865d11b90e661d593ae86b7090c00c835a871f04cc7da435b8c0a092a121c01904861a7c000872102b60ab21a5cee71d4e3b9476b8dfd1d820a762d984b484870a7400080190d46110420a800100321a8c220824109ca2fe488580cb056600f438e8399233a156412183e88647109c1dc8ee684530eac72f834b1d8d000600c80010e4208a4191434ba27e4be2191c019055a000218dc6f5097908a62a484168003000412080190d3e0c8a018c241203613ca000c2410032) (ReplayFast.packedGroup 6 0x14142860b04fa172c023920107c20fa405b8007245208fc14f80c9007600c40e981f703b2089c30e823f005e134c0228485022900be0e981f70a86187411f802f00d248f48bf875711360ec485786f90c7e426a018c39900623b9c76081bb1bf900c602a82f50f8a1f0c3d6882b0456163c8b88030801b023400280b7000e000411f800d01c60c8c04483e9024e0a7c10040e3801a024e002800104f20b9a006c0cf001900c676680311c2900360028001050a024c0029229000200342e5829f01c6040c07782488207000411f8005016e001c0468093001a0fa41f0829f01c611742e592290076011408d810301df17847aa84ab07ad01167738ec101de06ec0228dfc81ff1a2c7668da91c2a03fc1b58f8281c7001414a8001001a024c05b8007047e00ec07185e11eaa44441ff91330e39089e1f7905081c70a54071811b1e1e042c108d01b04c9038e7738ec11dd218b42ed82c905221d64322402f80aa038c160811b03ee3c547848f0f030e00bc1b4841b0ec9080606482ed000507be15686a283ab00140008033050906ee316836b1efe21248b841158236040e78a8f091d9e16f415a862d1f0103be7738ee11d823ba42de862d0592462c442864281c73b9c7718ee11d8216f41b4862d0f9102e662f836114f1023600280b70002023405c82b301c609e419180fc81c7023405c8491000a0abc914800101c6092419186390bc2184c07740e3811a124400280b724520004142800713060ee205cc0052452000405c80e30206092419182790c16184c155863923aa16b422a4103800a02dc04680fd800e30e2077d1d50b5a2372071c0cf0172023400280b7000e0004071824906460a5430e84d30aea120c242827d008e03bc00481fd03f6150c0bb80fd03b2146207ec6f90e4103be512901b25d1038e05c80bd011a001405b8001040a0a1402f8567000e1874658831d105e1e240de81ab191102e6248808d811a024c26482a2814b02e478a408d800a024c15982af0ce648a405b8001047e02fc353869f092a18e4046805d014a41cc35a85cf095e00e47bb8705213e14d40fe8e6501f2038c07d8de281c7001c51289bd141a055484140a58d3e0abc353805d0c9619cc05b8007098212bc07180ef01f203ec7098e090dea332465980a5197503e66e78dd11b7645442d9828681df28945148739203628aa071cee71dae3b946fe85b30dea015c514939b01b232ea046c005017e023206fc007141102fe000800501261844303922908020a8a049c0cf012502e686e822a812719cc00280b7000e000411f803301120a7c0498003009b44fc965400387320d2c17a87c50f821eb4231804d06d6385470991b30bae000c115404d9d9601346fc40938d4e19cc05b80070076117404980b905760ad411440b980aa0bd43e287c30f5a20ac100822b22e23c42049cee71d823b9477085b30c5a0a62048c005011b0a140004089800a09fc000408386e21cba01dcd931b52363c15a82f50f8a1f043e187ad08c620ac8d9800322e208aa019c0010c0e0014125400d8002001413e400984c63992002c00105fe000418080050012151406f8eb90e423ab472a86f503fa02fc69486d90db610142ab848a80130004180800105fe002406f8005000200342c98d610b260a5c14d823f007600cc7888dd11c2a3a74285805705a245dc780879d0ba240e41948293077900ce14b829b047e1a0c7098dcf1d3602a49a880330f4a1dac04180c28077164c22184c308aa174c01d8f111ba2385474e850b00ae44bc8bb403b8d06384c6e78e9b00ae44bc9a8400d8012037c0028001047e003414b803b1e22374474e825320364c9a01dc00901be00ec14b82d3001a0014000823f011202e40918d610b0a4c9c26c4089852e08fc6e7830f1d3500ee00680df001200140008297011a081416982970106082c11f8093017207f40fd81970112024401d8853004219ba01dc03b0526332a01dcd290db600ea05fc341000e333205cc4db0dea39c2049c4bf0dea06ea046c2830001020e11f8d631aca384c6e7847f01fa39ec07c82d11e1607f40fd8da71dfe02640bb819d09a6120c28c85e900771cb4383400d8536002606f8005001a002428b80bf0b25002600082ff001a037c05c80df040a0034000803b056209d4002823f05a6002404985d705de020c091808d017f406c9b5408d811a0b146e181071d91023677e81071b95020e2d98e711cbe1bd43168082801b000417f800100760ac413a8005011a16540068dd11c2a02fc6d4400d856209d4341800d1c26373c05fc0f9080d0236000803b056209d406f8205011a374470a80f91b51023606f8205000200ec1588275000a08fc00682d326ce14342eb85b30dea17f4420882b011a3cac6fc408d81f20b1c6e1403b80020bfc08182a501be0014000823f011a3a7405c85170b261174242803b1e0d02e60718ecc811b000400280df020602e405880d3017a0b74341820505a6017c05f849508ba043c3bb88331abe002424284d301de023429f853303de0d0205fc68305a60a94285823f017e07541ad812307563a247649293226a0e3205fc68305a6034c16e823f022a1a0c2eb80bf0dea07fe2fe8841105619220eac2ef05a502e6152823f1d3602e428b859308ba121401d8f0481730b4c049c0b90125040e06f80050002)) (q (ReplayFast.packedGroup 6 0x1a2c00c86eb003e007475c828500420abc6e0811d1be600a48cd402184fe0a141f48ea70d1608fc010401d803e001400c800107c20e141f480031d763a9c34580b7000e08fc30c861d003a02f401582791b1600cc069811703a60a7c751862d0076042c75b845d09a63ad424285bd21f23af201dca3513c2159c0d490f5082500ce11f804c805700040028003003e007400c861d07c20fa475686eb1d763a9c34580b7000e08fc155827d007a0474093804500ca0bd40fb87c5030e1f541b7401f80321bac0018ebb000a3a9c34580b7000e000411f802b055e370400f8eb90052298c8cd82fd1d6e37cc0828d8b1caa01740af80a71d7900a62d980288057000c75d80051d4e1a2c05b80fd0066007c0018ebb000a3a9c34580b7000e000411f86a7025600ac04440338122007e0008005016e006430c80031d763a9c34580071306184c305842e8033000c75d80051d4e1a2c05b8007000208fc00c801f055e370400e8eb90b6600cc756811d0dea37cc8cd80298f8a1f0c0b1882b005100ce0018001000a007c142801d9d763a9c6e082b30d1602dc003823f04f2362c082801c803f00640018ebb000a3a9c34580b7000e000411f801f006601541f48021824e0a7c01d802080ab0224019c093003f000c6c5801f00323aec0028ea70d1602dc0038001047e09f41f483e10066045c026c29f004100ce75d8ea70d160a7c75180210c5a074c108810b1d6e117475a85bd0c861d643e382f505723ee475e401f8032000c75d80051d4e1a2c05b8007000208fc0ea801f0d4e04ac13f802b853e0134010cea71d4637cc1cc90f70a25007e0018ebb000a3a9c3458001047e09e41558e85023a07bc6f9845d0d2a0cf41394019800a000c75380b7000e000400c801f055e0acc6e0849104f23ae4353869f1d5a017437a8df301f61324514401f892202f400c807100063aec0028ea70d1602dc0038001047e00cc75c86a70b6612540958089053e3ab475186f50c5a28a46648e5503fa0264659831d10721de408682b71f010066002800100320a1200ec2fd0f8620ac017401980661242001c0050006023400c80a5003900660028003055e00646b08001000a48a400e801f011a0fa41428019024a184c305833720a1006600f8001011a0014142860b24020f8400e80f700060abc05b823f0042092400c802a8043182c337802108a900660038018805704e41c280f7055e35646aa8ee71b263b5c6e28dfd00563ba42588f4a805702a402a82d522fa18ac3d7865702861d8c3b784750e4a00ac44080dd0a5a06240799122803f00740028003011a007c052c3e9013b04cc151401f800a000400f828480af064c38e401f800a0234001801d07d2007c09282a2805f19142c68648803f007c0028003000200741578139013a0924000800500060abc00e801f0272027407b80b7000e08fc017801985860bec3e287ad0032015c0f280a4805f3b9c6c98dfd005e3ba204ec5e11eaa12dc7a5402f80aa08fc16a862b02861c8c1aa401f811a032c00e40199c2a35cc00c8e16803b001400182b3055e0234000801f07d20f8400e867304920c8c14a85e10c7209e41018669001a0ed41db81f70b9200bc3458ef71c2a3bbc15e832d13ed00be76b8ed5065a281200ec08d000a000400f83e900060acc1579229047e00bc0208279023a1134112801d0b9e03e404e8c1b016203ec704832d0d5e3812058c001000a48a40468003055e007c01782b3008209e41f0811d003a08942e7809d07d22244058806503ee0ebc694406590e6019416140b180020014914808d00060abc00f802f0566010413c83e1023a007411285cf013a22441f491d901321b6c0fb8455058621ca04ec3e907c20b5c353869f0c720a2403281f7033a3a3422c406583c6012c04e402f811a0014000801f07c20fa4001922924020a143058613005e074c0759050805f48a4006889120a1007e002800305660abc914801f04920c8c2f086390b9647542d69050803f001400182af011a007c08e80b0803f02fc01780050006000411f8211003a019407c401d847e3b9c76b8ee51bfa007437a85b300ae007c77440bf805e00143538003055e1a7c159808d016201041f484af0072130491487210e3a0f2c3628f3d0cde15642aa85eb0bd20054239809c803b0abc11f8ee71dae3b946fe85d70dea16cc02b85fd107e174481c8329065a3b54337801d064102c6017809080cb03ec7098e151c12175c37a85b303fd00be002800305660abc046800104f20fa41f080bf0422003497c806503a607dc910802f021212ac7aa80698b3e4c72017c57505660fa42e582791aae364c6e281071dc612ac92185370336021483b8cf7119d00361bf81b080070234002800107d200bc093800d04f2000c01dc0b105d9000e0028001005e003413c8323053e02dc003823f00050036002800d00630ab4124400d800a0004006827f0c26182c9148227005e02340028001001a0fa409382ab023a0f8437580b7000e08fc018803b008b0ab4161403b90e60bd40fb87c5030e3da43ea833f06de3a3a018c23f1d1637f477082130f3a17448be82ad1dd100be0468005000200341f480b7000e08fc900827d050a18740178249052a117409784d3053e12141cc80ff1dce3b046fe8ee10c5a0dac2de8486805f033c0068001011a) (ReplayFast.packedGroup 6 0x48f200ac2611dca3b5c1338d928013000c00082ab0012007401380030492001400083e9003e2e4c22691a30029009e9528836803f0d54279826505c20964745401d800208242f393350039005612b8e8b1b26097c7724009800a000c12480b7000e260c5cf82ab01660004104800909d2392419d8061007a40940cb915303f6009c0ce84dd1ff649240ab8fff072900260018249000a02dc0038b9f0002179c04a8e8b042e3b5a002c0050196000400a85ed0412011400482190861006e00d821520a1002600180090d4e000400a85ed047212bc00d8237000a0824915801e80130114000826d0b96005434a85ed000a000c10483e1235a0ecc18b40058006001435384c9001100a66c98dfd1dae3b8477286f51089002600a80290cc2000c00085ed016e001c0048d61005a0604025823c801300540148661007200cc00180050d4e00042f680b7000e082415582af04d6225401682150982116c7b18447068e140c0e7800901bd00a60148003000a42aa014c0030002005401d8d61006617b405b8007008a09ac14f800d111a00a2022c0150087000c156403b8002000c00a82ab0bda082439085cf086100ce0018001002a16dc20b402d83f61022014c4550475007e0448670802b000c002869e800700040018015003e17b480d8706802b00541808028805708248284029802a0bfc000801504e2164c0018297053600a41998e7c8053007c000801504e21c840fe901b19961b0402a8791215d007e18180158002000c2db80148033179c8cf806d00d500560158001000616dc1848307002a3c54339800100060a5c74e80191e221a742ea80451b5200a403091a50c6217c42f7801e802b000400185b7002a00ae00c859300560c14123800305360a5c2748135054500ae0008003005a164c001831300760a6c14b804309d100862f39148802b000400185b7004200a4001803325fa0054015403380e2000c1838019052e13a445c402d80d23dea010c003053600643398001052e00b48d28020805b0c24001801900521a74000859f0be217bc119802d003f051c04f809b087e007a016c003053600643398297004335bc6c48dab005a00843d3402d8006006414b84e926a100a600088370007000400182b104d205d200fc17b00b9000e001807d000600041528e9d003e08fc138826f05fe3c4477b8da906f21bd401687a50f4e1d8c41380290066225470a804d083a1174783404d80a602040c381fd1cf900ce78885171e1a107c30040299e223c542c984d0803f000c1528e9d1d9a00040198029096636a4189801f00be3c4422e825f066a3c1a014c0031d9a00cc1528e9d00323c442c9804d005200ea019c2a51d3a000401986970bda12cc34c8d2b1e2208e46d48f0d1c2a01441bc802d04be107c08091be80670c1c33982a51d3a359c6b480011e2a00cc788869d0baa01146d490e50b1646948d1817b087e1d32022c25f097a1bac27282bf0dca4ea2019c69b01c23c32014c25d1ded000e0008029060e0114001830b0262017a001c2a500020114259800300520c1c17f8d2b235a017c22e80330d063b2c6d38e1309d2003c34383dd1ffe419477f82cb02e500ce00082ff235a12cc01984e90d0e3ffc83286b080bf17b411c85910a2219b2022c2a5000200a417f804521ca162c8d291a30a8205ec2f885ef00bb2f4438e40458052000c183859309d200ee17f8b928053000c0008029096600ec022831300c608fc1348067112a06fc91e851700be081402e835b03fa015480f8cca808b04c409685170602091c15280451b05018e01d8001005212cc2f68003062608fc134806300ca1a0c6b18e9b1d96369c709802d252618b4029879d0f4a118c3b191851dfe090c73d4065800217b4104901b080a165c8284063800217b4104851700be081402e806300ca07ec0c0823d0036144433580898b324142032cde3020239e2031c6690cda332c31b8d95091901766c78d891b4e36946cd862d0b7e1bd425286430ff2180201dc30300521a6400085ed041208e400d8062806712cc6c78d890c5a16fc321884d1ed213a49464029800600042c98029009a09a4137803302324e7c01d805d1cf639fc7268e710baa0c6a02ec06703fa048c02a8f93199501567ff86e1047900ee6c7803b1b5500ce0018029009a0c040018029000201341378269047e164c102939f0926015422e8033067101560198e1702023c3a026c04d02520c4a026c593048e0c4c08c812d273e0a942498045878e39ea014c30300061a740008029095e083a01dc2cd015d00a6001869d026200041528029007a094438e40298d3a164c80d80288057000411a82390dce3cea014c02908ba130401580331e263b3c78485b30c5a0a3c32140338c5600ec1678e13006637b201dce891d9600ce12f8bb48057101c277846d00f2001c5ef4029844636ac3dd80218eb210aa001c0010006006400fc27107a21a5c8d68fb30b2e19b479a8f84803b0a345bf4003800209c42f391a5000209c40018673062604c40968136800700041388003003a006434b8246803b0064152800104e21a5c189812d1c9a096c738401980020f4414685e704122dfa002c0010bce08242194003800209c40018697062604b46c14003854a36242df8d8f00020f447b082228003000411f8005016e001c0018ebb1d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x10940678db10e321ad43ad885703562d6200ac01d26b614ec28485071f7607a40f984c71eda033c2348db108ca1c6422985cd0d8e16840338069002a135403140698e762bca033d26d1e76044c33540639f7607a40f98ab502da15c40ca8b0515f64d6c28d80c516224034365870d0f2a1e6c3af887908161ca40318b0680cb109459240638c960e9a02fc77320d24342026ccb50e6e32ca025c73716d100761c1801c80532c745988abb15fe00a460d401d803a012c0268a710a76452c7ba819506fa1c3c9c487190d6a282402f8c311872018c0d58857196e01545f14063990a01545e9405f961a2c1c5828ad500ab0ba43288fe8809b001c52080071392001c00e804b0db214ec2c08fa303ea15fc8a58f75032a0df479d864b034a2b9c0268fe915fa01a457b404d800e2b4c0348ad0809700740268a711eea001c025404d809a001c02a8a0880af001c6184055803a14ec02680552296015c02f80071865017e03b852d000e30f4326876700bb03645dc405780ae013202acf7501f9013600e804d139a065458280770a5a14ec8a58b071eea2c340d9876701b22b52026c01d009a1cfc579404d9eea2bba025ca4d0e7e2922015c73f13b100761c18195009a00741d384ad2296161c7b6889f0a0a141c21c81d31b1a05aa00ec04d032a0074003802b089e07d424a8fa30a0e012c4de8a9115262a2c5468a5100ba102c0d4870f244d012e00e8007005607d48218015032a0554025801d000e00ac0fa9043002a3e8c28d804d032a0df407e8055250e04fc1c2864b25e2277c5b08b5f00ee05643b3402b803a001c0158a7080bb001c39b8a94805700740038a09003a00ac0038c3a80570074003804d0056407c02e80fd1866129c00385ab100a1d743bc9121073a2f2202ec01d00af001c0ca8c30805700740158055800e1cdc61e402b809a03f400ec04d032a00745838b05148627345878b0d0056126c2d580770e6e2014588875d203e413457a401d809a018c00e804d032a017c227849503ea015458b800b163e2af403b82f10e7e4e9c2ff8b3280ab0d9402a874507a62c7202ac745162900760268063009a017c02e8f6d092a01340ca8057003a002c58f82f100aa407c57c8add06b205bc9e24055809a015200ec1951eda015c24a8365003a407c3a28b1d183605bc0d293c505a501760268063009a017c026837d00ca019c0058b0105e20174599901f15f201a61ac816f070e4ed2033c077003a407c3a28b1d1646306c2b6840b09aa07343be904c80cb065402b4063949601863a28a4880bf27543a289d680bb1cfc005401d8e8a007202bcb150e8a2c5a02ac00b0e7e2cca029c73b0e8a2cc2026c1951e66131429881f9098a3ccc298819506fa013400a8ae514e2055402988170f1e4f240db81ab017a320c642846907ea286c20580770936108a029c37310c60fd415440518d961bba026c04d000e2bc2026c00720fa131444f8f330a0e065402689b5148a291c24d873b149a407c6c681d3147e4bfc06c8e0c809b001c4e48365000e41f4262889f1e66141c0ca804d1b1a074c5738ae91e6614c4262849b02c2383471b80d90d51013639d800715e5012e5148cb3197610f45b3402b960a290c4e68b0f160e2c340158ab4808f06cc58640458a4605540c7404389421ed2020ca1b000e272a01ec9df000e270a01dcb5f000e2ada019ca21000e273a018d2571e3d00b60d4841303860e1486f401b86fa15a400d402b8bea052a014c1ad279d009e013918918ed009e378918d16a5006e00d8fc48043128495f401d800e1cec598401b8f161e3c3f980c0802b10941af4013802601d403c8a9a802728bc03d89c0801b46942f78061233e01542cd400b999a001c59740098f661dea002c3f107e60392001c00325d2289439f8a3680074ba451a40018002000c0028009005a002c1248323052a09b42e58f85096e237c81882ae8017406c016800d0012001400180b70002004c00a92e5001608fc136822507d207b437586c1010a05843858e3b1c7a38d471f862b0b66175482c867c801700145c9802d0006002c0004015802600b4006800901ee001400180b700020abc00a823f04da09ac11283e903da045c09784fb0d8202140b086470e1600a47198e3d1af211246eb4015805a000c00f82ae802700b40068009000a000c00082090e42173c00992e5002a0fa41f081e7078608bc02b871d051a3cf200ac0050e4200b4279924b00020014010800d0012000c1f4809d0029004e01680050e42173c00680090006000410482af07d2045c1aa8851006617b4828400d800a000c000800d04920c8c00d826d0025006e0018031001b001400180fd016d002680d800300120acc1578005016e0004972824901fa006c13583e907c201fc0068a108037000c002800100120abc972824917260acc005c0d1001601048cf80148013000c0008209001200742f6802700760a7c01583e1076a006c7f6402b800a000c0048001007609b419180b7000e1c842e78983003a17b4015403b80860072013c001003a17b400282090b2e19a42d49050803b009c0018249000a0004016829f07d20f8400e8bc300670bdc2a7402d80060b9a013c003016e001412480fc8013000400485ed000608e400585b701a20aaa009c01307110026004801f808e034200ec06703a6) (ReplayFast.packedGroup 6 0xea035c65f0cb62372031ca7f0e1a127c6af882d10be015c530405da2c20ecc53f873d268e29ea015c06300ba1c3c0038a71005630ec3a186ff187200c460a816f000e24ec38784c90e321ad47fa830903ae30d2015c063000e29c402e870f0ace1b6437f8c151842017c9c48c3500d200ac6198f4301d230e42518f35186100ae24e802b187101a60d58d9d105e1e2431482f880c701740f383b726490176031805d0af601a4461402b927624f4264802b25361ad43f08b8a80d3001c49d893d00cf0c2426480cf1b6223da032c61724c9018e065805d80ba001c61c805d000e018639e8c3c80bf001c0a88155014101760f391fe80af1b4c1d4937e80a746b48e2869e809b194c8a1403b80761c72018d2ff0061012e0049062808f002438e404380124142020c17b031900f6958814880771ffc47340338db63f92016c0d303bd00ae26480c70e3215846d88711019a219481f9041215500a630f8f92804f05dc05a9032804314748c8401d9b6a064200acc3300ba2822008c1ad0395002e003815514e100260ca801522da07c47d8853d1e66452c0058007001200cc1028041144600f4203815900bd0026010800b000e007400a853d22963ec40f88027197604f40058007002a07c429e914b004e32140d58021003a32ec4bd819519563ec45b080110072160424a916d1ffe06642f985c721a605645f0838505d2072487e807100f202f45cd860b0011009e010800b004e1b6401581a90052008401386d9002a14f42c08495005641fc3b880110016001c7d881f1032a0df4641813d01ae001c29e817b17be433c32890d50f2e01c440681a308f605442a383da8057009c00880210016001c00a853d2296160424a8f331f6207c48b68195007604f447286d9007214f40cc817b21a605641108b3b070a19449ca880f0ef21efc08882db00e2087419740278022002c003801d002a3ec40f88195191632cc5b380d700be2fa2008c0210016007400a853d22963ccc7d881f1032a1c3c0038ccd16ca32c465c86d9002100860058007002a07c48b68a090016001c00a853d229607c46198195002a07c47d8853d1e66452c00e800b0042001c01580430352035c023802d004e071c3cb880d272a193461e402d800e066436e8c3d02f6035c0d4864d05d64e5427a880f0ece1e6c038818b0059011e65a890f1905010e00a81f11f62002c0038b448057322c668890f16cd00860038ccf16ca32c465c81a905a6021c83482f28017007400a853d229607c48b68195009600840058b0f139a2c1458386d915f606b4014c70f11f9002e010804b003a005429e914b1e6607c48b681950016273c10289d113ae272c36c81ad0e1e018a005c0210096007400a853d229600e42c084951e663ec40f8819500162c7c57e8b1d162606b41c582f10e1e36441a2813b15ae0eec38c90fd1ffe02f42f987cb039201c4004400b8042012c00e80150a7a452c01c8581092a3ec40f8819501ae002c17880290db241fc021877100e2043c05e870f1b220d1438c87f70f960eec004d2b1202a00248e78f948053035c0ca8b171602017c56e400b8096035c010801d002a14f48a580390b02125479981f1032a002c4698b1515fe1b640d6907f11fa1dc438a871721c24d048458ac88043012c00a853d0b0212548a58f3303e245b40ca8021160a2c1c07a8b11008e102c23e880f0f3615441d68ad48043005429e8f3303e245b4015801503e23ec429e8f33229600740258581092a06541be8029009a0df40ca801503e23ec429e8f332296160424a801d009600a417880c501ae1cfc0108b3311b22c6458187fd0ee2022c20592ef021e2c9c3cb80bd0a3e203491b9395089619ec21083f508cd00a60628b310016234c58a8b1d15fe022c06b81ad0e1a2c8c80b851f0fb600a41bb86dd02c900ae0158204809b1cfc590404b803a005429e914b0072160424a8f331f6207c48b681950ae600f401d8abd156a22dc55d8ab905e2102c02586d90e1e364484983450e320e143258ab107764d7c06c8fff08fa1f2c40780090f7e114c16d814d24f5012e55d873f157d007600a81f122da00740038a09009600740268007002a14f48a581f1186606548b681f10a7a3ccc8a58581092a001c0d4870f00c2035c02b88fd00a61b94634805f1791018e24c840680c308146588cb907923222026c01d000e00547d881f11689012e00e80070dd6005429e914b1e663ec40f8916d032a012c0308737009a28ac65e80d7191a017c5f54061803a00540f8853d1e6603f2025c00700962d9200ec0150a7a160424a914b1e663ec40f8916d032a00744e68ab5160a2c3458380f50e6e2c44387805315ea1b9447e81ad15f5014e205852b0ae205c4366854d20ad007600a853d22963ccc7d881f122da065400e870f0e8a081455d8b15163a014c60d86e511fa06b457f40538a56035c9454043a0fe1dc4021401d802a14f47998052802b00747dd935b03e614ec00a80611496001c5494061802a00747dd81f300c2001c5384061802a00749ad85090a0e3eec0f481f3098e3db4521873b149a044c0304015803a4d6c29d851b1f7607a40f984c71eda0df400a806500c6001c2b4815516ce443442c8f1f070a3efc66883ad17d1018e9ad853b15e1005600e935b0a763eec0f481f3098e3db41be8015000e)) (q (ReplayFast.packedGroup 6 0x761ae801c80fb0b948fa40798db614fc96a4077a19e01160b680450f2900d603a8c6706ce00d2022c781008901a61d487bd1e3900862a18021044a1c045fc9088801f003c1f440658b3208648fa405f8d821c8202ecaed0e7a2bba02dc38324520c54990404da0f205b47ee40418996225a01ec523091d00d65e38c6701aa14bc797403195de44ac578402d81d62142012c5f7172a318c2fc8c46802b00944858025005a0e0c00a886b17f6069a00ac003004a00b400a80f70062458410d40318a86341c36e819902f63fac0d1800d06a23d9c00b832a805b15ec001801501ee07dc2088025a2c2009400a80850ace00b404483831f8214742739083102212a43d8402d804a06a400a80f7010a147400185670af605440168089070600040da80310e7a11e45e18c4f07da311479a8179095648f4814403198ca2f1c25480d507420ba487e402d810a0554333873d14f500968b0800316961cf45a74015802a00948b080cb00f5009601280150196221c44487b90706047a012c015000615ec06581f708210086941815b033d00568b08089010a00546328025005a00540108a7a805b00540018b4a802b0054012ce6b00d9005639e802500da29fc1c18014804b1cf40018b4e802b0c1400a4021874a1c340d5851d09aa159c2b5815520f205b401b87930f2a1e24301881d0f0206e41b980ad031e00d420d80c30ed23d9443185c107f100567e083108007000c00d800b800e3082001c0030036001c49d40038016000c00a870f0042451485d86bd06323cec3718f932036135c2bc87ff010602ec150906708ce073c27590b88043001c00d801500064e2401240158016000c2bd801b005a230c36091691f1e0fbc3dc40038036000c01880210356001c61a80150a3a159c00390bb203620f426086b506fa30cc24f8d5f1e7220bc05e8603209100560038c31063a20bc301882d100e129428e80f70ace001c85d901b0d6a0df42718f3907ea02f47988467186600541cb40218036001c012870f0dfe006c0058177000e150c6c886d900424d549d480f7062630e460a8bb917160ba410f8e511a66074c80c80151bdd00860d580070042159c2bd8caf0afa20bc30187890e1e03dc61a85670af6406c38c837d0d6a06f427180bd26f100c62bd801b1186000c00d800b0ace001c0168031255230d449e8c3d182a147438686d3073e00f461983570f7100f624f857d069e20b2018c003005a006c00381ab0ace15ac61a8c31187a135418e870d105a207c403844b006230cc01d84af03b500c60438bb8805b006c00392cc8007006c00180df012e002a015c543062a3f8a013c30900c9009661c87431875000e00d800700061d0c61c40038006009400d80de804b006c005800709fe30ea001c57b0036332c00580030056150c0f08177210a06840478025077a009a012c02507de016a015c17703c234242bc804123ca00f200dd161003500761cd83628037006c00581e30821006e00d82ff0016078c026401b80f2007407b801b0016078c0bb85790a861f44238803f005a00ac8ad871f006201361c183e880630f64007802f82ba0954390402d8016078c379402b8af246ac2a5923a803b002c03681e323fd006e1d9800b03c605f42768177278607741f382ff1ef5002e2bd802b000e00b40fe8567141229c400d907b184230540d5816f005e30e40268c3b00621d44618800b20360df400e81510e9d002e0038161186a002c711404d800e24ec43b402f800e1d0c2548c3b00d24e2461a401b805a001c61e873d187215ec461893d003614d436084f108063aac7c7888e8037001c0168c3d0e7a30e4538857b1186017c0158a0903fa30840d5870d127615e42b58161186a3464716805d177200bc426816300ee3d14026803b095e006a026cbb9187a1cf461c857b118630cc338849f009a174c30290830b6a38aa03bce2f2546194c6188c33094a12bc714405d8ac2481c38c837d088900b68b0802d00ba00ac2bc85670af601f403b85c300f205bc1c18307268e0fa4390838510e60744029807f0bf61b148af87090e2647d4103808112ba319c2d892390c0e1d4434f8c490bd60e4402c40818e721b4c79186070f1a1a7c24a864b1b3a21b4394407f87061c8435a8307010a44b40aa90831fe647d424f8361040e00ec62840538b864c5c029835d1f9501de015805d005a01f403b807f061a186483987530d6a02140aa8fd3210501fe1c183070e421ad43608477010a082c0aa9083092a129435188550f1a18e449f87b280ef00ac02e802d00fa01fc0408753010a05541c182ff1fb20f840e9885100ee3194254812080ef0e0c0aa816f0ace1cf44a7871d0e421c4c35a86bf1eee3e1c8ec8077188902261f58c2e8103159c0408c6510d22e5a040c5290e7a2e4c2478bc280ff1d5460f407d8ace221c502806d00f60e0c1838cf90e42021435a81550fc2420c4f3849524e900b61d99347005901ee50a8739142500b601680798af64402016c02b00da060c1d9805d0af21b74975934d06a602140b0838307be055436f82dd05fe003418f853f00f23124016834880f31cf46158bc317260e8c03a8d7a80db284439e8a1480c714fc3fd405da2c2017404288a314fe1ce453e873d070633e453d405d805626e402e8a6d22c229bc4518a7f0e7a29ec0318a750706) (ReplayFast.packedGroup 6 0x12c009400d801a019a00cc00d08c1005e006834c802b0c241f2400580020012009c0011872001c5774011959e001c5dc400f986e001c576400d8ffe003446a80070002260a006c5a90b5a16bc2d1859d09764752002c93b000e2302000c00101960014000801323fe079c735800f001a00548658a791692004400980011cd61d4c042830507060c4435a8016802b458400a4005800247fc0f3800f001a2d24008801300364bac0428383000239ac006800f060a29e40aa816107c20e141888d99000a31745e08b910d6a01c4171824f044a229c68f8e312216006200dc00123fe079c007800d16920004182838300260f841c28e6b0022003c0068753010a29e46cc8b9106ba306200bc0cf2132191c15940158706000418291ff07c2079c1e14013801e027a008c035001f4e34000400d800239ac2bd800f002a4584006400f8af600d2006c753221100160229122800300343ff83c500261bac0068673000a1d2c43d87dd0706003c8b0841103c64d2c53c83070022186434f864b245a1c84360808500021afc35a838522be10bc38485ed003a01c4048807f070100160098383001a1c843608411001e02141839229245a074c00284951abe20b442f801b0022186434f806b0dbe4d2c439916122be1c240488ae100ae2ba2008c00d07061c84183807d0b52004c006830707061c8403e859f0d7e10ba007c00f00260e0c00687210d7e10441839229002e00440fb40178026003418383830e421afc8ce854323ca3a3421740118a7600e4437400f80260034183805b0435003600f82ff002600449a591610af20e0c00786dd00460ecc0c1804306a64d3435d86bf001a011c04780ab0e0a005c29f9187006202440018a7918ba2f0461481530c9e0e8c6d7400f803e0bfc008916100260e0c007805f010a011c0188091000629e45e08b91007a3062007c383003e0bfc00885790026078c0bb87d108e2022c0078021007e456c017401f80224584009838307d20f840e988510e421afc21785a500220e0c1f481e30026017c0b083e103a2073c36f916103d6074c39086af029e1afc35a808510a20e142bc871d085e1564384855d0e2601e401991f50c8e4adc282845f267a007c118824500de192c03880310122000c03f8a78803b182c1424011804a07c41c1801300be02147a6853b0ae645840168011003a1b74876824d0e0a1ad435d85f3011e0e141ee809b085e01e404385e706a205a402680410ad2014453d8a61149e0c9c539404d93720c444ed401d802200948b0802d03e20e0c009805f010a14ec1e1809705fe007435a804d14ba279c4218b34809b013404c805314f629b45308069149d014e2b4912900a30554044404d8ad226e40738a04803b08947e6871b2216471404989331146246449b801d11fd010652e8311166900460129161005a07c41c180130a7615cc02086dd21da093438286bb011e0e14460801100f24142020c02522c200b40f88383002614ec1e1809705fe1c8435f80410db601e4382809514822b8c5708acf003a2b0a020c23720a2226446288c9117e007445d402580260e0c020805f03ee021400783e3070a0274012801514f22f046148b4900ea01da020d161005a0e0c0098543006a011c020838300260f0c1f082ff009a017c00a404d98c22d2460c8c5d172201a45e0404780da283a020d2b102f63ffc12680930e3900d68b0803180ba2bca012ca4113922bbc5768ab3159e01d4040401387064c8402881f1008e0c1c17f91610062014c01a804d03d6003c8218583010a058402080a3002605540128d7e809b00d40288047060e458402c8030806b014c1c1932100a2011c18382ff22c200c40f8803503d6003c821858306ce02140b0804102aa17dc71c403580a60144023830705fe458401881f1220e4414889804d035600d45cb405380a207c453e9161008e0c1c02881f12229011e028804b008e014c1c1805107d207ac02cc1f1032a020a023c05100ca011c388871326420e0c02c4065a6421ad4028805307060f841c283e903d607c48b09107220a4454889912310861e6c04288790a6201946328bc30d961c34394914b00e501961c181f1222a0fa40f59113220e1cdc5e381950119014e1c180512642014c02387130e2201668fa881b221d014e8b0803080a30144183809e80a30294050800318be0e0c8b080a50142000c63083e903c629e450783e103a221cc36f809f2452467499086b50b8630a44a5805302de02e40328ff5010a17ec82886070d3e4aec2f5865f00b231340288c42814b2bc48b0932d15e502861c1916107d207dc1f083c302f6027c9039229233a4c8447584d70d8a14dc38e855d0ffe419c04986e7028a1a7a04fd1612211013639b8b4b14f601345c9409d941e018e00a89c8808708942d38f9b2216018a01cce8d097200e4021409b841a0d0c1ef803320a102665a78a7f10862bca04bc3831115025688587fa812715642aa85e31e79001639086a3000a1e3435388dd0c3218e423b409195e6000c630408f87c205fc17f801907be0502025c81b0095023663288e11891022e3708236811301d47c3408181aa12a43678080802327245598a4115de2b8c567801115cd021e30592d8810729f45098c63178a311c4708b4c810312a4875407f8ad205544318f8701da2042034c64f00d1))) (q (q (ReplayFast.packedGroup 4 0x230a00cc0cb002f005c00c804b141d00660078a09001a001403d8cf900c500460008010801f003c00bc70f001a1c72007c00715e61d04576873f00350036004800d0706003a006c383003a003400f801580062b92006c01d1772003461d8739187a1c3c0e08029003a30841d08ae50ace003461d8739187a1c3c29380050c9600642098f5b105a15f43a184950026197433086591866005c4388497141230c400a81850726013a00cc01d001a30ec39c8c3d01aa036c5048c3306f61d0c009400d803a0e0c0068c35004a008400c8c3d074a0df4572856709e2054442c81c514e206bc60a400d804a008400e8383003230f400284df0a3a159439e8013001a282423c8c33095e114495782a710aa012200cc01d070600bc5388021004a06b4002802b00264e2461a802d0aca14746c88385000a059c2be8171105a30547ad8199038e2ee435f86bb01b60064619402d8706007424e802d186500be1c1801d177200940b685290706008400e83a10046004c9648c33005a00dc572402d87060074254926d1411009e24f84971412009c6184025803e000c00e838315c9008600e83831841007600e80070e8e2bc40108023800a21da010c74115e5007e0048b49000a0e0c5a287490e821d1c0098b4f10ee2d32005c00b15c500763a480128037) (ReplayFast.packedGroup 3 0x30cc487800a802b004400a8007001e065429d8c3114e2452c6198055177100569ae8011879e319c39f8c3a801f003c51540098012406a007c01106ea003c5044011801e012c009873f1411003e00889c9001e284c00687210d6a00543a98a0d1372283c431934b1022276c7ad9079140d003e39b800e802b00440f88a0e80231cf4007c003002500160078ae480070004007804b186e004400a80f7001a00145728003168a07ec06a901b187a00ec1e083ad01e2379200ac00f0032006c5a280171f42005461b401b801a012c0078019186e001400d801d187a004401d8c33004e0fda00ec0230037012c00c800d2036)) (q (ReplayFast.packedGroup 1 0xc02580090026002c0024003801a406c0008003002610a40308b0b000e01840058007186d002e008853b000e00547d8916d001e30f45a280072296) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27173 : (runProg 6 (evenMask 217) (s27173,get4 s27173 0) p27173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h86 h87 h90 h92 h93 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u102 (R u86 Z2780 86) 102) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4823 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5573 u87 87),Z1771,Z1771⟩,⟨Z2653,Z7112,Z2653,Z2653⟩⟩,⟨⟨Z165,Z3984,Z165,Z165⟩,⟨Z1038,Z4996,Z1038,Z1038⟩,⟨Z2025,Z5706,Z2025,Z2025⟩,⟨(R u64 Z2849 64),(R Z7374 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z360,(R (R Z4263 u26 26) u90 90),Z360,Z360⟩,⟨(R u86 Z1239 86),(R (R Z5145 u78 78) u93 93),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u107 Z2226 107),Z5994,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7772 u118 118),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4574,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),(R Z5335 u87 87),(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6761,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z953,Z4859,Z953,Z953⟩,⟨Z1858,(R (R (R Z5598 u26 26) u90 90) u93 93),Z1858,Z1858⟩,⟨Z2676,(R Z7176 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z191,(R Z4068 u87 87),Z191,Z191⟩,⟨(R u86 Z1129 86),Z5042,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2059,(R Z5743 u93 93),Z2059,Z2059⟩,⟨(R Z2889 u118 118),Z7489,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z386,(R Z4388 u87 87),Z386,Z386⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5177 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2245 43),(R Z6242 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4696,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1586,Z5379,Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z6848,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R (R (R Z4908 u26 26) u78 78) u90 90),Z990,Z990⟩,⟨Z1882,(R (R Z5619 u26 26) u90 90),Z1882,Z1882⟩,⟨(R (R Z2756 u22 22) u62 62),Z7269,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z258,(R (R (R Z4138 u26 26) u78 78) u90 90),Z258,Z258⟩,⟨Z1157,(R (R Z5074 u78 78) u87 87),Z1157,Z1157⟩,⟨(R u102 Z2087 102),Z5775,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u126 Z2984 126),Z7569,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4444 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z5235 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z6422,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z724,Z4748,Z724,Z724⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z5516 u26 26) u87 87) u90 90),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z6950,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1006,Z1006⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R Z5646 u26 26) u90 90),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2821,(R Z7329 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z323,Z4206,Z323,Z323⟩,⟨Z1207,(R (R (R Z5115 u26 26) u78 78) u90 90),Z1207,Z1207⟩,⟨Z2175,Z5839,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7653,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4480,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1423,Z5270,Z1423,Z1423⟩,⟨(R u109 Z2327 109),(R Z6552 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩,⟨⟨Z808,Z4780,Z808,Z808⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5544 u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4828 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5578 u87 87),Z1784,Z1784⟩,⟨Z2662,(R Z7128 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z175,(R (R Z4000 u26 26) u90 90),Z175,Z175⟩,⟨Z1056,(R Z5011 u93 93),Z1056,Z1056⟩,⟨Z2041,(R Z5713 u93 93),Z2041,Z2041⟩,⟨(R u64 Z2854 64),Z7414,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z369,Z4276,Z369,Z369⟩,⟨(R u86 Z1243 86),(R Z5151 u78 78),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u107 Z2230 107),Z6008,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,Z7779,Z3105,Z3105⟩⟩,⟨⟨Z573,Z4600,Z573,Z573⟩,⟨Z1574,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1574,Z1574⟩,⟨(R Z2486 u128 128),Z6784,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z958,Z4865,Z958,Z958⟩,⟨Z1866,(R (R (R Z5603 u26 26) u90 90) u93 93),Z1866,Z1866⟩,⟨Z2680,(R Z7182 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z4088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1138 86),Z5047,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2069,(R Z5751 u93 93),Z2069,Z2069⟩,⟨Z2893,Z7506,Z2893,Z2893⟩⟩,⟨⟨Z391,(R Z4408 u87 87),Z391,Z391⟩,⟨Z1360,(R Z5183 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z6304,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3237⟩,⟨⟨(R u45 Z622 45),Z4711,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1590,Z5408,Z1590,Z1590⟩,⟨(R u113 Z2516 113),(R Z6852 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,(R Z4917 u78 78),Z994,Z994⟩,⟨Z1888,(R (R Z5624 u26 26) u90 90),Z1888,Z1888⟩,⟨(R (R (R Z2760 u22 22) u38 38) u62 62),(R Z7295 u16 16),(R (R (R Z2760 u22 22) u38 38) u62 62),(R (R (R Z2760 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4146 u78 78) u93 93),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1161,(R Z5084 u78 78),Z1161,Z1161⟩,⟨(R u102 Z2091 102),Z5780,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2999,Z7599,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4450 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5242 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R Z6434 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4755 u26 26) u78 78) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1629 64),(R Z5522 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2551 113),(R Z6993 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,(R Z4976 u87 87),Z1016,Z1016⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z5653 u93 93),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R Z2835 u87 87),(R Z7337 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z335,Z4220,Z335,Z335⟩,⟨Z1211,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1211,Z1211⟩,⟨Z2195,Z5851,Z2195,Z2195⟩,⟨Z3047,Z7657,Z3047,Z3047⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨(R Z1434 u26 26),Z5276,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2336 45),(R Z6588 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨Z812,Z4789,Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5548 u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7065 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z4834 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R Z5585 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,Z7139,Z2667,Z2667⟩⟩,⟨⟨Z181,Z4036,Z181,Z181⟩,⟨(R Z1065 u22 22),Z5017,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2047,(R Z5722 u93 93),Z2047,Z2047⟩,⟨(R u64 Z2858 64),(R Z7445 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4298,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1247,(R Z5156 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7787 u118 118),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4620,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,(R (R Z5347 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6812,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,Z4885,Z972,Z972⟩,⟨Z1873,(R (R Z5608 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z7203,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 Z1146 86) u118 118),(R (R Z5059 u78 78) u87 87),(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,⟨(R u102 Z2079 102),Z5757,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u113 Z2934 113),(R Z7525 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z395,(R Z4420 u87 87),Z395,Z395⟩,⟨Z1365,(R Z5189 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6350,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4726,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1597,Z5414,Z1597,Z1597⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z998,Z4927,Z998,Z998⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5635 u26 26) u90 90),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2797,(R Z7308 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4172 u78 78),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1165,(R (R Z5103 u78 78) u87 87),Z1165,Z1165⟩,⟨Z2095,Z5787,Z2095,Z2095⟩,⟨(R u43 Z3016 43),Z7609,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z459,(R (R Z4455 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1410 u92 92),(R Z5247 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2311 45),(R Z6454 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3321⟩,⟨⟨Z756,(R Z4761 u78 78),Z756,Z756⟩,⟨Z1636,(R Z5531 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2558 113),(R Z7005 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1022,(R (R Z4981 u26 26) u90 90),Z1022,Z1022⟩,⟨Z2008,(R Z5658 u93 93),Z2008,Z2008⟩,⟨(R Z2839 u87 87),(R (R Z7353 u16 16) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),Z4241,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1221,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1221,Z1221⟩,⟨(R Z2204 u110 110),Z5859,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 Z3065 64),(R Z7733 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4536 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,Z5302,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6725,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3392⟩,⟨⟨Z822,Z4796,Z822,Z822⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5556 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7085 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z922 86),Z4844,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1837,(R (R Z5593 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2672,Z7147,Z2672,Z2672⟩⟩,⟨⟨Z187,(R Z4050 u78 78),Z187,Z187⟩,⟨(R u86 Z1123 86),Z5024,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2055,(R Z5735 u93 93),Z2055,Z2055⟩,⟨Z2876,Z7455,Z2876,Z2876⟩⟩,⟨⟨Z382,(R (R (R Z4370 u26 26) u87 87) u90 90),Z382,Z382⟩,⟨(R Z1275 u26 26),(R Z5164 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2241 107),(R Z6170 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z602,Z4680,Z602,Z602⟩,⟨Z1582,(R Z5372 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u87 87),Z4898,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,(R (R Z5613 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2720 113),(R Z7252 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4124 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1152,(R Z5066 u78 78),Z1152,Z1152⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R (R Z2972 u26 26) u62 62),Z7534,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z402,(R (R (R Z4428 u26 26) u90 90) u93 93),Z402,Z402⟩,⟨Z1381,(R (R Z5224 u87 87) u93 93),Z1381,Z1381⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4738 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1617,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1002,Z4936,Z1002,Z1002⟩,⟨(R u102 Z1970 102),(R (R Z5640 u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2815,(R Z7315 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z310,(R Z4186 u78 78),Z310,Z310⟩,⟨Z1172,(R (R Z5110 u78 78) u87 87),Z1172,Z1172⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5806,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7644 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z489,(R (R Z4465 u26 26) u90 90),Z489,Z489⟩,⟨Z1419,(R Z5258 u93 93),Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6459,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨Z773,(R Z4767 u78 78),Z773,Z773⟩,⟨Z1653,(R (R Z5538 u87 87) u93 93),Z1653,Z1653⟩,⟨(R u49 Z2587 49),(R Z7053 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,⟨Z1031,(R (R Z4986 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2018,Z5675,Z2018,Z2018⟩,⟨Z2844,(R Z7364 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨(R Z1225 u22 22),(R Z5135 u78 78),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨(R u43 Z2222 43),Z5867,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3080,(R Z7738 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1490,Z5311,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6755,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3399⟩,⟨⟨(R Z826 u78 78),(R Z4816 u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1754 u38 38),(R Z5568 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4825 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1774 102),(R Z5574 u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2654,Z7115,Z2654,Z2654⟩⟩,⟨⟨Z166,Z3988,Z166,Z166⟩,⟨(R Z1039 u92 92),Z4997,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2028,(R Z5708 u93 93),Z2028,Z2028⟩,⟨(R u64 Z2851 64),(R Z7389 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z363,(R (R Z4264 u26 26) u90 90),Z363,Z363⟩,⟨(R u86 Z1240 86),(R (R Z5147 u78 78) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u107 Z2227 107),Z5996,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3102 u92 92),Z7773,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z557 107),Z4576,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z5336 u87 87),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R Z2483 u110 110),(R Z6770 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z4861,Z954,Z954⟩,⟨Z1859,(R (R (R Z5599 u26 26) u90 90) u93 93),Z1859,Z1859⟩,⟨Z2677,(R (R Z7178 u16 16) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z192,(R (R Z4070 u26 26) u90 90),Z192,Z192⟩,⟨(R u86 Z1132 86),Z5043,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2066,(R Z5746 u93 93),Z2066,Z2066⟩,⟨(R (R Z2890 u118 118) u128 128),Z7492,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4402 u87 87),Z387,Z387⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5179 u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6246 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨(R Z615 u92 92),Z4700,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1587,Z5381,Z1587,Z1587⟩,⟨(R u113 Z2513 113),Z6849,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R Z4911 u78 78),Z991,Z991⟩,⟨Z1884,(R (R Z5620 u26 26) u90 90),Z1884,Z1884⟩,⟨(R (R Z2757 u22 22) u38 38),Z7278,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4140 u26 26) u78 78) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1158,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1158,Z1158⟩,⟨(R u102 Z2088 102),Z5776,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2986,(R Z7588 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4446 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1398,(R (R (R Z5236 u26 26) u90 90) u93 93),Z1398,Z1398⟩,⟨(R u107 Z2278 107),Z6426,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z746 u16 16),(R Z4751 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z5517 u26 26) u87 87) u90 90),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2531 49),Z6962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R Z4970 u87 87),Z1007,Z1007⟩,⟨(R (R u102 Z1992 102) u118 118),(R (R Z5647 u26 26) u90 90),(R (R u102 Z1992 102) u118 118),(R (R u102 Z1992 102) u118 118)⟩,⟨Z2827,(R (R Z7333 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z326,Z4208,Z326,Z326⟩,⟨Z1208,(R (R (R (R Z5116 u26 26) u78 78) u90 90) u93 93),Z1208,Z1208⟩,⟨Z2176,Z5840,Z2176,Z2176⟩,⟨(R u107 Z3042 107),Z7654,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z509 u90 90),Z4492,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1430,Z5271,Z1430,Z1430⟩,⟨(R (R u109 Z2328 109) u110 110),Z6582,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3357⟩,⟨⟨Z809,Z4781,Z809,Z809⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5545 u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z7059 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4831 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5580 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R Z7129 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z176,Z4004,Z176,Z176⟩,⟨Z1057,Z5012,Z1057,Z1057⟩,⟨Z2043,(R Z5714 u93 93),Z2043,Z2043⟩,⟨(R u64 Z2855 64),Z7425,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z372,Z4280,Z372,Z372⟩,⟨Z1244,(R Z5152 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2232 107),Z6009,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3119 45),Z7782,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z579,Z4604,Z579,Z579⟩,⟨Z1575,(R (R Z5342 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z6797,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,Z4867,Z959,Z959⟩,⟨Z1867,(R (R (R Z5604 u26 26) u90 90) u93 93),Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z7183 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4100,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1143 86) u118 118),Z5050,(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,⟨(R u102 Z2076 102),Z5754,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u49 Z2902 49),Z7509,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,(R Z4410 u87 87),Z392,Z392⟩,⟨Z1361,(R Z5184 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2250 43),(R Z6312 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3252⟩,⟨⟨(R u45 Z628 45),Z4712,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1591,Z5409,Z1591,Z1591⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R Z4918 u78 78),Z995,Z995⟩,⟨Z1890,(R (R Z5632 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2787,(R (R Z7297 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u86 Z285 86),(R Z4152 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1162,(R Z5085 u78 78),Z1162,Z1162⟩,⟨Z2092,Z5782,Z2092,Z2092⟩,⟨(R u43 Z3005 43),Z7600,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4452 u26 26) u90 90),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1407 u92 92),(R (R Z5243 u26 26) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨Z750,(R (R Z4757 u78 78) u93 93),Z750,Z750⟩,⟨Z1630,(R Z5526 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2552 113),Z7001,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R Z4978 u87 87),Z1018,Z1018⟩,⟨Z1996,(R Z5654 u93 93),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R Z7338 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z4232,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1218,Z1218⟩,⟨Z2201,Z5854,Z2201,Z2201⟩,⟨Z3052,Z7658,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z516 43),Z4510,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1435 u26 26),Z5279,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6654,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3378⟩,⟨⟨Z813,Z4790,Z813,Z813⟩,⟨Z1678,(R Z5550 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2613 113),(R Z7066 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u22 22),(R (R Z4835 u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),(R (R (R Z5587 u26 26) u90 90) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,Z7140,Z2669,Z2669⟩⟩,⟨⟨Z184,Z4038,Z184,Z184⟩,⟨(R Z1067 u22 22),Z5018,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2048,(R Z5724 u93 93),Z2048,Z2048⟩,⟨(R u64 Z2860 64),(R Z7447 u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4300,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1252 u87 87),(R Z5158 u78 78),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2237 107),Z6122,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7788,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4656,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1579,(R (R Z5348 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u49 Z2497 49),Z6820,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z4886,Z982,Z982⟩,⟨Z1874,(R (R Z5610 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u49 Z2700 49),Z7218,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 Z1147 86) u118 118),(R (R (R Z5060 u26 26) u78 78) u90 90),(R (R u86 Z1147 86) u118 118),(R (R u86 Z1147 86) u118 118)⟩,⟨Z2080,Z5758,Z2080,Z2080⟩,⟨Z2942,Z7531,Z2942,Z2942⟩⟩,⟨⟨Z397,(R (R Z4422 u26 26) u90 90),Z397,Z397⟩,⟨Z1368,(R Z5191 u78 78),Z1368,Z1368⟩,⟨(R u107 Z2270 107),Z6354,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4728,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1604,Z5416,Z1604,Z1604⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5637 u26 26) u90 90),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2807,(R (R Z7310 u16 16) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z300,(R Z4174 u78 78),Z300,Z300⟩,⟨Z1166,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1166,Z1166⟩,⟨Z2100,Z5796,Z2100,Z2100⟩,⟨(R u43 Z3018 43),Z7624,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z466,(R (R Z4456 u26 26) u90 90),Z466,Z466⟩,⟨(R Z1411 u92 92),Z5248,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6456 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨Z758,(R Z4763 u78 78),Z758,Z758⟩,⟨(R u64 Z1638 64),(R (R Z5532 u87 87) u93 93),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2575,Z7006,Z2575,Z2575⟩,Z3582⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨Z1025,(R (R Z4982 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2012,(R Z5660 u93 93),Z2012,Z2012⟩,⟨Z2840,(R (R Z7354 u16 16) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z351 u87 87),Z4242,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1222 u22 22),(R (R (R Z5126 u26 26) u78 78) u90 90),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨(R u43 Z2212 43),Z5861,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,(R Z7735 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z532 43),(R Z4542 u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6739,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3393⟩,⟨⟨Z823,Z4798,Z823,Z823⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,Z7086,Z2628,Z2628⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u90 90),(R Z4849 u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1850,(R (R Z5594 u26 26) u90 90),Z1850,Z1850⟩,⟨Z2673,Z7149,Z2673,Z2673⟩⟩,⟨⟨Z188,(R Z4052 u78 78),Z188,Z188⟩,⟨(R u86 Z1124 86),Z5026,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2056,(R Z5739 u93 93),Z2056,Z2056⟩,⟨Z2885,Z7456,Z2885,Z2885⟩⟩,⟨⟨Z383,(R (R (R Z4372 u26 26) u87 87) u90 90),Z383,Z383⟩,⟨(R Z1276 u26 26),(R Z5172 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨Z604,Z4684,Z604,Z604⟩,⟨Z1583,Z5375,Z1583,Z1583⟩,⟨(R u113 Z2508 113),(R Z6839 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z4900,Z986,Z986⟩,⟨Z1879,(R (R Z5614 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z7260,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4126 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R Z5069 u78 78),Z1153,Z1153⟩,⟨Z2084,Z5771,Z2084,Z2084⟩,⟨(R u126 Z2973 126),(R Z7535 u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z403,(R (R Z4430 u26 26) u90 90),Z403,Z403⟩,⟨Z1382,(R Z5225 u87 87),Z1382,Z1382⟩,⟨(R u107 Z2274 107),(R Z6410 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z694 u16 16),(R Z4740 u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z5512 u26 26) u87 87) u90 90),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z6892,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3525⟩⟩,⟨⟨⟨Z113,Z3830,Z113,Z113⟩,⟨Z1003,(R Z4938 u87 87),Z1003,Z1003⟩,⟨(R u102 Z1973 102),(R (R Z5642 u26 26) u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2816,(R Z7317 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z320,(R Z4188 u78 78),Z320,Z320⟩,⟨Z1173,(R (R Z5111 u78 78) u87 87),Z1173,Z1173⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5811,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7646 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z500,(R (R Z4466 u26 26) u90 90),Z500,Z500⟩,⟨Z1420,(R Z5264 u93 93),Z1420,Z1420⟩,⟨(R u109 Z2324 109),Z6460,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3333⟩,⟨⟨Z774,(R (R Z4771 u26 26) u90 90),Z774,Z774⟩,⟨Z1654,(R (R Z5539 u87 87) u93 93),Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R Z7054 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3888,Z161,Z161⟩,⟨Z1034,(R (R Z4987 u26 26) u90 90),Z1034,Z1034⟩,⟨Z2020,Z5687,Z2020,Z2020⟩,⟨(R u64 Z2845 64),(R Z7365 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z356,Z4252,Z356,Z356⟩,⟨Z1226,(R (R Z5138 u78 78) u93 93),Z1226,Z1226⟩,⟨(R u43 Z2223 43),Z5870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3092,(R (R Z7744 u92 92) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z548 107),Z4562,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1492,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1492,Z1492⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,Z3412⟩,⟨⟨(R Z827 u78 78),(R Z4817 u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1755,(R Z5569 u87 87),Z1755,Z1755⟩,⟨Z2648,Z7104,Z2648,Z2648⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4826 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1775 102),(R Z5576 u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2659,Z7119,Z2659,Z2659⟩⟩,⟨⟨Z167,(R Z3996 u87 87),Z167,Z167⟩,⟨(R Z1040 u92 92),(R Z5006 u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2032,(R Z5710 u93 93),Z2032,Z2032⟩,⟨Z2852,Z7402,Z2852,Z2852⟩⟩,⟨⟨Z365,Z4268,Z365,Z365⟩,⟨(R u86 Z1241 86),(R Z5148 u78 78),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u107 Z2228 107),Z6005,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7777,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z559,Z4580,Z559,Z559⟩,⟨Z1572,(R Z5339 u87 87),Z1572,Z1572⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z6773 u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z4863,Z956,Z956⟩,⟨Z1862,(R (R (R Z5601 u26 26) u90 90) u93 93),Z1862,Z1862⟩,⟨Z2678,(R Z7179 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z193,(R (R Z4072 u26 26) u90 90),Z193,Z193⟩,⟨(R u86 Z1133 86),Z5044,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2067,(R Z5747 u93 93),Z2067,Z2067⟩,⟨(R Z2891 u128 128),(R Z7502 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z388,(R Z4404 u87 87),Z388,Z388⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5180 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6261 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z616 u92 92),Z4708,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1588,Z5385,Z1588,Z1588⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z4912 u78 78),Z992,Z992⟩,⟨Z1885,(R (R Z5621 u26 26) u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2758 u22 22) u38 38) u62 62),Z7280,(R (R (R Z2758 u22 22) u38 38) u62 62),(R (R (R Z2758 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4142 u78 78),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1159,(R Z5078 u78 78),Z1159,Z1159⟩,⟨(R u102 Z2089 102),Z5778,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u126 Z2989 126),(R Z7589 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4448 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5237 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z6428,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3282 64)⟩,⟨⟨(R Z747 u16 16),(R Z4752 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z6973,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z4973 u87 87),Z1008,Z1008⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R Z5649 u26 26) u90 90),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2830,(R Z7334 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z328,Z4214,Z328,Z328⟩,⟨Z1209,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1209,Z1209⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨(R u107 Z3044 107),Z7655,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4496,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1432,Z5273,Z1432,Z1432⟩,⟨(R u45 Z2330 45),Z6584,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨Z810,(R Z4785 u87 87),Z810,Z810⟩,⟨(R Z1675 u128 128),(R Z5546 u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2604 113),(R Z7060 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4832 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5581 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2665,(R Z7131 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z177,Z4012,Z177,Z177⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨Z2044,(R Z5716 u93 93),Z2044,Z2044⟩,⟨Z2856,Z7428,Z2856,Z2856⟩⟩,⟨⟨(R Z375 u16 16),Z4294,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1245,(R Z5153 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2233 107),Z6050,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),(R Z7783 u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4608,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,(R (R Z5343 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z4872,Z960,Z960⟩,⟨Z1869,(R (R (R Z5605 u26 26) u90 90) u93 93),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R (R Z7184 u16 16) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4104,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 Z1144 86) u118 118),Z5051,(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,⟨(R u102 Z2077 102),Z5755,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u113 Z2921 113),(R Z7522 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z393,(R Z4412 u87 87),Z393,Z393⟩,⟨Z1362,(R Z5186 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2251 43),Z6314,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3255⟩,⟨⟨(R u45 Z634 45),Z4718,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1592,Z5411,Z1592,Z1592⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R Z4920 u78 78),Z996,Z996⟩,⟨(R u45 Z1904 45),(R (R Z5633 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2795,(R Z7298 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u102 Z286 102),(R Z4166 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1163,(R Z5087 u78 78),Z1163,Z1163⟩,⟨Z2093,Z5783,Z2093,Z2093⟩,⟨(R u43 Z3009 43),(R Z7601 u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4453 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1408 u92 92),(R (R Z5244 u26 26) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2308 45),Z6442,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3318⟩,⟨⟨Z752,(R Z4758 u78 78),Z752,Z752⟩,⟨(R u64 Z1632 64),(R Z5527 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2556 113),Z7003,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R (R Z4979 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1999,(R Z5656 u93 93),Z1999,Z1999⟩,⟨(R Z2837 u87 87),(R Z7340 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z348,Z4236,Z348,Z348⟩,⟨Z1219,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1219,Z1219⟩,⟨(R Z2202 u110 110),Z5856,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3061,Z7679,Z3061,Z3061⟩⟩,⟨⟨(R u43 Z519 43),Z4512,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1438,Z5299,Z1438,Z1438⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6664,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3382⟩,⟨⟨Z820,Z4794,Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5553 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7073,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z4837 u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),(R (R Z5588 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,(R Z7141 u118 118),Z2670,Z2670⟩⟩,⟨⟨Z185,Z4040,Z185,Z185⟩,⟨(R (R Z1094 u87 87) u93 93),Z5020,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2049,(R Z5732 u93 93),Z2049,Z2049⟩,⟨Z2872,Z7453,Z2872,Z2872⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨Z1254,(R Z5161 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2238 107),Z6134,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R Z7791 u118 118),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4662,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1580,(R (R Z5349 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u87 87),Z4894,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,(R (R Z5611 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z7229,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1149,(R Z5063 u78 78),Z1149,Z1149⟩,⟨Z2081,Z5760,Z2081,Z2081⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩,⟨⟨Z398,(R (R Z4424 u26 26) u90 90),Z398,Z398⟩,⟨Z1369,(R (R Z5195 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2271 107),Z6366,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z688,(R Z4733 u78 78),Z688,Z688⟩,⟨Z1605,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1605,Z1605⟩,⟨(R u49 Z2524 49),(R Z6870 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,Z4933,Z1000,Z1000⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5638 u26 26) u90 90),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2809,(R Z7311 u16 16),Z2809,Z2809⟩⟩,⟨⟨Z308,(R Z4176 u78 78),Z308,Z308⟩,⟨Z1167,(R (R Z5105 u78 78) u87 87),Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3019 43),Z7634,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z472,(R (R Z4458 u26 26) u90 90),Z472,Z472⟩,⟨Z1412,Z5255,Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6457,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨Z767,(R Z4764 u78 78),Z767,Z767⟩,⟨(R u64 Z1643 64),(R (R Z5536 u87 87) u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2576 49),(R Z7037 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3583⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨Z1027,(R (R Z4984 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2015,Z5666,Z2015,Z2015⟩,⟨Z2841,(R (R Z7357 u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z352 u87 87),Z4243,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1223 u22 22),(R Z5128 u78 78),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u43 Z2214 43),Z5863,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3070 64),(R Z7736 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4544 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,Z5307,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6742,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3394⟩,⟨⟨(R Z824 u78 78),(R (R (R Z4813 u26 26) u87 87) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,(R Z5566 u87 87),Z1731,Z1731⟩,⟨Z2645,Z7087,Z2645,Z2645⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z4856 u93 93),Z936,Z936⟩,⟨Z1853,(R (R Z5595 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2674,Z7164,Z2674,Z2674⟩⟩,⟨⟨Z189,Z4054,Z189,Z189⟩,⟨(R u86 Z1126 86),Z5036,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2057,(R Z5740 u93 93),Z2057,Z2057⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z7457 u118 118),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z384,(R Z4376 u87 87),Z384,Z384⟩,⟨(R Z1278 u26 26),(R Z5174 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2243 43),Z6186,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z609,Z4692,Z609,Z609⟩,⟨Z1584,Z5377,Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R Z6842 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),Z4902,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,(R (R Z5616 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R Z7261 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,(R Z4128 u78 78),Z247,Z247⟩,⟨Z1154,(R Z5070 u78 78),Z1154,Z1154⟩,⟨Z2085,Z5773,Z2085,Z2085⟩,⟨(R u126 Z2978 126),Z7536,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z405,(R (R Z4432 u26 26) u90 90),Z405,Z405⟩,⟨Z1383,(R Z5231 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2275 107),Z6414,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z695 u16 16),Z4741,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z5514 u26 26) u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),(R Z6923 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z4939 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u102 Z1982 102),(R (R Z5643 u26 26) u90 90),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2818,(R (R Z7322 u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z321,(R Z4200 u87 87),Z321,Z321⟩,⟨Z1201,(R (R Z5112 u78 78) u87 87),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5813,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),(R (R Z7648 u92 92) u118 118),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4468 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1421,(R Z5265 u93 93),Z1421,Z1421⟩,⟨(R u109 Z2325 109),Z6470,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨Z775,(R Z4773 u93 93),Z775,Z775⟩,⟨Z1659,(R (R Z5541 u87 87) u93 93),Z1659,Z1659⟩,⟨(R u49 Z2590 49),(R Z7055 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3599⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,⟨(R Z1036 u92 92),(R (R Z4988 u26 26) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,Z5688,Z2021,Z2021⟩,⟨Z2847,(R (R Z7366 u16 16) u118 118),Z2847,Z2847⟩⟩,⟨⟨Z357,(R (R Z4261 u26 26) u90 90),Z357,Z357⟩,⟨(R Z1227 u22 22),(R (R Z5141 u78 78) u93 93),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u43 Z2224 43),Z5978,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3099 u128 128),Z7770,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R Z5330 u87 87),Z1519,Z1519⟩,⟨(R Z2457 u16 16),Z6758,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3432⟩,⟨⟨(R Z829 u78 78),(R Z4821 u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1756 u38 38),(R Z5571 u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2650,Z7109,Z2650,Z2650⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4827 u26 26) u90 90) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z5577 u87 87),Z1781,Z1781⟩,⟨Z2661,Z7125,Z2661,Z2661⟩⟩,⟨⟨Z172,(R (R Z3998 u26 26) u90 90),Z172,Z172⟩,⟨(R Z1041 u92 92),(R Z5009 u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2038,(R Z5711 u93 93),Z2038,Z2038⟩,⟨Z2853,Z7405,Z2853,Z2853⟩⟩,⟨⟨Z366,Z4274,Z366,Z366⟩,⟨(R u86 Z1242 86),(R Z5150 u78 78),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u107 Z2229 107),Z6007,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7778 u118 118),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨Z1573,(R (R Z5340 u26 26) u90 90),Z1573,Z1573⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z6774 u16 16),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,Z4864,Z957,Z957⟩,⟨Z1863,(R (R (R Z5602 u26 26) u90 90) u93 93),Z1863,Z1863⟩,⟨Z2679,(R Z7181 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R u86 Z1135 86),Z5046,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2068,(R Z5749 u93 93),Z2068,Z2068⟩,⟨(R (R Z2892 u118 118) u128 128),Z7503,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z390,(R Z4406 u87 87),Z390,Z390⟩,⟨(R Z1306 u93 93),(R Z5182 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2248 43),Z6298,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z617 u92 92),Z4709,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1589,Z5386,Z1589,Z1589⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R Z4914 u78 78),Z993,Z993⟩,⟨Z1887,(R (R Z5622 u26 26) u90 90),Z1887,Z1887⟩,⟨(R (R (R Z2759 u22 22) u38 38) u62 62),(R Z7293 u16 16),(R (R (R Z2759 u22 22) u38 38) u62 62),(R (R (R Z2759 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4144 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1160,(R Z5083 u78 78),Z1160,Z1160⟩,⟨(R u102 Z2090 102),Z5779,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2996 u90 90),Z7597,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4449 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5241 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4754 u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1626,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1626,Z1626⟩,⟨(R u113 Z2550 113),(R Z6992 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R Z4975 u87 87),Z1009,Z1009⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R Z5651 u26 26) u90 90),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨Z2834,(R Z7335 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨Z1210,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1210,Z1210⟩,⟨Z2178,Z5847,Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7656 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4502,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1433,Z5274,Z1433,Z1433⟩,⟨(R u45 Z2333 45),(R Z6586 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩,⟨⟨Z811,(R (R Z4786 u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5547 u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7064 u16 16) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4833 u26 26) u90 90),Z883,Z883⟩,⟨(R u107 Z1818 107),(R Z5583 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2666,Z7137,Z2666,Z2666⟩⟩,⟨⟨Z178,Z4032,Z178,Z178⟩,⟨(R Z1064 u22 22),Z5015,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2046,(R Z5719 u93 93),Z2046,Z2046⟩,⟨(R u64 Z2857 64),(R Z7444 u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4296,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1246,(R Z5154 u78 78),Z1246,Z1246⟩,⟨(R u107 Z2234 107),(R Z6108 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7784,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4612,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,(R (R Z5346 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z6809,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z4873,Z971,Z971⟩,⟨Z1870,(R (R (R Z5607 u26 26) u90 90) u93 93),Z1870,Z1870⟩,⟨(R u49 Z2693 49),(R Z7185 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u86 Z1145 86) u118 118),Z5055,(R (R u86 Z1145 86) u118 118),(R (R u86 Z1145 86) u118 118)⟩,⟨(R u102 Z2078 102),Z5756,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u113 Z2928 113),(R Z7523 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z394,(R Z4418 u87 87),Z394,Z394⟩,⟨Z1364,(R Z5187 u78 78),Z1364,Z1364⟩,⟨(R u43 Z2252 43),Z6332,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4720,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1594,Z5412,Z1594,Z1594⟩,⟨(R u113 Z2520 113),Z6860,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R Z4924 u26 26) u90 90),Z997,Z997⟩,⟨(R u45 Z1905 45),(R (R Z5634 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2796,(R Z7302 u16 16),Z2796,Z2796⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4168 u78 78),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1164,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z1164,Z1164⟩,⟨Z2094,Z5785,Z2094,Z2094⟩,⟨(R u43 Z3015 43),Z7602,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z455,(R (R Z4454 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1409 u92 92),(R (R Z5246 u26 26) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2310 45),Z6450,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3320⟩,⟨⟨Z753,(R Z4759 u78 78),Z753,Z753⟩,⟨(R u64 Z1634 64),(R Z5529 u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2557 113),Z7004,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1021,(R (R (R Z4980 u26 26) u90 90) u93 93),Z1021,Z1021⟩,⟨Z2006,(R Z5657 u93 93),Z2006,Z2006⟩,⟨(R Z2838 u87 87),(R Z7350 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),Z4240,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1220,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1220,Z1220⟩,⟨(R Z2203 u110 110),Z5857,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u64 Z3063 64),(R Z7701 u118 118),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4534 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1439 u26 26),Z5300,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6722,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3388⟩,⟨⟨Z821,Z4795,Z821,Z821⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5555 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7083,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z921 86),(R Z4838 u93 93),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1833,(R (R Z5592 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2671,Z7142,Z2671,Z2671⟩⟩,⟨⟨Z186,Z4048,Z186,Z186⟩,⟨(R u86 Z1122 86),Z5023,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2054,(R Z5734 u93 93),Z2054,Z2054⟩,⟨Z2873,Z7454,Z2873,Z2873⟩⟩,⟨⟨Z381,Z4310,Z381,Z381⟩,⟨Z1266,(R Z5162 u78 78),Z1266,Z1266⟩,⟨(R u107 Z2240 107),Z6148,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),Z7834,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨Z1581,(R (R Z5351 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z6824,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u87 87),Z4897,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1876,(R (R Z5612 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7251 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4122 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,(R Z5064 u78 78),Z1151,Z1151⟩,⟨Z2082,Z5768,Z2082,Z2082⟩,⟨(R (R Z2968 u26 26) u62 62),Z7533,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z399,(R (R (R Z4426 u26 26) u90 90) u93 93),Z399,Z399⟩,⟨Z1375,(R Z5223 u87 87),Z1375,Z1375⟩,⟨(R u107 Z2272 107),Z6402,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z692 u16 16),(R Z4737 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),Z1608,Z1608⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,Z4934,Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R (R Z5639 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2810,(R Z7312 u16 16),Z2810,Z2810⟩⟩,⟨⟨Z309,(R Z4180 u78 78),Z309,Z309⟩,⟨Z1169,(R (R Z5108 u78 78) u87 87),Z1169,Z1169⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5804,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7643 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4460 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1418,Z5257,Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6458,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩,⟨⟨Z772,(R Z4765 u78 78),Z772,Z772⟩,⟨(R Z1646 u16 16),(R (R Z5537 u87 87) u93 93),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2579 49),Z7044,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨Z1028,(R (R Z4985 u26 26) u90 90),Z1028,Z1028⟩,⟨Z2017,Z5671,Z2017,Z2017⟩,⟨(R u64 Z2842 64),(R (R Z7359 u16 16) u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z353,Z4244,Z353,Z353⟩,⟨(R Z1224 u22 22),(R Z5131 u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R u43 Z2216 43),Z5865,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3076,(R (R Z7737 u92 92) u118 118),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z545 107),(R Z4550 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1489,Z5309,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3395⟩,⟨⟨(R Z825 u78 78),(R Z4814 u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1745,(R Z5567 u87 87),Z1745,Z1745⟩,⟨Z2646,Z7092,Z2646,Z2646⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z4858 u93 93),Z941,Z941⟩,⟨Z1856,(R (R Z5597 u26 26) u90 90),Z1856,Z1856⟩,⟨Z2675,(R Z7173 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,⟨(R u86 Z1127 86),Z5039,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2058,(R Z5742 u93 93),Z2058,Z2058⟩,⟨(R (R Z2888 u118 118) u128 128),Z7458,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z385,(R Z4384 u87 87),Z385,Z385⟩,⟨(R Z1279 u26 26),(R Z5175 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2244 43),Z6188,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩,⟨⟨(R Z612 u92 92),Z4694,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,Z5378,Z1585,Z1585⟩,⟨(R u113 Z2511 113),(R Z6843 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z4907 u78 78) u87 87),Z989,Z989⟩,⟨Z1881,(R (R Z5618 u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2731 u118 118),Z7262,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z249,(R (R Z4134 u78 78) u87 87),Z249,Z249⟩,⟨Z1155,(R Z5072 u78 78),Z1155,Z1155⟩,⟨(R u102 Z2086 102),Z5774,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u126 Z2983 126),Z7543,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z406,(R (R Z4436 u26 26) u90 90),Z406,Z406⟩,⟨Z1385,(R Z5232 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2276 107),Z6418,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z697 u16 16),Z4747,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1621 u93 93),(R (R (R Z5515 u26 26) u87 87) u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2529 49),Z6937,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z4948,Z1005,Z1005⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R Z5644 u26 26) u90 90),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨Z2819,(R Z7323 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z322,(R (R Z4204 u26 26) u90 90),Z322,Z322⟩,⟨Z1206,(R (R Z5114 u78 78) u87 87),Z1206,Z1206⟩,⟨Z2155,Z5815,Z2155,Z2155⟩,⟨(R u107 Z3037 107),Z7652,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4476,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1422,Z5268,Z1422,Z1422⟩,⟨(R u109 Z2326 109),Z6476,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3349⟩,⟨⟨Z776,Z4774,Z776,Z776⟩,⟨Z1665,(R Z5542 u87 87),Z1665,Z1665⟩,⟨(R u49 Z2591 49),(R Z7057 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3601⟩⟩,⟨⟨⟨Z164,(R Z3980 u78 78),Z164,Z164⟩,⟨(R Z1037 u92 92),(R (R Z4990 u26 26) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨(R u64 Z2848 64),(R Z7367 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z359,(R (R Z4262 u26 26) u90 90),Z359,Z359⟩,⟨(R u86 Z1238 86),(R (R Z5144 u78 78) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u43 Z2225 43),Z5982,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7771,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1522,(R Z5331 u87 87),Z1522,Z1522⟩,⟨Z2479,Z6759,Z2479,Z2479⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4822 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1768 102),(R Z5572 u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2651,Z7110,Z2651,Z2651⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27173 ok27173)
