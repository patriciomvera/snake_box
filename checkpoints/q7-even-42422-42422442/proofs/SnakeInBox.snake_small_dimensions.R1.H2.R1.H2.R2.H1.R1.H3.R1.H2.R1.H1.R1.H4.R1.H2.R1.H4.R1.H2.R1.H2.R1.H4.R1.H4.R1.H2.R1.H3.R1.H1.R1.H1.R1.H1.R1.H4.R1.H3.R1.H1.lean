import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 1004392885984198664) (lf 90117)) (node (lf 123708011454623) (lf 13087801408) (lf 91268994875406) (lf 123708011454623)) (node (lf 8560262142083443769540) (lf 1143997876692008984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 1135020364117164072) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 3359055) (lf 130856850292846) (lf 110511187370119)) (node (lf 59926403964965) (lf 954875282128011340) (lf 1062946279820984368) (lf 59926403964965)) (node (lf 62128917192781) (lf 13690830876) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 112162400469046) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927828394321764490) (lf 3277179) (lf 1062977070374420584) (lf 927828394321764490)) (node (lf 1466533) (lf 1116971880478474256) (lf 7231889380094826070054) (lf 1466533)) (node (lf 9076798002143725928598) (lf 1135043453861691420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8255332403) (lf 1008906378532044854) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910035) (lf 112163272884252) (lf 78074720927756) (lf 1677910035)) (node (lf 34638576148511) (lf 10200776728) (lf 127555295051826) (lf 34638576148511)) (node (lf 1843423) (lf 1144024267119116318) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 918844288031883328) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3162407) (lf 116009215295500) (lf 1335443)) (node (lf 1368227) (lf 864791194952532022) (lf 10738630676) (lf 1368227)) (node (lf 1679437) (lf 9298113859841822457880) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 112161729380396) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3539291) (lf 14966620196) (lf 10403029131)) (node (lf 130304007577771) (lf 1135030264486920288) (lf 1062963872007028816) (lf 130304007577771)) (node (lf 114912724066449) (lf 1135007169977434140) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503584177088541573222) (lf 16912449594) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10035389090457605734408) (lf 774708755769425936) (lf 720654014831771656) (lf 10035389090457605734408)) (node (lf 12819292339) (lf 116557896908816) (lf 8707655929791062081578) (lf 12819292339)) (node (lf 14564270233) (lf 900814494077648926) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 1135017069474971702) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 13087522846) (lf 6272631652368769122316) (lf 1253401)) (node (lf 175926223028272) (lf 8264852997332330070040) (lf 130855843250256) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 12214255656) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089087) (lf 8855446067257749012544) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 950350790370050062) (lf 13221568645)) (node (lf 126456052375714) (lf 131952334995514) (lf 747687708834709540) (lf 126456052375714)) (node (lf 130306155323589) (lf 927828389891653660) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 9371765739143089799212) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 1071972721602969648) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 9150269686876188377104) (lf 6494019616045590200356) (lf 26941055115281)) (node (lf 1990867) (lf 1008911876090232860) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 17047289982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 1098966279136378888) (lf 114910844559501)) (node (lf 2040001) (lf 1080943082922786832) (lf 127554758180906) (lf 2040001)) (node (lf 1810635) (lf 138549069316126) (lf 1810635) (lf 1810635)) (node (lf 16712130803) (lf 954868679756480570) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080595987) (lf 1597480) (lf 7010555458514021908492) (lf 2080595987)) (node (lf 125907840344261) (lf 774702702684110872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1116992771199516712) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1144046260170244208) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 950367283447365652) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 1008911880586788928) (lf 1062940782262845478) (lf 10994520700901422022666)) (node (lf 100948774286038799349235726) (lf 136347495235612) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 9150503889449974857772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3506545) (lf 1071972722542493758) (lf 1171471)) (node (lf 132504104607889) (lf 1143993478645252112) (lf 7674647265562168016932) (lf 132504104607889)) (node (lf 778263) (lf 1117004865827602460) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 138552693194836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 2684641308) (lf 8560081958509419560968) (lf 1220629)) (node (lf 8389091357) (lf 1117002668415320080) (lf 114361021104176) (lf 8389091357)) (node (lf 6241820749) (lf 1116979577060016158) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264484952) (lf 954876376337989690) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88521357615247) (lf 94568939208748) (lf 114358605185036) (lf 88521357615247)) (node (lf 15503843527) (lf 138548666662936) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 954868679756480552) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 9298276022413756923988) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 950363984107126792) (lf 1106053)) (node (lf 123708011454609) (lf 14228676692) (lf 97866064740366) (lf 123708011454609)) (node (lf 8560262142083443769480) (lf 8265006119719660945432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1117015860944044072) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 3375445) (lf 1826976) (lf 110511187435657)) (node (lf 3288703013) (lf 1144026463994478627) (lf 855781796473192498) (lf 3288703013)) (node (lf 114912858317001) (lf 16107044892) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 131953610063926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 3506557) (lf 15571083368) (lf 9346855575561)) (node (lf 16443138197) (lf 6715389541134645952528) (lf 8560081975002093977638) (lf 16443138197)) (node (lf 5973385241) (lf 819741997224230942) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 1144014369366425654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 123156241842204) (lf 7674512144379207122956) (lf 2080563219)) (node (lf 106115691372703) (lf 109961363554328) (lf 130854635290686) (lf 106115691372703)) (node (lf 1843297) (lf 8265096195010743402526) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 1080973874617516096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3522857) (lf 950363984375562252) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 1008913531129298998) (lf 93468420816916) (lf 10773096719422698307588)) (node (lf 59928551710733) (lf 9298239960631389061144) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 131952938975276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3440993) (lf 950367284655325222) (lf 11476787339)) (node (lf 97318390243469) (lf 1144046259834699888) (lf 1099005863165591656) (lf 97318390243469)) (node (lf 132506252353737) (lf 112155286781980) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 113262583201856) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697059469) (lf 13087408144) (lf 81372987424776) (lf 114908697059469)) (node (lf 12819292311) (lf 138548129792016) (lf 8560090984400371990570) (lf 12819292311)) (node (lf 1007709) (lf 8855211861385427648542) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 9298086854736732602422) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573011789929414664) (lf 878307491057238046) (lf 9002749775282748817420) (lf 10330573011789929414664)) (node (lf 12953460897) (lf 9371657641756916432920) (lf 130857453863016) (lf 12953460897)) (node (lf 942187) (lf 13690830888) (lf 942187) (lf 942187)) (node (lf 14093884494345342271550) (lf 9372026958916594040896) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 1062965520066510862) (lf 11074183301)) (node (lf 26940786663461) (lf 136352529055802) (lf 855774099891798052) (lf 26940786663461)) (node (lf 130305886822541) (lf 1116979577059786780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1008900880973905964) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3244397) (lf 14966718512) (lf 112709673787531)) (node (lf 62125695672337) (lf 79167521783824) (lf 8560054952304818077732) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 1144019866924613660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 136353133035596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844690577) (lf 878301993096364056) (lf 6493992579054663139336) (lf 114910844690577)) (node (lf 4228341811) (lf 900825488254566416) (lf 7674647272159237783600) (lf 4228341811)) (node (lf 1728715) (lf 900819991635869726) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 1135012667535654970) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 13086703656) (lf 8707655913298387664908) (lf 10671579275)) (node (lf 125908377247941) (lf 8264916047727113371672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 13422247976) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 9298239989218691383372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1071972719723921428) (lf 13355835527)) (node (lf 94569476931722) (lf 1116998271643877440) (lf 801734202898137130) (lf 94569476931722)) (node (lf 8781650092566125297862) (lf 819749693805658140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630434348) (lf 8265096202707324796972) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9961376916589078724614) (lf 3277173) (lf 1044951125180874820) (lf 9961376916589078724614)) (node (lf 1080969475564863632) (lf 711647909854298128) (lf 8707718976887310499876) (lf 1080969475564863632)) (node (lf 103367511432038938879508502) (lf 1008919572671741980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 138553498501216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190509573) (lf 1335324) (lf 8560145008904202862600) (lf 46731190509573)) (node (lf 8388976669) (lf 9150512881256066826256) (lf 127555160834096) (lf 8388976669)) (node (lf 6241755165) (lf 7527136360068471586846) (lf 6241755165) (lf 6241755165)) (node (lf 16712114409) (lf 1080980466318344250) (lf 16712114409) (lf 16712114409))) (node (node (lf 105014166282383) (lf 1008900885470511148) (lf 130851279847436) (lf 105014166282383)) (node (lf 110514274869385) (lf 900819991233216536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1144019866924613672) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 9372063005305799114848) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1044951121154342920) (lf 1597573)) (node (lf 1008911880453079184) (lf 16107724912) (lf 129751902421006) (lf 1008911880453079184)) (node (lf 5302214667) (lf 1008916277895102488) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 1135039055815114792) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 3490133) (lf 1004407181514620964) (lf 900803497552822404)) (node (lf 7315267629) (lf 1080980471888609364) (lf 11946688562) (lf 7315267629)) (node (lf 123709085573321) (lf 100059450884124) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 12885426234) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 3441023) (lf 1099009165123027054) (lf 44531361898505)) (node (lf 16443023509) (lf 9150359758868735950864) (lf 8560145025396877279270) (lf 16443023509)) (node (lf 15101272277) (lf 954849988058611742) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867109) (lf 8265006136212335362102) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 136350381572124) (lf 747685508469276684) (lf 10268893319)) (node (lf 105565935550622) (lf 1116976278524887064) (lf 129755526299716) (lf 105565935550622)) (node (lf 1585320401457348688) (lf 9371900839435329765406) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245805) (lf 8855355995265201438784) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 1044951121422778380) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 104463537258516) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 9372080980121890029592) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 819749694074175532) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3539297) (lf 14161330214) (lf 1155085)) (node (lf 792728653582860428) (lf 684626310882066448) (lf 15973220462) (lf 792728653582860428)) (node (lf 8855446076609906966728) (lf 131948912001052) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452495) (lf 136352327729216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97317584773263) (lf 878307490117713936) (lf 792721504474628104) (lf 97317584773263)) (node (lf 9076653868811560468630) (lf 8264961079325340647440) (lf 8560145027595900534826) (lf 9076653868811560468630)) (node (lf 1007699) (lf 100066161770526) (lf 1007699) (lf 1007699)) (node (lf 139104664461525) (lf 9371954895824997842998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805780629) (lf 954870333990141982) (lf 8560036924712169029644) (lf 10805780629)) (node (lf 614467) (lf 109961363652632) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 16107044904) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 927853686846767180) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 14966439950) (lf 1006706695)) (node (lf 57727649128487) (lf 139648916504634) (lf 1071946882005975076) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 100059182333980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 918844286689706028) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 3260783) (lf 1044951123972915250) (lf 112711552868493)) (node (lf 62126769446929) (lf 864770297587531792) (lf 7010555471708161441828) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 123158724870172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 123159127523406) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252850316) (lf 954870333587488792) (lf 6494001586253917896712) (lf 7674638256168252850316)) (node (lf 3959840795) (lf 8855301925681393827856) (lf 8707718983484380266544) (lf 3959840795)) (node (lf 1663131) (lf 9150404802561591132190) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 131954818023482) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164980977407000588) (lf 116561319460904) (lf 8707664920497642422284) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 100065759117336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 123151745237032) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 9150539936938691559502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3342661) (lf 122607358967856) (lf 1122313)) (node (lf 128654337392778) (lf 1144021520621748288) (lf 1044928582776586282) (lf 128654337392778)) (node (lf 8781650092016033906830) (lf 954857684640038940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 9371954890327439704108) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 3408249) (lf 14161576004) (lf 87420906365063)) (node (lf 11289668611578869858322) (lf 9371657637358869921808) (lf 114360215797796) (lf 11289668611578869858322)) (node (lf 2023641) (lf 1135023662652096540) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 139654083887216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108257235091) (lf 107214597963804) (lf 114358336749576) (lf 117108257235091)) (node (lf 1423205656265326620) (lf 9150666003643397701648) (lf 130853695766576) (lf 1423205656265326620)) (node (lf 16980386013) (lf 8855301933377975222302) (lf 16980386013) (lf 16980386013)) (node (lf 8523849851) (lf 1117015860944044090) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 1144021519279570988) (lf 792721504877281294) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 9371765728147973521432) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 123158724870184) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 9372081032898448162936) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1098994316682887176) (lf 1597575)) (node (lf 319523) (lf 16913031292) (lf 765699907515662356) (lf 319523)) (node (lf 13758980235) (lf 8265060162915189489688) (lf 13758980235) (lf 13758980235)) (node (lf 66527500754985) (lf 100067101294636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3424599) (lf 1044957720103157796) (lf 1006739467)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 1098982773421408318) (lf 59926403915789)) (node (lf 123709085573265) (lf 954863182198259740) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 14227767354) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 878285499884830736) (lf 5239505895649074839560) (lf 44533509398541)) (node (lf 30239992635415) (lf 9664151568) (lf 127554489745446) (lf 30239992635415)) (node (lf 15101272265) (lf 1144001175226744862) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798484) (lf 9371810780636921724982) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671546503) (lf 138551552344092) (lf 936836692819181580) (lf 10671546503)) (node (lf 1144019871287656606) (lf 86871619387416) (lf 127557308317776) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 9372026940224896368670) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105000128732) (lf 8265096213702441074752) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 14161117196) (lf 4630814725)) (node (lf 1368103) (lf 116561319460922) (lf 114359142055956) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 86865311154204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465800) (lf 8264961094718503436332) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 42333143965709) (lf 3260771) (lf 950367285326413872) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 684626312090026000) (lf 7674593222366639472676) (lf 1062944631225090188)) (node (lf 696403) (lf 109964048203804) (lf 696403) (lf 696403)) (node (lf 1144046262788374734) (lf 15034024032) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316510998665) (lf 1134986279256350736) (lf 936836692550746120) (lf 97316510998665)) (node (lf 12953510041) (lf 864770297587777552) (lf 107763548586026) (lf 12953510041)) (node (lf 1007643) (lf 116558836432926) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 9372080996614564446262) (lf 2023543) (lf 2023543))) (node (node (lf 7969714099905612644488) (lf 1144021518340046878) (lf 7010528436916257636364) (lf 7969714099905612644488)) (node (lf 1613893) (lf 1134990677302902808) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 100059450884136) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1080980472224153684) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 950356288330924052) (lf 4764852231)) (node (lf 57727112224777) (lf 918839888039215168) (lf 801732003874881574) (lf 57727112224777)) (node (lf 61028331806735) (lf 112155286634524) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 1117002670294368300) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 14161428530) (lf 7527046280383705464964)) (node (lf 11216124835161333628944) (lf 1008885487810871312) (lf 8707655926492527198244) (lf 11216124835161333628944)) (node (lf 729159) (lf 139651399532572) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 139651802185806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422773267) (lf 1135014318682636312) (lf 6494019600652427411464) (lf 3422773267)) (node (lf 4362559517) (lf 918844284810657808) (lf 107763951239216) (lf 4362559517)) (node (lf 6510321749) (lf 109961766453278) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 1008918473160097850) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 138551552344104) (lf 8707745985290935238668) (lf 10551960982613777399822)) (node (lf 12027736546106338197510) (lf 116558433779736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693605) (lf 139646432919592) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 9372081009808703979598) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 116011631378500) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 123158725681248) (lf 801737501433020464) (lf 26941055131661)) (node (lf 44535523155985) (lf 12214255644) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091621) (lf 9298276000423524368428) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124955783) (lf 3506553) (lf 1098994321514725456) (lf 113810124955783)) (node (lf 12282388627) (lf 109960826781712) (lf 129753378816036) (lf 12282388627)) (node (lf 1728663) (lf 1144037459110920220) (lf 1728663) (lf 1728663)) (node (lf 1085497268139327664) (lf 864791188308705334) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295441557) (lf 13422059548) (lf 134149546344456) (lf 14295441557)) (node (lf 69823350956091) (lf 9372062961325334003728) (lf 8707718984583891894322) (lf 69823350956091)) (node (lf 794719) (lf 1008916278297755678) (lf 794719) (lf 794719)) (node (lf 8523833403) (lf 1144046255204073530) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910169) (lf 548922) (lf 6272631653468280750094) (lf 106113677910169)) (node (lf 128106595131529) (lf 1008889885857628184) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 139651399532584) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 87970057707528) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 950350789967396872) (lf 155653)) (node (lf 106113677861009) (lf 1638595) (lf 8707628892800135020558) (lf 106113677861009)) (node (lf 7969930299079227113608) (lf 900825488791437336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1008922871206674472) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3408207) (lf 134154579869812) (lf 84122371432581)) (node (lf 3020251149) (lf 954875284275494988) (lf 1071953479075741744) (lf 3020251149)) (node (lf 53331750395921) (lf 13825064988) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 113261912113206) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927828394321764486) (lf 3391869) (lf 1071984268823871592) (lf 927828394321764486)) (node (lf 1466517) (lf 1134986279256391696) (lf 8560054953404329705510) (lf 1466517)) (node (lf 1777753) (lf 1144050653250650140) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 1080963973643714614) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 116559171977244) (lf 720657313635139596) (lf 2080579607)) (node (lf 69823216705591) (lf 819738698689249304) (lf 8560172060188781084734) (lf 69823216705591)) (node (lf 1827023) (lf 8855355976573503766558) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 927851487286640704) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597587) (lf 3211559) (lf 950350790235832332) (lf 1597587)) (node (lf 1400995) (lf 878307492667850806) (lf 6567788569145960087572) (lf 1400995)) (node (lf 59928820162635) (lf 8855446045267516456984) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282160193960349040680) (lf 113261241024556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3318163) (lf 950357389050527782) (lf 11476770955)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 13959954512) (lf 95119232770189)) (node (lf 132506252353741) (lf 1144014369366392860) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584176538450182222) (lf 17046683706) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 79724190736521) (lf 878296495001272336) (lf 6493893499862860808200) (lf 79724190736521)) (node (lf 12282388647) (lf 123154966773776) (lf 9002803834970951778346) (lf 12282388647)) (node (lf 16711884953) (lf 7527046288075924013086) (lf 16711884953) (lf 16711884953)) (node (lf 16980549875) (lf 1144024268729729078) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261021641035644936) (lf 819744752982736926) (lf 6493992581253686394892) (lf 1261021641035644936)) (node (lf 12953575601) (lf 8855148807692109463576) (lf 134154378182736) (lf 12953575601)) (node (lf 843877) (lf 475176) (lf 843877) (lf 843877)) (node (lf 14093884496544902529118) (lf 9298167925027583557696) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 950357387439915022) (lf 10000375941)) (node (lf 126455045701766) (lf 131948912074810) (lf 765702107344224292) (lf 126455045701766)) (node (lf 114912724033677) (lf 954849988058529820) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 109962705977388) (lf 8255299691) (lf 8255299691))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 1098994319367241776) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 9297843639466133225488) (lf 6567806592340562624548) (lf 62125695672361)) (node (lf 1728659) (lf 1080969471201902620) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 113263388508236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97317584773257) (lf 89620398538776) (lf 10738532360) (lf 97317584773257)) (node (lf 2039961) (lf 1116971880478621712) (lf 129753781469226) (lf 2039961)) (node (lf 2056413) (lf 139648580960286) (lf 2056413) (lf 2056413)) (node (lf 17114800375) (lf 1008911876090232890) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595979) (lf 107214597963816) (lf 7231916387398939181068) (lf 2080595979)) (node (lf 112713432342661) (lf 900814493674995736) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1135007169977434152) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1135043458961997944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 950373880517230612) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 1008913531800387648) (lf 1098969579281874982) (lf 10994736881380184383522)) (node (lf 100949364644900102929465358) (lf 138546786926620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 9371864818334892130348) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3178869) (lf 1099000917376532542) (lf 17043571204107)) (node (lf 105564995944592) (lf 711647908646338576) (lf 8707664933691781955620) (lf 105564995944592)) (node (lf 974919) (lf 1135019264605519900) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 139652204838996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944596496403) (lf 10939072540) (lf 8707655911099364409352) (lf 15944596496403)) (node (lf 4362444829) (lf 1135017066924834832) (lf 8707908134668730171440) (lf 4362444829)) (node (lf 8389369941) (lf 1134993975837933598) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988130267224) (lf 1080977167783411770) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 105014166282395) (lf 107213926907948) (lf 127552744914956) (lf 105014166282395)) (node (lf 13893165191) (lf 139648178307096) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1008911876090232872) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9372081013107238862932) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1004407179635572744) (lf 1138821)) (node (lf 864779649745617040) (lf 15033172003) (lf 104463134605326) (lf 864779649745617040)) (node (lf 8560262142083443753096) (lf 8855301930079440338968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 1135030259721961512) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 3391829) (lf 950350791846445092) (lf 684626317392527492)) (node (lf 26941055082509) (lf 1144026468625399884) (lf 1044932980823097394) (lf 26941055082509)) (node (lf 123709085573325) (lf 16643981340) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 136351656640566) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854093) (lf 3359103) (lf 1071986467847127148) (lf 26939175854093)) (node (lf 1351829) (lf 774698304637599760) (lf 96768163708966) (lf 1351829)) (node (lf 8120967257) (lf 86865311236126) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 900825490804703286) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 123151745310748) (lf 8707529812508821061644) (lf 3691241495)) (node (lf 140200686117047) (lf 954846689523630104) (lf 8560226106682844512324) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 8855392005370522796062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615733) (lf 1135017070146060352) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 1004407179904008204) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 1080971125167358006) (lf 8707655917696434176020) (lf 10773348923201055662114)) (node (lf 59928820162629) (lf 9372026936926361485336) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 136350985551916) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3473761) (lf 1044951123167608870) (lf 11476885643)) (node (lf 130304007577765) (lf 1144052856904466556) (lf 15570567272) (lf 130304007577765)) (node (lf 123709085524113) (lf 113254932627484) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 116561118134336) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417992841) (lf 878301992559493136) (lf 738678308946083848) (lf 88520417992841)) (node (lf 12282290327) (lf 139647641436176) (lf 8707664936990316838954) (lf 12282290327)) (node (lf 761883) (lf 9150359766565317345310) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 9150539923744552026166) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1261056275853262856) (lf 109962102816798) (lf 90169349013516) (lf 1261056275853262856)) (node (lf 106115624206496) (lf 10200875032) (lf 130857722298476) (lf 106115624206496)) (node (lf 942115) (lf 13825065000) (lf 942115) (lf 942115)) (node (lf 115457101795695841518534718) (lf 9298276011418640646208) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 1098994317085540366) (lf 13221666949)) (node (lf 22542605918217) (lf 138546787074083) (lf 936838893184614436) (lf 22542605918217)) (node (lf 130306960629901) (lf 1134993975837704220) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 1080958476085575724) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 3260781) (lf 950363986925699122) (lf 112711552835723)) (node (lf 35737416572945) (lf 9663905808) (lf 8707628904894762926116) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 112163608428572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 138552156323916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6493974569610265067656) (lf 878307490654584856) (lf 8560027915313891016712) (lf 6493974569610265067656)) (node (lf 4228341803) (lf 7527136352371890192400) (lf 8707664940288851722288) (lf 4228341803)) (node (lf 2056403) (lf 7600878300367170224158) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1144019866924613690) (lf 16577880247) (lf 16577880247))) (node (node (lf 86871821664394) (lf 105564055535656) (lf 9002803818478277361676) (lf 86871821664394)) (node (lf 117111747289221) (lf 9150359763266782461976) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 112155286781992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 9298276018015710412876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1098994317488193556) (lf 11208417415)) (node (lf 128654404575394) (lf 1135012670153392192) (lf 855777398426681386) (lf 128654404575394)) (node (lf 8191291231262545068174) (lf 94561892663324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 8855446056262632734764) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9961593089371192508422) (lf 3309941) (lf 1062965523690389572) (lf 9961593089371192508422)) (node (lf 131954281685136) (lf 8855148803294062952464) (lf 104464611000356) (lf 131954281685136)) (node (lf 1777875) (lf 1117005965339246620) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 139653010145376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981046450943836164) (lf 548892) (lf 104462731952136) (lf 10182981046450943836164)) (node (lf 1423172670513840156) (lf 8855446040869469945872) (lf 8781713125362212110384) (lf 1423172670513840156)) (node (lf 8389369885) (lf 7600923336363444011038) (lf 8389369885) (lf 8389369885)) (node (lf 16712016089) (lf 1117009263874179130) (lf 16712016089) (lf 16712016089))) (node (node (lf 105014032031887) (lf 1008913530458210348) (lf 134149814779916) (lf 105014032031887)) (node (lf 128107132035271) (lf 8264961083723387158552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 112163608428584) (lf 15906676933) (lf 15906676933)) (node (lf 3358995) (lf 9298276037806919712880) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1044957718224109576) (lf 1138823)) (node (lf 8265006124671624741008) (lf 16644595832) (lf 130851414065166) (lf 8265006124671624741008)) (node (lf 99740291179273090748661770) (lf 1080973871933161496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 1135043453861691432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803498022609030) (lf 3539285) (lf 950367284521107492) (lf 900803498022609030)) (node (lf 59926672416781) (lf 1117009268907638868) (lf 1044939577892864062) (lf 59926672416781)) (node (lf 132505178595529) (lf 864791188308672540) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368015970476) (lf 1638458) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44533509398543) (lf 3473791) (lf 15972810835) (lf 44533509398543)) (node (lf 134152365310100) (lf 9297933711458680799248) (lf 8560172046994641551398) (lf 134152365310100)) (node (lf 14564368585) (lf 1008893184392364062) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 8855301946572114755638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 136352529055772) (lf 765699906978791436) (lf 12282175639)) (node (lf 139650863194294) (lf 1134990677302804504) (lf 8707908152260916215888) (lf 139650863194294)) (node (lf 1585320401457315920) (lf 8855446048566051340318) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 9298077853035035983936) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 1062965519932293132) (lf 4630618117)) (node (lf 11611185285) (lf 1144021519950659638) (lf 107762072190996) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 86864103194652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 900819992575393836) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3162467) (lf 14966636582) (lf 15944059559947)) (node (lf 1062946280693907620) (lf 6346364587667236257808) (lf 16375873652) (lf 1062946280693907620)) (node (lf 8855378520966094717072) (lf 136347495383068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372026984762366017742) (lf 138551351017536) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114909770817679) (lf 109964250185744) (lf 801728703729385480) (lf 114909770817679)) (node (lf 1581239) (lf 9150404794865009737744) (lf 8707718980185845383210) (lf 1581239)) (node (lf 679963) (lf 10603675678) (lf 679963) (lf 679963)) (node (lf 16980549861) (lf 9298239977124063477814) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 1080971123556745246) (lf 8707610877302113878028) (lf 10268876937)) (node (lf 1614019) (lf 1008889885857480728) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 16643981352) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 1080976074177642572) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 116009215361044) (lf 2617319431)) (node (lf 57727112241161) (lf 139651063988282) (lf 11007164452) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 3892641820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 927851485944463404) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3285391) (lf 1062965522482430002) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 109960826683408) (lf 7231916400593078714404) (lf 11215908654132547092496)) (node (lf 9003002018649834406036) (lf 131954818023452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 131955220676686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850312) (lf 1008913529116033048) (lf 6567788562548890320904) (lf 7674638256168252850312)) (node (lf 8254873651) (lf 9150449830861283524624) (lf 104465416306736) (lf 8254873651)) (node (lf 2056347) (lf 9297978755151535980574) (lf 2056347) (lf 2056347)) (node (lf 9372063017957968363702) (lf 136352864600122) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 138546786926627) (lf 8560145011103226118156) (lf 1302559)) (node (lf 8412670170696942895236) (lf 10201022488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 131948912001064) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9298239990318203011150) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 116010423418930) (lf 13745036271623)) (node (lf 1417261) (lf 112163609403468) (lf 1062942981286101034) (lf 1417261)) (node (lf 1712209) (lf 1008900880973791260) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 9150666019036560490540) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113809185431687) (lf 3424633) (lf 1044951125986181200) (lf 113809185431687)) (node (lf 11289920815357227327522) (lf 9664004112) (lf 8707908128071660404772) (lf 11289920815357227327522)) (node (lf 1777815) (lf 1080987063388209180) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 138555109113976) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 10939219996) (lf 8707908112678497615880) (lf 14295408787)) (node (lf 1564735) (lf 9298239956233342550032) (lf 134152230699056) (lf 1564735)) (node (lf 14832804045) (lf 9298023791147809767454) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 1144037459110920250) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 13087719478) (lf 801728704132038670) (lf 8191210140627843072142)) (node (lf 114912455598217) (lf 109961363800088) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 131954818023464) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 950336496316022792) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 14161084424) (lf 1204363)) (node (lf 352291) (lf 17047249022) (lf 792721505279934484) (lf 352291)) (node (lf 15772278987) (lf 8855355973274968883224) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642341) (lf 11543199788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3359067) (lf 1062965521542905892) (lf 2885787659)) (node (lf 7315234829) (lf 1080987066810892384) (lf 12751994942) (lf 7315234829)) (node (lf 132505178595473) (lf 1008906378532012060) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574827) (lf 15033172026) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 44533509398537) (lf 89619861569552) (lf 720652915320127496) (lf 44533509398537)) (node (lf 11437512784544503578646) (lf 105562780467216) (lf 6567833617236861780010) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 94568603549726) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250566740) (lf 1008916279908368438) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282224791) (lf 139648916504604) (lf 1044923083876270092) (lf 12282224791)) (node (lf 139650796011678) (lf 711652307900809240) (lf 8781713142954398154832) (lf 139650796011678)) (node (lf 8302034753247350751392) (lf 9298275992726942973982) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139105000063196) (lf 8855392024062220468288) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 950340894765252622) (lf 9463472261)) (node (lf 10846928731713944436742) (lf 123156241842234) (lf 127553281785876) (lf 10846928731713944436742)) (node (lf 100344827939109294114897932) (lf 864777994168942620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621449416) (lf 8855256905078282829868) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 42334217707533) (lf 3309923) (lf 950373882396278832) (lf 42334217707533)) (node (lf 1062946280693858444) (lf 7526956208386795044880) (lf 8560036937906308562980) (lf 1062946280693858444)) (node (lf 679955) (lf 918839882200645660) (lf 679955) (lf 679955)) (node (lf 1144046262788341966) (lf 16107765872) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114908697043081) (lf 1135014318145765392) (lf 1044923083607834632) (lf 114908697043081)) (node (lf 16711688375) (lf 109960826929168) (lf 8707800044979138199594) (lf 16711688375)) (node (lf 104576584825608356753915930) (lf 123155906297886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 109964048203834) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 327715) (lf 8707628891700623392780) (lf 1269787)) (node (lf 11953940561512599404548) (lf 1143997876691861528) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 864791188308672552) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1144030867007455316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 950357387842568212) (lf 4765048839)) (node (lf 57727649128457) (lf 918841539252813888) (lf 882796797167697958) (lf 57727649128457)) (node (lf 61028197556295) (lf 116553870016540) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 1144024268058640428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401546) (lf 3441009) (lf 1004410481794383934) (lf 918828891648401546)) (node (lf 106114751766673) (lf 1080943082922541072) (lf 9002803831672416895012) (lf 106114751766673)) (node (lf 974937) (lf 954875276826345500) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 123159530176596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82814444134824463330082835) (lf 1144021517937393688) (lf 8560054936911655288840) (lf 82814444134824463330082835)) (node (lf 8389140539) (lf 927851484065415184) (lf 8560226095687728234544) (lf 8389140539)) (node (lf 6510321741) (lf 954849988058759198) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264583272) (lf 1080976068271767610) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10551960982613777367054) (lf 11544059948) (lf 107761535320076) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 123155503644696) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 109964048203816) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 9150593983432754987092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098481635332) (lf 3440973) (lf 116012436684880) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 131954818703472) (lf 855780696961564720) (lf 59926672416811)) (node (lf 62128917192783) (lf 475164) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 12214288438) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 711647915559436422) (lf 3539321) (lf 14161674320) (lf 711647915559436422)) (node (lf 16308953267) (lf 918813493921382416) (lf 130852890460196) (lf 16308953267)) (node (lf 2023623) (lf 1117024657037197340) (lf 2023623) (lf 2023623)) (node (lf 1990771) (lf 109963377066038) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 13423108124) (lf 720654015100207116) (lf 14295408773)) (node (lf 35738356211743) (lf 9372080975723843518480) (lf 104465550524466) (lf 35738356211743)) (node (lf 778319) (lf 1080973872335814686) (lf 778319) (lf 778319)) (node (lf 114248139091603013227069498) (lf 1135043453861691450) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 123705863954585) (lf 1597498) (lf 6493992582353198022670) (lf 123705863954585)) (node (lf 128107668971721) (lf 1080947480969297944) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 1117004865827602472) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 116009215262728) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 950356287525617672) (lf 155659)) (node (lf 123705863905425) (lf 13691805772) (lf 7674638246268285353998) (lf 123705863905425)) (node (lf 8560226109437932765320) (lf 7527136356769936703512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1080980466318344232) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499205) (lf 3457359) (lf 1310803) (lf 110510650499205)) (node (lf 7315234859) (lf 1117004870861127756) (lf 1098975076840013872) (lf 7315234859)) (node (lf 62127843418129) (lf 14227767324) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 116560447045686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394254614662) (lf 3416479) (lf 1099005866588143720) (lf 927828394254614662)) (node (lf 2007219) (lf 1143993478645350416) (lf 8707628905994274553894) (lf 2007219)) (node (lf 6510288981) (lf 1144052852273938460) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 1116992771199549494) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 116561319460892) (lf 6493920523659648335884) (lf 1677910023)) (node (lf 69823216705567) (lf 83566776254488) (lf 127556100358206) (lf 69823216705567)) (node (lf 2089183) (lf 9150503881753393463326) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 954873085050912832) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 950356287794053132) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918841538581725238) (lf 7010510426915794632724) (lf 1466531)) (node (lf 59928551710789) (lf 9150593950447406153752) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 116559775957036) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3375457) (lf 950363986120392742) (lf 13624254603)) (node (lf 130303739125925) (lf 1117024662070427760) (lf 1062977066146562152) (lf 130303739125925)) (node (lf 123709085556881) (lf 105557411708956) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735787) (lf 13423345728) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417992845) (lf 9663963152) (lf 78074452492296) (lf 88520417992845)) (node (lf 16577388723) (lf 131951059927056) (lf 96768432144426) (lf 16577388723)) (node (lf 761939) (lf 7600833264370896437278) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 9298077847537477845046) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573011789929414664) (lf 878301993499017246) (lf 6567779557548658819084) (lf 10330573011789929414664)) (node (lf 12953575585) (lf 9150296712871999160344) (lf 8781713156148537688168) (lf 12953575585)) (node (lf 876645) (lf 12885426216) (lf 876645) (lf 876645)) (node (lf 14093884496544902398014) (lf 9371954901322555981888) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 950363984509779982) (lf 11074117765)) (node (lf 1035927981061849222) (lf 131954482479162) (lf 792723705108496420) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 1008893184392282140) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 918828887084318764) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 11811840048) (lf 81000834017453136196747268)) (node (lf 35737416605713) (lf 9371630615761105649680) (lf 7010528450110397169700) (lf 35737416605713)) (node (lf 1744981) (lf 1116998268757737500) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 116561923440716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817673) (lf 107212584583192) (lf 6125057697579801018376) (lf 114909770817673)) (node (lf 16711688345) (lf 1134986279256539152) (lf 130853293113386) (lf 16711688345)) (node (lf 1810587) (lf 819741997492781086) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 1080969471201902650) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959676955) (lf 3892641827) (lf 7674638245168773726220) (lf 3959676955)) (node (lf 125908377215173) (lf 7527046284777389129752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1144014369366392872) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1144050658216755320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1044951121959649300) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 1080969474624847936) (lf 11141382182) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 139646432772124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 9150512896649229615148) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 17043571204103) (lf 3195253) (lf 14966833214) (lf 17043571204103)) (node (lf 131954281685164) (lf 86871082516496) (lf 97867541135396) (lf 131954281685164)) (node (lf 581655) (lf 1144026463994478620) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 131956428636256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074131) (lf 4496621596) (lf 96766150443016) (lf 46730922074131)) (node (lf 8389140525) (lf 1144024266179592208) (lf 8781695110963702595632) (lf 8389140525)) (node (lf 6241820701) (lf 1144001175226892318) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 1144027563506122810) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521357582479) (lf 918828892922937388) (lf 9003074034455920082956) (lf 88521357582479)) (node (lf 114912455614661) (lf 819738698957897752) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1080969471201902632) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 9298240000213807661152) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 950367282642059272) (lf 1204357)) (node (lf 1008894837821472912) (lf 15033172035) (lf 107761669537806) (lf 1008894837821472912)) (node (lf 5302231115) (lf 9371810764144247308312) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1144037459110920232) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 950357388916310052) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 954876381639639118) (lf 1062947379332612146) (lf 59926672416805)) (node (lf 132505178595533) (lf 16912449564) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 138550679928886) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898509) (lf 3383707) (lf 1099008065611399276) (lf 44531361898509)) (node (lf 2007205) (lf 8264916043329066860560) (lf 7674647266661679644710) (lf 2007205)) (node (lf 6510288921) (lf 109961766305822) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867123) (lf 7527136373262611120182) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 123158389325852) (lf 81373255860236) (lf 10268893331)) (node (lf 140200686117023) (lf 1008889885857382424) (lf 8707800059272789360708) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 9150539910550412492830) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389566573) (lf 1144024269400817728) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 950367282910494732) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1116999922186387510) (lf 96766955749396) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 9298275989428408090648) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 138550008840236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3490145) (lf 1062965521677123622) (lf 13624500363)) (node (lf 130304007577741) (lf 684626310076760080) (lf 1071986464424575084) (lf 130304007577741)) (node (lf 132505178546321) (lf 116553870163996) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 123158187999296) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 89619861815312) (lf 747685508200841224) (lf 97316511015049)) (node (lf 16577388711) (lf 819734300911386640) (lf 97867943788586) (lf 16577388711)) (node (lf 778315) (lf 9297933719155262193694) (lf 778315) (lf 778315)) (node (lf 16712114405) (lf 9298113876334496874550) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261056275853246472) (lf 109964250300446) (lf 6272640659568023879692) (lf 1261056275853246472)) (node (lf 565315) (lf 819738698689347608) (lf 134156257230956) (lf 565315)) (node (lf 106994141370981130044981282) (lf 14227767336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889919) (lf 9372062987713613070400) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 9530138638) (lf 13221798021)) (node (lf 57727112241189) (lf 138549404860474) (lf 1044925284241702948) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 1144001175226662940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1116987273641410604) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3309933) (lf 1004407182454145074) (lf 95117487743109)) (node (lf 62126769446953) (lf 819734300642738192) (lf 93469494558756) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 113263120072732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 139651667968076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674566190327676371080) (lf 109964250251288) (lf 8707601867903835865096) (lf 7674566190327676371080)) (node (lf 8254906427) (lf 7600923328666862616592) (lf 97868346441776) (lf 8254906427)) (node (lf 1728667) (lf 7822239229252087496734) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 116561655005242) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378261) (lf 13423108136) (lf 96766418878476) (lf 1946378261)) (node (lf 8412670172896167502018) (lf 9297933715856727310360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 113254932627496) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9372081008709192351820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 14161182740) (lf 13356032135)) (node (lf 1053936882281627786) (lf 1135014321366990912) (lf 882798996190953514) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 109962705862684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623227781164) (lf 9150593961442522431532) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 87420906365067) (lf 3252619) (lf 1071972722945146948) (lf 87420906365067)) (node (lf 1466419) (lf 9150296708473952649232) (lf 8560226089090658467876) (lf 1466419)) (node (lf 1827033) (lf 1008922871206674460) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 136355548954736) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981046451145187332) (lf 1597468) (lf 107761266884616) (lf 10182981046451145187332)) (node (lf 1423205656265441324) (lf 9150593946049359642640) (lf 9003074054247129382960) (lf 1423205656265441324)) (node (lf 15101305045) (lf 7822284265248361283614) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 1144030862041055290) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191075032088930599054) (lf 1135014320024813612) (lf 81373390077966) (lf 8191075032088930599054)) (node (lf 114912455614601) (lf 9150404799263056248856) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 113263120072744) (lf 15906676901) (lf 15906676901)) (node (lf 3391763) (lf 9372063014101892137072) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1062965519663857672) (lf 1204359)) (node (lf 1008911880453030032) (lf 16912769148) (lf 738678309751390228) (lf 1008911880453030032)) (node (lf 13893214411) (lf 1117002668952191000) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1144050653250650152) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609028) (lf 3359063) (lf 950373881590972452) (lf 900803498022609028)) (node (lf 3020201997) (lf 1135023665269669972) (lf 1062953976402378814) (lf 3020201997)) (node (lf 114912858284177) (lf 109963377033244) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298226494919463764140) (lf 13690830906) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175837705) (lf 3506559) (lf 15973638254) (lf 26939175837705)) (node (lf 1499191) (lf 9371720687753653223440) (lf 8560226090190170095654) (lf 1499191)) (node (lf 16711885013) (lf 1116979577059868702) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 9150449851752004452406) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 138549404860444) (lf 792721504743063564) (lf 10671546515)) (node (lf 1144019871287656606) (lf 1143997876691763224) (lf 8781695128555888640080) (lf 1144019871287656606)) (node (lf 123709890896033) (lf 9371954882630858309662) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703836) (lf 7822347334334842257472) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 1071972719187050508) (lf 2483200005)) (node (lf 15369347237) (lf 105564055535674) (lf 8560226080294565445652) (lf 15369347237)) (node (lf 100344237589254090412032012) (lf 10603446300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 7527091331768779194412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 15944059559941) (lf 3195235) (lf 14161362986) (lf 15944059559941)) (node (lf 8707655931444491223180) (lf 83572547584016) (lf 6272640672762163413028) (lf 8707655931444491223180)) (node (lf 8855446076609906966672) (lf 138546787074076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144046262788374758) (lf 139650862661696) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114910844559503) (lf 918841536031588368) (lf 855771899257929736) (lf 114910844559503)) (node (lf 1499289) (lf 9297978747454954586128) (lf 9002866885365735079978) (lf 1499289)) (node (lf 1007691) (lf 105563719991326) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 9298276005921082507318) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780617) (lf 1134996726899245086) (lf 6494019602851450667020) (lf 10805780617)) (node (lf 1630403) (lf 1080947480969150488) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 16912449576) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 1135019269706186828) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 950349691261059092) (lf 4764803079)) (node (lf 26940786647049) (lf 109964049014848) (lf 765703206855852070) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 105557411561500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1008916279237279788) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3342703) (lf 1071972721737187378) (lf 774698310208405636)) (node (lf 11216124835161333661736) (lf 918813493921284112) (lf 7674638258362913259556) (lf 11216124835161333661736)) (node (lf 9002984002601856041108) (lf 136352864600092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 136353267253326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252833928) (lf 1080971123154092056) (lf 8560036922513145774088) (lf 7674638256168252833928)) (node (lf 34638576115755) (lf 9298023783451228373008) (lf 8560172052492199690288) (lf 34638576115755)) (node (lf 9224371956932425629850) (lf 9371765731446508404766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 138551887888442) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 138549404860456) (lf 8707718963693170966540) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 105563317338136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 136347495383080) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 9298276019115222040654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 122607493185586) (lf 13745036271621)) (node (lf 26941055131685) (lf 113263121031246) (lf 1098971778305130538) (lf 26941055131685)) (node (lf 53331750412365) (lf 1080958476085461020) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 9298239971626505338924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124972175) (lf 3449251) (lf 1062965524495695952) (lf 113810124972175)) (node (lf 11289920813158002606098) (lf 79168729841680) (lf 8781695104366632828964) (lf 11289920813158002606098)) (node (lf 1728711) (lf 1117015860944044060) (lf 1728711) (lf 1728711)) (node (lf 1085498367919390896) (lf 139654620758136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876933) (lf 105564055535644) (lf 127552476479496) (lf 10268876933)) (node (lf 35738356244535) (lf 9372026932528314974224) (lf 7674701316454277955634) (lf 35738356244535)) (node (lf 16980353237) (lf 9371810767442782191646) (lf 16980353237) (lf 16980353237)) (node (lf 8523833459) (lf 1117024657037197370) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140077751713934) (lf 475171) (lf 855771899660582926) (lf 8191210140077751713934)) (node (lf 128107668906181) (lf 918817891968040984) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 136352864600104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 950337595827666952) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 14966390792) (lf 1335435)) (node (lf 417827) (lf 100066497347638) (lf 801728704534691860) (lf 417827)) (node (lf 13893197963) (lf 8265096191712208519192) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 105564659515436) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885804043) (lf 3391835) (lf 1098994318561935396) (lf 2885804043)) (node (lf 97318390292645) (lf 1080987068958376032) (lf 13154648132) (lf 97318390292645)) (node (lf 123709085556937) (lf 1080963973643681820) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574823) (lf 16107044922) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10035389090457605750796) (lf 107212047613968) (lf 6493884492663606050824) (lf 10035389090457605750796)) (node (lf 11437512780695877238806) (lf 13422952464) (lf 7674638261661448142890) (lf 11437512780695877238806)) (node (lf 15101272217) (lf 6715389548831227346974) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028083) (lf 1080973873946427446) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 139651063988252) (lf 1098966279404814348) (lf 12282159239)) (node (lf 1581121) (lf 7084261376612771282968) (lf 9003074071839315427408) (lf 1581121)) (node (lf 1013431976714764448) (lf 9372062969021915398174) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 9298113881832055013440) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 122606285078542) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 123158389325882) (lf 129752305074196) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 109961766223900) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 9150404810258172526636) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 3342691) (lf 1044951123838697520) (lf 42334217805837)) (node (lf 1450033) (lf 8264825971336519286800) (lf 8707610890496253411364) (lf 1450033)) (node (lf 1745107) (lf 927847081589604380) (lf 1745107) (lf 1745107)) (node (lf 1144045712696983758) (lf 16644636792) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97317584773261) (lf 1144021517400522768) (lf 1062937482117349384) (lf 97317584773261)) (node (lf 16711606425) (lf 918813493921529872) (lf 114360618450986) (lf 16711606425)) (node (lf 1827037) (lf 131951999451166) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 918839882200645690) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080612379) (lf 1335336) (lf 9002776796880513089548) (lf 2080612379)) (node (lf 11953940565910645915652) (lf 94568200896536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 109963377033256) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1117015866312949856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 950363984912433172) (lf 9597689991)) (node (lf 10920940892388331913224) (lf 927847087293972544) (lf 936839992696242214) (lf 10920940892388331913224)) (node (lf 61028197523471) (lf 123151745089564) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 8265060173910305767468) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3457393) (lf 1044951124778221630) (lf 918828891447050372)) (node (lf 132504104607917) (lf 1116971880478375952) (lf 96768029491236) (lf 132504104607917)) (node (lf 729111) (lf 1008918473160097820) (lf 729111) (lf 729111)) (node (lf 132507192107217) (lf 131955623329876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 89620801110044) (lf 7010555456314998652936) (lf 10403094675)) (node (lf 3959791645) (lf 954873081829687312) (lf 8707800048277673082928) (lf 3959791645)) (node (lf 8389402717) (lf 1008893184392511518) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583256) (lf 1117004865827602490) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86441664369572064459407374) (lf 819749693805658147) (lf 8560226075896518934540) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 131951596797976) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 918839882200645672) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 9298239993616737894484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 84122371432583) (lf 3457357) (lf 127557510103144) (lf 84122371432583)) (node (lf 3020251173) (lf 138551888470140) (lf 882802294725836848) (lf 3020251173)) (node (lf 53331750412305) (lf 12885426204) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 105565330604086) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 14966980688) (lf 7600770206283894702214)) (node (lf 16308920467) (lf 1008885487810969616) (lf 6494019617145101828134) (lf 16308920467)) (node (lf 1630359) (lf 1135039055815114780) (lf 1630359) (lf 1630359)) (node (lf 7852679219) (lf 918834384642457654) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 13423370268) (lf 6493893502061884063756) (lf 954846693886673028)) (node (lf 69823350956087) (lf 711652306021744664) (lf 8560226096787239862322) (lf 69823350956087)) (node (lf 1040479) (lf 1117002669354844190) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 1144050653250650170) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910161) (lf 12886237248) (lf 8707601871202370748430) (lf 106113677910161)) (node (lf 119311039013001) (lf 1116976278525132824) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 1135019264605519912) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 87970057805832) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 950357387037261832) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 13826023502) (lf 96766553096206) (lf 123708011454617)) (node (lf 8560262138234951729288) (lf 7822284261949826400280) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1135023662652096552) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 3539279) (lf 1728672) (lf 110511187370117)) (node (lf 59926403964941) (lf 1135019269370642508) (lf 11812470832) (lf 59926403964941)) (node (lf 62128917192721) (lf 15033171996) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 123157516910646) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 3441021) (lf 15570985064) (lf 1187857)) (node (lf 16443138213) (lf 94567664025616) (lf 7674638259462424887334) (lf 16443138213)) (node (lf 8120901717) (lf 10603528222) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 1135007169977466934) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 123151745048604) (lf 6567707499954620760076) (lf 3691192343)) (node (lf 69823216672799) (lf 864774695634042904) (lf 129755123646526) (lf 69823216672799)) (node (lf 1826975) (lf 9371864810638310735902) (lf 1826975) (lf 1826975)) (node (lf 1144052860663513322) (lf 1008916280579457088) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 872488965) (lf 3326247) (lf 950357387305697292) (lf 872488965)) (node (lf 1351717) (lf 954870335600754742) (lf 7010528441314304147476) (lf 1351717)) (node (lf 42336231399437) (lf 9371954879332323426328) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 123156845821996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3408225) (lf 1004407181648838694) (lf 10403045515)) (node (lf 130303739125901) (lf 1135039060579942512) (lf 1071984265401319528) (lf 130303739125901)) (node (lf 132505178579089) (lf 13422247964) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 112163071557696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 97316511015053) (lf 9664225296) (lf 720657313366704136) (lf 97316511015053)) (node (lf 12819292327) (lf 136349106503696) (lf 7674647268860702900266) (lf 12819292327)) (node (lf 761931) (lf 8264916051025648255006) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 9371864823832450269238) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056275853262868) (lf 864780749256523806) (lf 8707601870102859120652) (lf 1261056275853262868)) (node (lf 106115691323553) (lf 9297870665461944008728) (lf 129757942218856) (lf 106115691323553)) (node (lf 876647) (lf 1638440) (lf 876647) (lf 876647)) (node (lf 14093884496544365527102) (lf 9298239982621621616704) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 950367283044712462) (lf 13221601413)) (node (lf 1035927981061849222) (lf 136350381572154) (lf 801730904363253796) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 1080950779503951900) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 954857684640153644) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 3195245) (lf 14161412144) (lf 95117487743115)) (node (lf 62126769446957) (lf 711647907975233552) (lf 7674611236765148987428) (lf 62126769446957)) (node (lf 64327135043605) (lf 1135012667535654940) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 123158993305676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559497) (lf 13087473688) (lf 6272631650169745866760) (lf 114910844559497)) (node (lf 136352328237208) (lf 1143993478645497872) (lf 134151828045866) (lf 136352328237208)) (node (lf 2056415) (lf 7084369466302363254814) (lf 2056415) (lf 2056415)) (node (lf 16712130743) (lf 1116998268757737530) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 10939220008) (lf 8560081960708442816524) (lf 10671579283)) (node (lf 117111478853765) (lf 7822194189957278826520) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 105557411708968) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 1144052857240010876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1062965520469164052) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 1080971125838446656) (lf 792727003643379754) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 11543085084) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 9371873825534146887724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789811215) (lf 3228021) (lf 950373883738456132) (lf 43432789811215)) (node (lf 131953275011216) (lf 6715326490739862650896) (lf 8560145024297365651492) (lf 131953275011216)) (node (lf 974871) (lf 954876376337989660) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 136354475212896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 13086556188) (lf 8560090965708674318344) (lf 46731190542357)) (node (lf 8389140509) (lf 9150503874056812068880) (lf 9003056039848619868208) (lf 8389140509)) (node (lf 8389369933) (lf 900825489194090526) (lf 8389369933) (lf 8389369933)) (node (lf 16712130793) (lf 1008922871206674490) (lf 16712130793) (lf 16712130793))) (node (node (lf 105014166282391) (lf 918841537910636588) (lf 129751768203276) (lf 105014166282391)) (node (lf 128106595147973) (lf 7084369463003828371480) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 1135012667535654952) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 9372026976508780085344) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 950373879711924232) (lf 1335429)) (node (lf 1008911880453079192) (lf 15033983072) (lf 114358739402766) (lf 1008911880453079192)) (node (lf 7181279307) (lf 954873082366558232) (lf 7181279307) (lf 7181279307)) (node (lf 16577781927) (lf 1117024657037197352) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3473749) (lf 950363985986175012) (lf 900799099506311300)) (node (lf 3288702989) (lf 1008922877850550356) (lf 1071954578587369522) (lf 3288702989)) (node (lf 114912858316945) (lf 17046683676) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167084) (lf 139650191573046) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854089) (lf 3408255) (lf 15839420524) (lf 26939175854089)) (node (lf 2007189) (lf 8855211853688846254096) (lf 8560090982201348735014) (lf 2007189)) (node (lf 8120901657) (lf 918821190502776862) (lf 8120901657) (lf 8120901657)) (node (lf 66528306159701) (lf 7822284278442500816950) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671562903) (lf 131954482479132) (lf 738678309214519308) (lf 10671562903)) (node (lf 140200551833759) (lf 1080947480969052184) (lf 114362363281476) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 9298113863140357341214) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 8265060184905422045248) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 950373879980359692) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 1135007172595253302) (lf 8560145015501272629268) (lf 10773348921001831055364)) (node (lf 59928820162573) (lf 9372062965723380514840) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803273) (lf 139649520484396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 1098994318696153126) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 5829855753602429288464) (lf 15839002732) (lf 130303739076749)) (node (lf 132506252353681) (lf 123151745237020) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485263) (lf 131954281152576) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059465) (lf 107212047859728) (lf 765699906710355976) (lf 114908697059465)) (node (lf 105015642841255) (lf 7084369458605781860368) (lf 7231979454286396899370) (lf 105015642841255)) (node (lf 680011) (lf 9371720695450234617886) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 9150593966940080570422) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780631) (lf 918841536971112478) (lf 7010510422517748121612) (lf 10805780631)) (node (lf 581699) (lf 83566776352792) (lf 134156391448686) (lf 581699)) (node (lf 1892581) (lf 15033172008) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 9372081002112122585152) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7231862348606289805445) (lf 3178813) (lf 14161133582) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 138546787147834) (lf 1062939682751217700) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 327708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1144008871808286764) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3342701) (lf 950367285460631602) (lf 112709673787525)) (node (lf 62125695639569) (lf 79168729743376) (lf 6567833613938326896676) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 116561655005212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 116562057658446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638247921714299016) (lf 918841536568459288) (lf 90169080578056) (lf 7674638247921714299016)) (node (lf 3959840811) (lf 8265006115321614434320) (lf 8560145030894435418160) (lf 3959840811)) (node (lf 2056395) (lf 8264961087021922041886) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 123158724870202) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946329101) (lf 13423370280) (lf 7010564465713276665868) (lf 1946329101)) (node (lf 7822338331541218279556) (lf 9371720692151699734552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 116553870164008) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 8265096221399022469198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 116010289201200) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 1144019869408149568) (lf 936842191719497770) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 918828887084204060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 9298167914032467279916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113809185431691) (lf 3375481) (lf 1098994320709419076) (lf 113809185431691)) (node (lf 63225878470707) (lf 9297870661063897497616) (lf 8707800041680603316260) (lf 63225878470707)) (node (lf 1777863) (lf 1080980466318344220) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 138554572243056) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268876947) (lf 100066497314844) (lf 8560226073697495678984) (lf 10268876947)) (node (lf 1423205655862673436) (lf 9371954874934276915216) (lf 129754184122416) (lf 1423205655862673436)) (node (lf 15101305037) (lf 8265006123018195828766) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 1080987063388209210) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1144008871808172067) (lf 738678309348737038) (lf 8191210140627843104918)) (node (lf 119311039013061) (lf 9297978751853001097240) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 116561655005224) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 9372081028500401651824) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1071972718918615048) (lf 1335431)) (node (lf 303139) (lf 16912449603) (lf 747685509006147604) (lf 303139)) (node (lf 15772262603) (lf 1135017067461705752) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642343) (lf 1144052852273938472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3408215) (lf 1044951123033391140) (lf 1138699)) (node (lf 7315234853) (lf 1135023667417153620) (lf 1071961175657136190) (lf 7315234853)) (node (lf 132506252353743) (lf 918834384642424860) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 13825065018) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361882121) (lf 3539327) (lf 16376291444) (lf 44531361882121)) (node (lf 34638307680295) (lf 100065222246416) (lf 114360350015526) (lf 34638307680295)) (node (lf 14564368537) (lf 1134993975837786142) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250681444) (lf 9298023804341949300790) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 138546787147804) (lf 882793497290637324) (lf 12282159251)) (node (lf 139650863194270) (lf 711652306692849688) (lf 9003056057440805912656) (lf 139650863194270)) (node (lf 123709622460577) (lf 9150666011339979096094) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105000128748) (lf 8265069192104676802624) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 1098994316951322636) (lf 4630683653)) (node (lf 1026915284114751620) (lf 116553870164003) (lf 8707800032884510294036) (lf 1026915284114751620)) (node (lf 100344827885064449117683724) (lf 819741997224149020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020816129425608) (lf 7600878308063751618604) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 3228003) (lf 950357389721616432) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 6715299469142098378768) (lf 6494001601647080685604) (lf 1062946280693907596)) (node (lf 8855446076609772716176) (lf 139646432919580) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1080995317913796814) (lf 14228717652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417976457) (lf 1080971122617221136) (lf 882793497022201864) (lf 88520417976457)) (node (lf 2039991) (lf 9371765723749927010320) (lf 104465013653546) (lf 2039991)) (node (lf 614427) (lf 113260301500446) (lf 614427) (lf 614427)) (node (lf 9298276040563618513108) (lf 9372062982216054931510) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14563877001) (lf 1135014319085289502) (lf 6567806579146423091212) (lf 14563877001)) (node (lf 1663171) (lf 1116976278524985368) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 17046683688) (lf 1876131) (lf 1876131)) (node (lf 1148553160883421374) (lf 1080977173689270350) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617368583) (lf 3326269) (lf 950350790772703252) (lf 2617368583)) (node (lf 57727649128485) (lf 109964250579008) (lf 792724804620124198) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 13422100508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 1080973873275338796) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 3375473) (lf 1098994319501459506) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 927820693310242832) (lf 8560081973902582349860) (lf 11216124826914660876304)) (node (lf 9003002017000365523092) (lf 138551887888412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 138552290541646) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 1116999920173121560) (lf 91268592222216) (lf 3422724115)) (node (lf 4362559533) (lf 9371810759746200797200) (lf 8707746005082144538672) (lf 4362559533)) (node (lf 1810525) (lf 864777994169171998) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 139651399532602) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399830) (lf 138546787147816) (lf 104463000387596) (lf 10551960982613777399830)) (node (lf 1630279) (lf 13423018008) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 138546787074088) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 9372062995410194464846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 104464342736958) (lf 22541666230281)) (node (lf 3288703019) (lf 116561655914580) (lf 11409817642) (lf 3288703019)) (node (lf 62127843434573) (lf 1116987273641295900) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 9372026947921477763116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955787) (lf 3473785) (lf 1071972723750453328) (lf 113810124955787)) (node (lf 11289920815357025861650) (lf 864770297587630096) (lf 127554355527716) (lf 11289920815357025861650)) (node (lf 2023635) (lf 1135030259721961500) (lf 2023635) (lf 2023635)) (node (lf 1085498367650955440) (lf 139654889193596) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235077) (lf 107215269134364) (lf 129751499767816) (lf 117108257235077)) (node (lf 35738356244511) (lf 9298275985030361579536) (lf 8560145031993947045938) (lf 35738356244511)) (node (lf 16980353229) (lf 954873082769211422) (lf 16980353229) (lf 16980353229)) (node (lf 8523833451) (lf 1135039055815114810) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357598865) (lf 1335354) (lf 10738581518) (lf 88521357598865)) (node (lf 119310502109321) (lf 954846689523875864) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 138551887888424) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 950340894362599432) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 950340894631034892) (lf 1597579)) (node (lf 1351843) (lf 107214597996598) (lf 1044923084413141012) (lf 1351843)) (node (lf 8634004080183119200394) (lf 9150539907251877609496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 13423181868) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3440987) (lf 14161313828) (lf 9597722763)) (node (lf 97318390292621) (lf 1117015865977405536) (lf 1044949473497514064) (lf 97318390292621)) (node (lf 132505178579145) (lf 1116992771199516700) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 16643981370) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090457605750792) (lf 878288798419763216) (lf 76974940848136) (lf 10035389090457605750792)) (node (lf 11437512784544503480342) (lf 112159850332176) (lf 8560081977201117233194) (lf 11437512784544503480342)) (node (lf 16711885001) (lf 774706001218994206) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 1117002670965456950) (lf 16712114419) (lf 16712114419))) (node (node (lf 6715326495144419672198) (lf 107212987236382) (lf 10738565132) (lf 6715326495144419672198)) (node (lf 4362592305) (lf 7822131139562495524888) (lf 129756331606096) (lf 4362592305)) (node (lf 1013431976714698912) (lf 11543085096) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104597410012) (lf 9371900858127027437632) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 950349690858405902) (lf 11074084997)) (node (lf 100066766635142) (lf 131948912001059) (lf 130851816718356) (lf 100066766635142)) (node (lf 130305886871693) (lf 918821190502694940) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 9297978762848117375020) (lf 7449976939) (lf 7449976939))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 1062965522348212272) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 8855121781696298680336) (lf 91270471270436) (lf 35737416605737)) (node (lf 1728707) (lf 954868679756480540) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 16913072252) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 107212584484888) (lf 1071944681372106760) (lf 114909770817677)) (node (lf 1581209) (lf 1008885487811117072) (lf 8781695107665167712298) (lf 1581209)) (node (lf 1810643) (lf 136350046027806) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 927847081589604410) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959660571) (lf 548904) (lf 93467883945996) (lf 3959660571)) (node (lf 117111747322053) (lf 6715389545532692463640) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1008906378532012072) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 1135039060915486832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1004407180440879124) (lf 10134560903)) (node (lf 1400875) (lf 954870336271843392) (lf 1044926383753330726) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 131948911853596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 8855355984270085161004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401540) (lf 3482023) (lf 1044957721847988286) (lf 918828891648401540)) (node (lf 132503030833297) (lf 1134986279256293392) (lf 7010564478907416199204) (lf 132503030833297)) (node (lf 680007) (lf 1080976068271767580) (lf 680007) (lf 680007)) (node (lf 132507192107185) (lf 136353669906516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 107212987154460) (lf 7674638242969750470664) (lf 7748434236364146507923)) (node (lf 8389091373) (lf 1080973871396290576) (lf 8781587024572645507120) (lf 8389091373)) (node (lf 6510321693) (lf 1080950779504181278) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164312) (lf 1144026463994478650) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357615255) (lf 878301994438541356) (lf 8707800028486463782924) (lf 88521357615255)) (node (lf 13490512007) (lf 136349643374616) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 927847081589604392) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 9372026969911710318676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3490125) (lf 129756533358700) (lf 110510650499207)) (node (lf 24741897609229) (lf 139651400097918) (lf 1044931881311469616) (lf 24741897609229)) (node (lf 62127843434513) (lf 1638428) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 13423263798) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927820697673220230) (lf 3219847) (lf 1062977069569114216) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 1080943082922639376) (lf 7010528451209908797478) (lf 1089971177395601554)) (node (lf 2023575) (lf 1144046255204073500) (lf 2023575) (lf 2023575)) (node (lf 7986896947) (lf 954863182198292534) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 112161125400604) (lf 7674485122781442850828) (lf 1237015)) (node (lf 69823350956063) (lf 83565568294936) (lf 114361155321906) (lf 69823350956063)) (node (lf 778271) (lf 1135017067864358942) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 1144052852273938490) (lf 16980599027) (lf 16980599027))) (node (node (lf 123705863954577) (lf 12885450816) (lf 90169483231246) (lf 123705863954577)) (node (lf 128107132035209) (lf 1134990677303050264) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 1144026463994478632) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 950349690455752712) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p36171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe29d6c65f275953be3a287410b9553b69e894b0a9d7216c431890d115e202445681d70a56163aa48d4911215239e38b885111da239aa74c6ad08d1539e2c2838d03de154c3d954e5830e0e04a7154c1a9822022a71c50d0af2071404a81d6a9c31e143c185caa9bf006c06e54dd89821e0c38454db81ea11aaa6cc4bd0ae6134aa6bc4bd09a553561df84cea9a7123c20a844ea9a3178434754cf897a133aa66c8af1159532e32486db04dd532640187f6812b4f5c0d340938126002404a54c78ae21e62a2ac6030bc25152a62c4dd0b1d1cb638f872d0b951c963a185850e3a1c943be87b129871a9435485caa94315f4a5054c1921a2292a50c58f114a2434404890b294152b62c094aca97f072407681eca94b142425c94a4a97b22b44578862a94f529c44554bb914a52e6486890aa96f04240e854b58aee19fc3cd54b38afa1cfc1be87a4a96315f439f83870f4952be286858ea95b14542b6859ca93f1604a4f54ab87b61022481c905120552a62bf8377038a075a446c8f51119529e482890ea94b13340d394a3911624143fb54a183ae139c3d2549f8a36525aa4ec6030f61526e073811ea9331c7439285ca902322bc4084803920a200aa4bc5710b39525645688af11f1524e4049491921a216aa47c809121a200234bc5810d2d52360e481eea91715cc1df84d0a913143c0d55487883a4f7aa42c0a32825520e308860f0a01520632a86b4a8ff1d3c3d9424584421844122547d8b8a16e40308242a8f723e43fec8af0ff951e605180d4a8ef178431954458bc618ca9fec5e527fa18da137c5e10d21037e32780a3054e09ba055c0ab0aa9036e06d800b01bd2066a228818a8e3193c135482d8dd2178430486329043192415c45a78c12507a2d1c057042e208411e85a30b4e08aca3494709043085c410882311fa23fc40a882d04561694a38406580ca14022cbc4ef09e2165a429c8d310a551d63be8798a8e7180c35a5471813a0992a37c56d09a551b6054826ca8d715d43cc5469a84a2052437c8a310dd519e06e843f887e112c2aa5465853e028c13454638c8219aaa30c3a305d551663609458a87b1b04a1e545f87be0092a2ec3ad098e0ef29d9c6472765516e0e79456a8b318fc33254578132042c05f54558db618d2122c06d0489514e324868ea8a3086c1a5839f2851513e2bb8798a89b170435a47bb8f76001aa25c1cf18cd0b4e08582d2a893208447e883705a51efe3df8006a88f17b4347544591da2142310c6c90c41510e32b855491cb239447f88be85b350b416c43d5876611241ea54418a26134a41ec8fd10791ffe0d587cf8f9e1ffaa1fc54f08a523ae38c816b0f9223aaa1ec63f0bf250ee33294318b5a231447e88b28f3f50c441e47978f2e150c3cf543987660f52a1bc6030c6950d63018632a86721b4474c8d311d150c647e884e8f7b190410d87bc905720ac47e8868a83f019c12148cf847e090400985b904e11ef604d84310cce23143de941e8f9b1f34467482591fa20823e1c7c3104922f62d687cd117950be325864d0aa950b641088fd106d115e10f942d046e16bc2d88456a85b002400582430b7209b2a15c83d11fa238a421c64f04d90bc60ab82f08f8b1f144215429839e026c141836b04c2509442747d7a84a1f5aa13c3b3009a17cc1e847f3876601342f983d28f931f243f9542591fa20aaa11c823107f23fc41f44578486004c136445188ae150422847dd91461f723f7c02f039e0ecc04d821b069e055c133882b0f7a1f5c3f780c502d6108426283d4a8431f64435c8ed10d5507e4158264a83b087c02685f3046d506e464941991da2062a0bc5d9006a08c2a0ac659015a09ba45bc7c3116e16b2a09c65504d95046333882b11fa231234bc56d0a22166a349c6930b621a5a7dbc21b00ae08f27d9c7e31f6324344044b5b8bd61e52081c4e9101a23d444c41018202004c0814b599f622d645af847716b53ec67d88fb308f23eda7d8c48508fe3ec2a07c0530bfa08f2707ce111c1e1c4c70247058e0a178c39b540d8b961aac348540b8152193c13854098e761d84a03c3a111e623d442f45978b02165c3d8854f08d150166868d7d0c3e35ea31dc5810a3212ac2cd46398c7616bc31c514b84a209248a554038b02146c2ce54018b02122c20a846aa7c3160c9f053ff81460a7c06a53fd87ea0f9c280502b8caa1ada814d029205614029fdc65704d94fe69fa86b2a7ef4f340fa840b83920092202c40b09de10129fac6530ca215529f9c8a727e3241444553ef83a222349f6c8f510094fae2af81d10b1a200c48288a6a7d3103421a47ad8b0a14043d68554a7cf081c61d53e58a32160424893df0a821662270c4e709c21e929f1c58307b61054244846aa7c30f6c23753df87b61604248846aa7bb160424e856f0b314f6e20a844c8d77195413846b98d7616e435c53d983564f5e404890d0fe94f563a78396a7a71e949e8c811115e24529e7c6410cc94f360ca81c703e94f2e35780fe8ce719cc9e4c6850b9531ce9e48caf06ae31ca9e4c35906c639229e3c0b902394f162bf81bd277d4f0e33a86870b954f06287875ca77f0dec9dd53bd8af214142ac858ea777062c0eb53b98af2121c2868592a76f156c2bc84830b1714342c553b5814202942aa53b384360d2c131422d842e08b29d8c04301ad) (ReplayFast.packedGroup 6 0x1632a6ac5130ae65352b03c18f03dd1ea62be87a8a7831cf49e053bf8afe4efa267c575099d52762c2949ca9f31604a7c55a58a425692a46c587291958161049524a92f1614a4b546d844651b2a0fc221283d52161119484a817088ca0553fb84464fea35dc2230d750f361d983cc87a70ecc1e9470989821c220afc4c302bd08de10f8236848f08841234269844609a22cfc5810b3d16762c0859c8b3716042cd45998b021662121c221048509061108240847f088411f44d7897a135a268c4bd09a1135625e84d4883f0edc20f43cf87660f3ab01c0a127610f461d983d088d7160c23545a18b021682138c22304e109ae111826a84db088c136446d8b0611b2234c58308d111be2c1846e88e3160c23847b98b0a1ee23d8c5850f611ed62c287b485ff089417f41f38b0e07ca0f6c58703d907be2c381ee83e3161c0f847b38b0a1eca3dbc5850f6d575e28c95d6ac031df4aa8552b871654aaa6ec74929b9037e11180de8b4f08842d354158446505222bc29d08ad4f7628c93dca79b161c9e655ff831a06e20fac58703e957f61ee8500abf70f6c24a8408abf31a4c32f92aeabef061c2c5c50d0af206aca79858aabeb105422947ff8ffe22c2a71c18329c557ce317876cabe354743ae55ef8076022aaf6c145012557ae2f187370b7618caaf4c187063d133e25e8731099d52763a6949cabcf1cc439094c2abcb1df4a3f55e38cde546aaf0c6050c6d52fe2c394beabbf01c41dc8402abbb061ca5255db898e430aaecc65d08a1575e2c0856f093a166aaeac5810a3e12a42d055558af25552ae9c2cf0dad24260de94ec90ff22bc43f489191222422a7ec58129f952be2bc94aeaba3548c3af55cf81da03c401255278a1e15aca9355cd880a100c2f186070c65163e2bc858eab9712b404481b909fa1022ae4c73d0eb955160c19544ab8f06acae2d47b0ec1570e20a95c18ade122c22655bf8afe060c0eb48098c3e2022adec16103455246a4883a0ab770584a6b55b989ba2022adbc7810efe172aadac48f089956ce2a285530f3956c6a7981a2ab5f1ca43cb55ad8b9652643a0876cab5319e4ad455ab8efa52d2403c867100d540e2b89502ab5319bc2e555a7ab423872ad2c18f03ee02240dc55a38ae25452ad0c3591c35567e3b088ef121724342be890b0f4956762c09496908323b4420559ba92a1d82accc7790afa0e0c39f87a4ab2f157c3bc81bf070a5286a5084dd09b64f4aa81c58103fe540aacac50b0ef20e14a5054db8b0e0f6c24a94daab271cf43b055018a2e5402a3fc587071e51faac8c0cf0049132e25c84caab1f02e424191e0ab1b16042ce85992b1712bc10555898aca561e0b394a4a92715fca4948098afe0e8442d885f121a23d440488f303ae56162738760ab07187c9b455818c3e395aa9bc5692a6d236e36c88f311ea236aabfc809121a23bc3b0546b8e4e51aaa62c515298955de16683a0aa9b16143a187b12aee1db2a98c37f0e7615fc0c1850f2a9a54c23e3c00711461f1aabec55f037a53ee2bf94faaa031cd4a8054138446504aabdc5e10b9555e60c181a689a712f42ba84d2aaef1b6c3cb557580ee06aaab9cb150172398a71acb09017238d29ddc57f070e4eeaa74c3db29d155c6290808902aa054c04f80dd008e010cab7c4032adb13f40dc556b836248b2aadc7610d3e556c47b4891915e2242ab4c6392555559e06d80b923991fa643387e89103243444055658e521e62ab1c2cd05962c3aab0c03b01a9557e2b888438b0207ec28e859c835b088c42141a3835a13740d154c5897a5312a6ac4bd29a9557605c84790239522e25e948aaab71b5c46ec8df11b955662bb867f0f29555e3a286250ed955560c394f4aaa7187c3b055498af25522267c3c5099d55462c287430f65510625e85750e6a5102a62c7272989542e284950aaa0312f42ba9500aa9f15dc3cd554d921a216c47787f507421d8412d81aaaa97124c9f05549aa325422aa3c5770f3955163b9873b2a5d550e25e9500aa831de4a97c38527a715f49e953ed8a1e54ba3fcc56901721fe49f681d0aa7f143c2b584b902ce1c4c266953daa461d72a9dc70b0f31549e25c81672a4d05ce0bd8173004954e62ba879caa6f02e40e855358e161e5aa99c4150aa954162bc855d0ee25412a98c8091216075c29c87a49117158c445552f834e51ec3ae488b8ee21cec25c85070e26222aa96c56502ce060ca5253d3a7a6075aa95c74f2a1f1614a8755298972549e38984cca927075ca4983a0aa4b1604a81488b899a222c4488905115e23c448789090eb21e8c360878eaa474fc44785521810601f40124849921a2122a8fc8f10eb95476a5c88ee912b243444a84e8aa371d243a685caaa3352f41d055178a7252c2269c51709a554562c084a90a321662432c86710c9544e489888591be2212a88c1670e265292a87c77d0f65543639a946aaa17059c0d354ed8afe0e1ca7655098a16157c2c755078af21cf43bc83832a0b1e94a5d858eaa0712bc2cf550182f2134a840c6b9210153fe24d846ea9fb15bc2518598a9db1dc4a7693baa98b15d426954af8abe52ba456c85b10c624344578809115a53140eb546f897a51baa7dd4af030622c40eb881390ce204aa7cc56f094a166aa7bc5530f31212e47a884aa9eb157c28694af034e53ce45494f191ea)) (q (ReplayFast.packedGroup 6 0x54ac717570f814609b2b86d65511495c2e246846cae130104a1c5707876e1552b82d6f30b1d51c6a38949527795c0e2ac858cae031ab423456ffa9824ef2b7ed3d10f515bee1d29600adf33ec4b4956f78c065382b0dc6030bc6172aa8bd4b91f62545c72781c52c355bd69de96f3870207144528fb12c155bc6aa98d9eadbb1c4cb6e56ef909a212c40896ed9222545aa50c1c5070a1de4a5056eb8e761d72b74c5e92dcf19242e556e5a92a4f02b71c0771b3d5b8603b858aadbf01dcb6d88f90ffa06aab6ec7710e761e3c3ac86c10f455b6e30f87629ccf039c73356d981ce0752b3ec1c52cf939a60c38183161207f468e4bc7adb22f1c2868e68adb314242828bc89c7f0ccc6cf861f0ec6564c3898e3eabef01dcafb56d7846221c440f56d580ee1574afb56d3a6b2131c91656d18d621abc2e556cf8bd60f42b66c73d0ebd5b2e0e480f703d94eee0de93baad9306f40eb562781ce589ab08c18b2c215b1e2b093e910fa132243fc87f12295b16ae884c8ad2b5a540ea56c3aaba1b1421c56c1902623eab5fc8f92d7b53342c756bb87b611a2b5cd4cd0b21578e33c95e2ad6f103442c56b589e213fc0dc56b38cfe129c37c56b1808e0f3ab57c55108a55ab602385ef07a55aae07381d8911f223c26656a987a617ac22956a7ace61e729edc48d27b55a96092846aad47197436c56a1a9821632b4fc77d08271d0c3d840078826001ab4ec17f03a95a6e2f99438ad334a7c92e824d24955a5e44288aaad2b1394230569387020714b05569187b612d2b47c6490d215a361dc870b299d5a2eb4387f6ad1353cca07568781725972b42c1872a155a0e1c781eead03153c3ce567faa7a1332b3ec3852b7d59ee02383d0912322443c7567988be544c3d1567789fe07bab3ac4932c8153a6a7484ccace7153c22a5611838a5842b38c7712ccb1cecb32566f81b6197c05c91e6acdb1ecc3d883730d32076c231966b910a203ab34c1a72ccf139c3ae56658d3e1e8ab31c04100761142b30c54f08a6597e226804707a559762b4880310e6074429b8434acb7105c2e542fb8e960bec38445358a6a1e8ab2cc5390f49595e9da80d8acab3ec4a5c9517aa2e4eea486c5111219594e20d86a708d122fe31f85cd0c46199c450c8a1117d59463b8964f8e761e8aa58d4b12a3a4f023f5c4b9081210141eb83b90fd64fc4264547bac7651ecac9564d8f9e245a17cc5bb0e6d065e0cb82f8ac9702a4a095631870e58c4a585649aa361ec2b23c65d0da959163bc96438e761e92addc70b2b7559061ed846aac7f555cadb8798ac7b1064227563b830e06aab1cc73b2a09225e44b88beac6f01041e756358bd21a3ab19c51b0b4158c648a881103b558a6b148888ac5f146c2cc53ef8ad6059c9f79526ac5b060c0de81d4a7e7156438993bd27e61322b15c55f0b1e06f445296299f620752b13c1d1291f523c0ea5625a976163a447d3f1114e163a43ec87d111d588e0ca8024ac431cec3b887a4ac3f197c36a561d8a1a164ab0dc38103ad0be617c815eac3317bc1e85617816203840a65523aa461322b0ac6992c271054234551f8a121c4c2b184cd294a4fc4273951eac231de41c093d2ac1f16349f984ccab9706540af55958c1a091aac2c65d0f2d558e1a98858aa8b1df43da550987b22262a83c74f0f6553fe2f283d0a9eb53c443c850f2b0a542aa75c50f02ce549ca74d4a3034951c638993c0a8b31ab4a14c77d0f61505e206845ea81f157cb04540d9102117a9fbd4cf29ae05ec1e853eb80960f423e9c41508d51efe2f283cc82cb1f043ec40298052059403c87bf0fa54f9e01e804109a106760ce806380c614028a5c70b02c21352486c56d0b312416324940c920315e4a7a48ff8af253aa456c579115923f610d942891eb161c9fb48f38af24faa476c5212b95237e0e2954491ab0714aca48d38a16541a3dec2870f79233e24994e8918f0afcab148c38b0653fa45dc5792a1122e611188ce916b1734a2c48b3844651c2457c24f22950bc610e82f09147094ca074217842e505a433c1fb27cd07662bf81d88477086411d45938af2164a17ac21d05e90bce10e82f285ef087417b423d843208f2132c21b04c9098610d826084cf086c13342638436098a1ddc3ad07750ef61d683bc8457085c1154231842e08c2230c57b08c1133625c84cc899312e426445918af216423d2c57d0f4907762bf81dc83ab15fc0ea41db8afe076a3d3c57d0f4d1e8e2be87a28f5715f43d544658af6119222fc57b08bd118e2bd8462845f085c1174229842e08a2414c86710511f9e45787e68f8323b43e0489791fe225a3dfc8ff0f7d205e47f8816914323fc463487d91be21f23f2c8df0fc913a647a84e890f323d447947ed920a1fb23e5c9050f9521ce482887890b32434439415b921a056a209c8590825227e42c88d4913b2164461487190b221c21ecc8a307b11f5645187d48ef7234c3bd47f191a61fc244dc8fd11351eee47e87ba8fc323f43f0477b92021dea2d6c8b90b59226e45985ac913322ec2d64897916a16b229dc8a10a7521d644f853a90e7226c29d47ed913a14ea274c89909d11fae44b84e8882721d420943d990e60f620adc7eb02b51f2e3f6815a800f1f2c00347c18f82001ab06c73b2a5f1de40e2952eac17062c0ebc57f03ad5826286858d8af2) (q (ReplayFast.packedGroup 6 0x1682ab9c73b2a7d55660388402aa7b54f426455418b821a42a9dd71503b902560c580952c15547e39e8d26aa2f50643ec54e98e7a1cec79c54b789e61672a47c6810575468e8d1828904fa0a548da51a3a91e468c14192c0a91f09dc14791a0a647472c1419322a8eb51d469883851cf551d61c183871a654fbe7458e9f070234fa60ec50b183947c634082b29fb7060c04a95be9cf3012ca1c4e778e7e2fb273ad51d0ec139ce294858e9ce352ec2c64c1d8a0e143c60e4e6f8ac21332736c3fb07d61402735c6070c0a1402734c5590999399e7338c1f0a16143c6084e678a0a14246084c1f983e14347ed4e658ac210e443e84cc9cc7178cb984e6184fa0a249924819845620641b84e5f8e7e39764f2858c9cb71cec39e8b369caf061c0d34e4f8ee257c43d24e438eba38eea4a858c9c731cec39e8bf09c6f1cec39e8f309c6b002c1364d2f892e167a694c52b0a524f4a693c5070e26158cb3f4d25830e4fb2691c4a30b3d348628c859c9a3b13cc0f74bcda7822f26a8e9598977f45ec890811523e12c4e2438590800f001c7124b0f8126447a559d709080127a63d987b50e92578ca6189dd8e661e5a003c00717792486ad18571094619fcb3094b4830319fc9ed40079c3a2484100820918ce001c0c089e92b462acc69095a32e2227747218b098e76060c0de95409567568c1008d21156608245844ab3ab4615c410082091a42060c55988070e162efca3a8e4093d338744f483411c5527a60b38b128303059c10082090aca2c3c69481bd1c960604b3e880b1006074405c8e5f27ba395a0c0c209161e080469489e91cea39dca95818093d32f241a08e72924324845de49e592162292490cbcd18ce387449089e5066627a25e3c07703452c362bb867f089927a60b385651c3a27a471c81872d0a52943fa87f70e163ec440193bb1a4e1e5c0fe867f161a397405c81d1037e39224f4ce1d02ce5c6473493bd115253c4b7181a293cb001c714492198ce2f345e380071c3a38d471b833302ce159449089eb13d238e47368e71030e1cf4b42877d294a1fd438588490f2e19e4af1950f0f620dcca61831b05da5372490cd1d03fa059c2b283a5124227940c38e1893cb059c2b2950b294a53c438588a90f2e163424189e492430e9449089231cd22c54a52950f0e16578c3cb4d1d82ce159410681071cd25c6c6978d1d0b0a1df4b4294a529e21c2c45495590b1a348c23a87991a4234942a088ce93cb19fc73189e513ce578ca874e379c3a2f3471d833b1c6d38eeb7d8e709c6f38746338007178e2f3471a81670aca0e94b008e412bba061c385950b0f2e1fdca78867f10064fc44548e6309961634241842d162a07440fe81bd1a5d38d60b385651cd639dca95877d1c76061cb4294a50fee53c4385880327e222a4265858d0f3215dc72f8483085a2c3c0e881fd037a34a25e6cc671c3a2f345de4e338e261d725e6cbcd1c5934b628f862f08012f360b383412e3a4ef4b9788a6978b129c0a74007800e38925e1d3d72d2527760b385710aca060c583833b1785001e70e8c67000e0ccc4ee4807830606f428481670aca53a4266888911263ec440394b703a92c46385958493bb27745888bbc977f060c0b385652d0a52943fa870b1f625a4ca3a8e4e9567059c2b28b1515665292588c201041206045848d1d030e14240b38d1f2b3259a44884b0982ce15c42b281bd03062c245888183037a14240b385650e7e4eec1c3880b27a64fc43b7953b09992c26584873f2a822c2a0c0c5710402060468e8d2f0efa5bec5e68d2a8303059c2b885650412060c0c08bc5177e1df472097332a2e1fd25dfc1670ae215945e68b119c66060c0de85190b322efc24881d1162238da5e6c50902ce159439e953b2cfd2f162848b09162a1cf4b3f8ab38efa54ea0c0c18302ce15c42b28ab303022f0e72c81bd0a324f742cc8e61092202e4b138e649623039ca474181830606f40b385710aca0824b1796fb030255cc0e888011cb63ec42488e6703a92ace1048b112df62c524eec20913ba2acc9ee8bc295672acc5e686bf0d2659bc5e249dd82ce080410489dd16272c4c71a8d2c9c7f4f5c9dd4d2daa3e34b271ace2d1793060c0de93ef2a4e53ac08496289627547c5894bbf9c6a4f7471949dd86825cb473c4181a7ba396a003c0071c4902ce02280d4800f387419997271c7e2f1c6338bbf177a387471381fd277a22a4a788e6f02ce2f24b998565114e4fc426583ad100622942bc81a70346139c0c38181030a01d44ee8e312972159425c81bf0ef2074442c87a3017202cc34f869b000d39beb428b0897934ef42b28167114e4fc4266870b115253c40fe877d034e1e640c38e690aee121c71a972311e52efe1068bbf179238e473696850ffa23e4b784bbfa77a22a443c8e6f17962efcb78c73d2de139be0838e6f1c395cceb428e40ae6317843cb5723837e38c2b90c38d2c0159a6a7881a69cdf059cb914e3f978e319cb938e251c7e2f247378e6d02ce5cbc38988f10fee59a271fce1d277a229c45488792e4238fc73c5721ae425cbe9f895272e5b0d84726572b82ce547ab94c89b10d15c9e1a08e1cae4b059caaa57239cd22402b90c36117815c7e1a4836ca88f193ca23571daa3e39b2b8dc1832e33059c480571786c238c2b8ad66b08c95c4e2a08598ae23) (ReplayFast.packedGroup 6 0x17b411b4001aa1e1d343a487390efa1ed4b00952b0f120e741398a3d0f361e6432486870d161a0438587351cee50e418694770002088c15082a727860cfc18780030b520c5c18c881912e227444a2958912cd25c6126825125a120669a7922f25ce4e0c8e982490bbe073c40c45a9938628ac5138a2d144a252430f85612ba2059c4b84003aa56543c3a4874d0efa28f43cd85a92c021a04a3b8799061a1a1c34587350f6a192473b943904e61e241ce800326224c4c95d80390bbe2bf4b8f40038efa28f43cc879b00020a84187950f0e9a1d24153952b0b520c341398789073a4afc001881b10a60dc4b8f91af039e4892001c5d3046208ac01a803104ae4612000d52b2a1e1d243a6877d147a1e6c2d496010d0251dc3cc830d0d0e1a2c39a87b50c9239dca1c82730f120e74000800326064bfc95a92272601000e3cd9337062e0d249974001aa56543c3a4874d0efa28f43cd85a92c021a04a3b8799061a1a1c34587350f6a192473b943904e61e241ce8003266a0004971d3cb25cd00061398789069e0004971932e8007000c95f80018ba60002001d31300064aea9e5d3830007177c000c34f06da000c428884f28325094118800104cd4cd61aa8317265f287450f93c28b53088412380192785000e2d485a5069e0db44289419108208c400182f6a44f0d241b685d300722bf64289419046128f6176950f0e9a1d24bc58afd147a4f0c5acc30d0f2d28f657e830d147929261a79336947b2bf4a87874d046a15dc2ba8233287215c42ab87392c021e243cb82a5055e1a04a3b830b147a5e0c52483490b9e1bf41a791b9265e489c0e7802f02ae131c4754a4986920d3c99a4a3d9392291452491d114792bf62ba82ed0efa1ed4a878afd0c921e4c3438e772eee5e1a57ec2ed2f1615dc2b885750aae1514a87874d0e921ce427f84f10efa1ed4b00952b0f2e1c2c3998b590012002c0088e7729865b4432a82b305725d5416d803b008e5dec9e584b52b9a07d457e4b598efa1ed45ac82b30576583e32a80a304e14ffe4e18a2b23a228b251cca2714725a4c4d84b598f2e1ccc176978b0efa1ed4a8782dd05b62d6415c86550d76399e00f951a96b354aca87874d04825804bbd87970e6615dc2ba94390e1615c42ab85450e921ce427d84ff09e21df43da93ff01ae007c04f96d103ea12d42008afd96b22bf2701c5052c1d2bf61d4833f1cce5a6457e8c5d1766380c4038d129ccf5e347338e42af1b49bcb4c834f1ba95e2e2bb8575003a003c10f82232f121e4c15982b905b6035abc4c21f0042003cbc3c313067e05f2bc2c4832d315e0e1a4834f26615e063f488b0aeff02e409054678abe47429dac2730756468c0fe93b50396519abbec48b0b31595e103959c96b7192413985850d221b7c98d965723452cf65ad80bd016e2cf2bbdce630c65464e8c9827d231d2d6e56780bb19511cc62ba873116b6533abbcd2dd23560a4c97c5775a33e4abc1439276a6970d5493b4e3b9c761d8298dc65504d54b8e9758317257d4b3e12992b6a3a3142c30f959b0b1d09fe96792e3050209fc8e852e3a5c60a1c8d252cfa6564b0c14c91b6851b0a34967934b04ea4b8a967c27b05024b3a146d32b26360a34961443f8c9210fc06a81cb2eea07cabbbc0210046546abbac0f50d6d39de00780112a351816302875298371e8471c8e7695772aec241848718352aee55f848115755dce285858eaee315d433c87310f295dbe231976d8a4e1632bb5c7b50f6e1d34a7057698ab61632bb3c38d2b9d5d962ad84810b195d8e023975eaec3043c8fb575f813e035abaec0a301ad225e44b8622aeb7012402684d0aeb316f42e186b6aeaf16c435b5755848e1d3430687b89a53062c39e850b070e34a4b86d70d0b1d56ee9b0813f2399522e43c94f12b75349628994d529161c2c0b08d24863b086410e831caea7143c0d357518a2215b42ce55bb8a1e56ec9e0568d8ace5a32addd5bb034d5a363b8865f0a2215b434b8473081a59c44878873120610ccb46878e90ff103434f843910fe1e8a692c73d1a495d3e9e1879aadfb0e1cb7e93baae9b1dc4a8ec75d2a3a1e8a9e6d3cd2e9607d447a855107c611aaba5c4fd033211acba4c41d00495d1e289948aae8b144c2045743874a4a1aba0c6150ec15cc6021804709a1573eb9895cf08175cc40f981f10332102ab44d51b0f6d226604f80fe8a5f5a24a8543d989261ab437b40558a5e10342078895113201541ec5729887210ec207972907795cfe286858eae7b188c44e881eae7711ec72e5739a4f20d3c93357378a9e1132b7fd6ff2c1552569e09495295d5cd61f180f308d55cce39f9504ae63071c0ca81ee911f1564447572f895a0552ae5c1c72b954f2632493c8ae5b15dcb93c68b0f352c462828565090602e42c688f3114e14dc43993f108722c4426648c18c4601e43eac7d511815c8e0e38554ae3b00ec06b5715881a118ab88c70b27d95c26340879aac470664b1155dd8ade577204ac1670a1206f404a56f18932167ab71c187030630dab3bc73d0e76328ab37d6610b3a539e27884f329cd59a628c84ab081159862a28543071a59dc1c687b2aa6b1a04a9a553d8e2654f2691c56f1a4558a628c84ab0b41574628395d10999561e2b281872b0d589e0de95beabe31a043cb55dd894a167aac2c5190952)))) (q (q (ReplayFast.packedGroup 6 0x3dc13649c3aa1e1df43da831906e21cc4000951b0c9219543cb82b3144e0c1414647318e9a1d2418687970c924f0c4e1463d8c7a09dc14492c88c7b4b5c13e931e86e31df4a864319aa1e1d343a4837106324f0c4ee431986322d6a258c5770d0a1e6a18cc31906e218f43be87b52a1e1d342d88a3d09e21cc425886b71cc600043a496012a561ccc19f87970bda17ac5228e591b3e39dc17f8015001a024489d925f0496493272ccd9f2b02396273bcd9f06262bf473b92e51cf339e412c824d22a539e6987824b22cd39de01e80909ccf491c92c824d25152d6e1b882e7147b1df43da86df13b918f61b885b12a1e1d343a484fb0efa1ed413989dd2792578c2f487990a8228f431e80da967b2cf413e8295236d2cf696182832349291627d84f1148928f64ee85e90b6217b451e8a40948b12542004a4194824b3414a91be94830a0c13e91aa947b1df43cc854104e6543c3a684fb0f6a51b413686b7014611ac17389e18292215e8cf829524a518f659e86b686e30c64000950f0e9a1d2439c84fb09e21df43da96010f12546cb6894c30c7a192432a879b0f2e155c2ba85710aee18cc1828370896b12d41418295259512d68dd827d234d12c61ce82db0406001a1b8c30d0e160e744f084b501620ae4173922f148a39242ec80310462206c40f88530f9a0dc433581cf085e28f425881470292101c73c921c896b0c34385839d13c212d451e938110ae29142e68a4111925064724821716b60c3c9114e49a5be0d2c9614b5b849a08aa522d37906964caa42bc36d109e215ca1287cd1482098c9954a418b9a1b343324a3da6ea4b84986937d264e09341a58da2896b12d40a082db245e473c1a591b693c309cc13f8e45027a4a4218cd50f0e9a54ac12042ed8bda1e5a000d50f2a56475c176877d0f6a000498d42ed947a27ec17696010efa1ed4a87874d13c247540008649138628f452283192a1a13eca958a410f325e242b885772bc60cfc35b8e451c922d6c74f4e499b9636e46e98dcf18a637445d7852f8902061c2974e4581b60b9c8d14b5b8a82291c59e8e9d0c3e4c0c14191b0967b049c0a0846a948f0eac8d1813f2d492906b00877d0f6a543c3a689e123aa000432489c3147a291418c84f70b0a1ccc3c98e772eee546c4e38a4714821a445ad86df27692906a5a8f63148128f63be87b513c2192418c80012a1e54ac59e8a3d1cce5d549124b3d8efa1ed44f086490632543400082ed2a1e1d34a9587330bda0c4c19f8afd048e48941368b0b8016006c0be4afd801200540be4a458efa1ed418c80012a1e1d34a95931b148a09049124a458efa1ed400089e10c92543451386df2a1e1d343a487392c02474c7268e451c8e392c34885610e661e642b88e4923a2367a4f0c3190efa5434000950f0e921ed4b00952b0f361e5c2ab85710aee1ccc52280db167a3d6c5858afd13c2278c7228e492da2530c24184b523c13d6e000877d2a56543c3da83190f2e1ccc73391d724492cf6000877d0f3615dca9596012a1e1ed4a8683190f2e155c2b88733148a036c73388191eb60d2459e4f5b80021df43cd85772a565804a8787b52a1a0c643cb85570ae21ccc52280db1cce475c8d9828523592916733870b0e9a1d2439c84fb09e2475c912922f1eb6291435282e11cee0c348d191af01ba0074a614a458c6629143318dcb1eba3d8e30f93189eb7489c9824a459eb63da46588a4514823dd47b78507017a5b447b184752d8e3d441dc84070802051c0a283aaa45f289c7268e451c9248bc1708e4aa45f142c2408e42a44f0a1413e830d257948961a7834925fd475e3a68240863354ac18c8317069239ea8dcca1d143e546a635d34104fa4bda18cc0012a1e1d343be87b52c020c64635864923ae46e44e191d5269e0a2497351d58db651da8dcc31918d6475c3be87b50c920004a87874d2c021b7c98d91b91cee4752053c1e1014d46e673185ed2371475e3be87b52a1a00043c4839d144e4c6c8eb8e630bda17ac9719330a3af543c3be87b50c9200043a687492c021b7c34891d328ee5e0a053c0a701f5474e4f089e3279131ae18c80012a1e1d343be87b52c021e6c3cb85750e66399c8e98a2718d60b84bbd97831c35474ea87877d0f6a00043cd87970e66399c2bb874d0e92580440c91af23a6037400e94c323ab5dec11b91b8a3a72064a87874d0e921df43da9601001e0114a61977b23734cc413e92e6a35f007c00880dc9ccf088c32a8e6704d931ae000877d0f3615dc06d87970e6615d418c950f0e9a1ed4b008a2723ae4c6c57e834f26621b8c3194a27873a0eac19f8006863300043be87b5144e1e6c3cb857726360c6406d881901b6475c57e834f061a367c12692c495fb2c2c63580b91c89206640c93330506475240cc285053646e218cc77d0f6a000418c8a2726361e5c57e8819061a4ba414292c495fb367c126830d25d5289e18c80012a1e1df43da8649144e270c6cf824d07524922513c77d0f6a0004324931b144e543c4e192ea939f185400c80110766022c20389ce947b005c00c951a944f1df43da83190dbe00041738819852a09f48dc813d24d50c66a878001073a1df41d5833f06321ed43248819138717b473b8236903325c46cf935305124baa18cc79b0f2e15d4186800706320a2414892e886334b4414b93508007) (q (ReplayFast.packedGroup 6 0x131c2ed8d391d323b8c76d959711d542662c285872131459e2c28587048208fc304806123a642669358398a1230ccc91150818216073c56550019a6e2a1496f9000a027060cae35001950a34dc8599081048208fc30480612026426412d9000a027095c12a9012a1030ccc1938d432122095c12a90df258a402a81ec031046134de69b8ed29dab1a7c76b4ed3a2ce350c8724d378b06161469b90c905ba0ea48404e778c1a090269bc333068243242c1858705b60b741d48101207a160c2c085871da639dc34f8d371da23a0c6948ed490ab1f7442a52e98d3e320a973c3331ccd4b96033823ea3a7399c805825b21bd350e6a191d29da7160c2c38b251a7a039c76952e18c7e199a968c37f070e39f26a1c5850b0e350c751837f1a65350e2c2858706ee0de46a15151950a4b449708e678b0a161c7338d4322a23a3a968d2d121c94b8e1b08e9aa5c30ccc19a833725c216142c3835b1a6a3ad45ea88df1d614b862c285871d223a8c6998e9f2a622f4a96fc24921414b469359166a59f01841215013848208fc304806120254b26030823ea58b0184961c60904854af634f8daaa54f4f443d5526b874a4222917c73f2c210d461a89562a44f0dfc1be83791a8948961bd8e8ea447160484485871ec54876a8b80bea3af0e1c1c18d56a3a716142c391cf9d2234d41c28eb49cf3014c73c4f4b87023d2a8dbc0612367183412151b1813a09928d7c107020146b61938398a34f191c132422b8ba61b242fc973d0455469602b8e78a2cf16142c38396a2a70184012515187023a8a8a2c05704793d8e19a820e9eb71f0c11e4a85950a368a73cc5ff047939de2c185850b0e350c76c80e71655399e2c394749cb319dc2e54e4980ae17f411e4b3d81521aea552c20d067e084254fc5052e0527963b889e50b212a4e62a8de706c2371a44ec89d104d2a162c285810b0e36dc6838daf2b2e313a540c60d283d28f60188228945b14742ce422d805608b2515c64f054251b2514d41b0ccd289e02b85fd05ae50b411e49eb8a3a0814a7c49e795062a0401249d18076048cbaf49cf8c921a324e6c5150aea1c9ca6749578d560f84234495387f2179402083d2928b022447681b90c5613f4a1c8402924717842f4876c8b531734a1e452f89b213942c694c103ad020e28b808302ee06e221fc26b04e2028c15d43d1808217941fc83d08633193c2f682a50d210a3695692830d9e4a9a13fc2a3008a0372101c73b2a390006a95877d0f6a00041018319003210fc3cd87970aea15c42bb852f2eaa004400f8305061a0cfc35d828d0dc61b941d482dd05c2037413f89e71b3e27acbc28922851b0e741d5828d0566001a297d50f2c0210fc3cb820306321df43cd85750e1615dc2b885570e7254ac19f852f0b5227344a28952887f0cfc21f85770aea080c18c80110b86007c2da877d0f6a0e744e789570d22037400386df04da08dc8d14957887e15d410183190aee15c42ab950f0e725804a9586810a5e283c9ff894515222554b92898e928b47444e889672e4a2512297ca2d12ae2a4c5428aa5132614bc54f49cf887e15d41018319004600440be87930aee170c2da950f0e921df43da952b07561b7c34882ab05fe0c4a21fc33f087e1df43cc858504060c641db950f09ee155400885c30046007c2da801900021d343a484fb09e21ed4b00952b05fe0dc45138691061a091c8ea81cb14520b6c1d489ce94530eac0fe80d71451289e2c2820306320edca8784f70efa155400885c30046007c2da80010f6a1b7c340826d0756289c11b8a3d167928a613882b0887f080c18c85c3003e1a2c136843e92a728a44a9898d2b0e2a3a4e6ca9114562554ac3898e887f1df43cc830d0d161df4a5a858504060c641db950f09ee15540088023003e1d3427f87b5139a28f421f49cf9cce273c9454a3d81aa07f40e549cd8efa1e6400089cd060a2cf24f1c8dd115527363be8799060a080c18c800113c64cb41a5937a840700043be8225043e088c10189cd1eb628f472c4a478aea15dca1c4a3d801e007406c8e7908921e6a4e6ca3d139a543c3a6960105ba5dec5234a3d939a088c10f800f003a39224e6c2030446087c00785b70efa0b6c15982b12a1a0f52101c223043e08842db80012a1e1d3427d84f12c0239dc1018f5b05b60ac41d58137027e100c3188a3d096227327adc9db0406088c11285c5043e0084007801d0b6e0004a87874d09ee13fc3be87b50b0a2cf473c879b0d224ed409e843e9cf3003c00e857701b9080e11182250b8a087c010800f003a0004a8784f70efa1ed42c2839d296a1ab4170841f0756080c0fe81cb0aaa15d40be83132f161e4c14680069cef088c10f82250002543c3a6877d0f6a580452391d52ef61e6c3718575051a0acc5134e59967a276a724c2b305621a2c06b4e45801e007406a4a478002088c112821f137a291c72489f6948f003c1108225002e39e419f808a947b088c112937726520d2c4fb49c38bd617bc3cb473199a6187c62b44b18962095c128825b228912c672c8259049a454218cc77d138612c42d887b52a1e1d243a6831906e21cc41d584fb09fe1ccc3cc87970a8215142b893c32bc61adc19f8a27147a291ca428a45948a391272cd2cf2291391696e829523992d6e96d829523952916144828f235528f61068e4503ea) (ReplayFast.packedGroup 6 0x5a6e026969aafc3261448757dfa93a5deabeed7c31e015f6e2d885b90c655f6630f88daafaf5bbc1c3831aafab1d744778fb129725964adf501380ee404abe9c3ff0c711e1e2d885b30f0d1d2e3a8874b278539d639d96430c3e39d2be8c23f048201aca4157cfad263712be6c0ad04e155062d995408a4f0a2497c443b843e088c1584437886e149c21d57cba972590abe4d7c9070a0e0479857c99ee60e1c78057c7a7825f16b609692af8701dca3dc61f28f553fe1f894feaf8323743fd57bf8a0e54a2bdec5b90d195d868a19761250d3d8e7b18385070e2cb2bddc05d0115516e3b8945aaf730e2ca8357b78b62170439b57b58be20aa496f479f8f3e0daabd9c32f05fd5ec61558692af5f17bc0239438af4f5e9cbd057ad83065b62a2dd45b2c415eae15692aeaf531614a0a80a30aaa1e1413657a78b66170434655098e2a5422bd2c4752ed15e8e9f8952881b3028c06c488d911a21d2bd0c5e90e6d1d8e18d831f05ee18043b156ed901a5bb21ecc6ad07b15e7e992828925992f0e5e19656af3b1df43cd564985661e0421f48cf8e76489a1ecc8cf07b2153c20d862b2c915e6e11982ba8ce319c42e55691880e5a44202579987b603babcac90327e2159c283871309925e544c2579788da11c41ed84b6af2b10943c757938c2a1022b55c55b2e7d54be16682d11605489e0c1952e95f3187c57c4d65a44e5aac6b257918012002c07d578f8a321244a55540986fe242c26e9408ab7307141bb95b927395e3646382c51b3d5e2e20680e703aa59ac23048db91b61d82bc4c2cd058e367abc3cfb129725e1a9cec1c506ee524a9c6d39d246e131c9c6490b8e760dfc1d0949310b614e4485578786fe5e16b2185392b7d5e0e1bc94912a214f5e1bb818321b64f5ca44577d8a1e1d82809c50f20255dde96c827d26415d7e39e873b1e31480e85f90ff0d92442a8fed1fd04fa480abaac3b5097e1402ba6c0c7019a0092affc51702e257fa4d2c5071349472ea3b85e1214d46168e584c723095d262d885b90c6d5cf60c6815eae4b064403753858be21e528b5d16b270a0964975556d89de55b2b55c3772d555c5620484032ab71794a1c537fa67a0d3c9bf4985897215843f6498393062614012540d8d3e548c36b84d9281a235aa91c73b2ab51d8e3e285ac8eb71d6c26d8762aa271a7c3d495132e292696a9187629123141c44849a39346269401249b5936a26dc012571f832202040dc54b783e207cc2a294b6ae071254b2056798e761de434f9678ae031464248859aadf70de41ba8ca2adb712642cd84ef09e611ac2a881ecad8f187c5d856ab86ea0de46aa422b84ae08aa8dcc74f2371289e1288a26ad4b157cb8656838e7a4742b37c73b2e99595e2879574ac77143cb6d547b8a1e51eab18c18b2c61587e28796cc883b193c20e51d786fa475a701c5591c05307e60e8c1ea7e714149f956118a1e564a3e5c50f2c7512ee25d87ca82b712ec0ad54698b0a51a2ae8c7712965475630191d4ab9b15bcbbe427f814609faae3c0a904d157060cd9682919f1614467546584465192ac0c2a11165222e2be888aa65f144499755638a3a595aa8ec2012cdd545e2b8962e899f144c26755118ef20de4b2154f98ad65442a4bd6fb293d5216237846d07c65d223a4c74d0e925384a6187b4a8d312fc1da85230e861402a2dc90f12061e3a43fc47710fd50f61d983b72b8150b6288856d299d4ffe1d983b50b7a16d428c84ab0c6610029e8c51b0ade16729e5c3b3272b145c0bc84d0a7271e1c2aa48918e262242984d39326b61b149ca52bb8d6a11c28aac5530f3522be2569350896312c498488af257609548aa53c9870a4ed63d2938389ce075a9c0c4a716194df6113829709694de621f82b2a6ef0e14b555375891a2c3253ac4731a5a2c34539847514e92c361d983b716194d461d983b501121484201534f89364cca99ac3b3076e15dc33f8454928b14844a25333876e0ed4b8053098962458496b824b261134b61d983b51a59064e29184bf076a1d1c0c98500883b0a8434840ef81de1074235464b939e1a3432587b09123158c44884cca6631214b0f532f8ada1342995c6030ca2172a994c6610da94c9e28e9496a6234c44711531f870255f2989d4af29765662988c0e7160d417e294853929f5350e40989170f4d2f262878bc92b2514f682f8d430a79417e6a1905f2142407412a90c8a0bf3b4c1998d4320be43221eac0470bd60f52973ccc106ba3d0a7b1cb4707022cda6a1cf6325ce350a872ca151432172a7b1cf6321c94c3e134826b00164c0a7b1c5850b02161c84483a71ec60e6232dc65b0b95228e10c88a2a61b0184045453d8a7a367c864828921414c1600780dc8007011400153038b6208da980c0a304d14bfe2f392df808a08da935c1370421488ea348a3ca43b182412051d38dfa0bda8b3c2570516367a8a8c73b2c21438e30490df864e090286dc1c52b7d43362f390b3807e08da853c5b90d2142662638cf0a07b177481e5091805e516a82fd0a10492095c8598e672211402e90e82309e973d2c6ba47bd8bae1ef2800c6fd02ae0bd2733c6091a6f01841234a858c82099229ed091150a454469b900122ce16142c085870a7a13b4180830d0616535c84c8e67214e438c82f90cd049e094437e81572016437c4a990db006e))) (q (ReplayFast.packedGroup 6 0x6262605d87311223a94602c1792e8d2f9e34182df05752246c398ea717ce61ccc4a8d272bfe3c2c60587130a3a159c2558089180a3c4c32f88912ada5e4c786489182c222443b98ef89e1b55b4c358402980b02242558507097214742bf818b0e7a1fac3ae86151809302e7858d27181661cc7c4865f1f121c4c3aa86391bb6187c95497a725493c2ec398c0b1d5537761b08f409a4f2f9cbc4989498175d445f3cbe7314d3016b6288ef077222541eb840297cf2f9cbf298730aba349c6028c0b1f220cd46ee96831e19302ebf28be71a4e30143aa850b30e6612c4548879066a302c95997a7255e197cae48f12981761cc3898eaa980b1d54c398c051816618c6034d2797ce61ccc4a95ff0a16349cc258f0b114e4fc44528fb1037a157428580890a42626cb4e80e102c20754a94818b1e1d3c2e285984b115221e475587132b923c2a693ccbf1972324c38980890e7a349aaffc3353129377eaff80249b771cf4acd4be7b1561d545f398731b763e3c32f8de3255e187cbde989e9b775f94c518be7315662bc2b598731b765d7c8e88ddb1bbe37726ddd8731b765a0c6d24dbb9e1a36ec32f861f23a24abc95587390bc2192ac55cbe731556256bf2989497cf61cc75697e5314662bc0de98730a16612c4528fb117ce062c0ea80e11d4a626c0448bd497cf142cc2597e530e62f9c28b81791e165a764528fb1037a0224c4d81b901c25a72c57d873066a2f52c51d7e530e6628c5c3850b0aba612c4548879315e330c19a8c552d06324ac57c50b066a05e464995930c2a23b465c58ad808605f2bf2d8732fca3aca443c88710260752bf2d897030653e4c398eab2ea25f92c55d8731d5d62a62a19826b14f61cc75658a5ae8e0c3ca6a57e5b0e65f9475658a3b0e63302bf2d7e52ce11f4e24787d2afcb61ccc4b97e53142060c8cf81cf120162860689898ace361cc7594ddf8a16612c45294b91bca37a42409671254612546ef589d86c23a42c4ad87317a95f96c4b98731d4e6254285984b115253c44528fb130e662741b08f450cbe4abcbde8f450eaa5f946e3589fa8ee4aaac4ec1bd0306075407081ab00e2626e256815305be62661b48e1cb12f61cc63e5895b0e63a92c49c73d1cf962461c094faaadf16e43474d278a4215742858d272a7a390c0b083b908e655babdfc8790eb1529eb1094a72f7d623e2e2868eb11b060c9ec81d4b11712841df844e80cb01a403254fb8aba53eac44c61f18c5621e02e8024b10b129c0aa58838a0e1c4cae458818306062c5f7587fab0a3c82b54d6a9089d602ec058b28b0e761ccc3ed85f06b23232c3dc37b0316524ac3cc2cd1b6961de25286969137226c4715875b0be3a32981c04501460a8c981826c91cb1c644728622b0e7617c7505871894e1142c37c35b0a16612c4588865115221e445288491f621cf41bd818b109a61449df831f0ec20e840ed870d0382015c2fe825128470bdca11823ca9131fd4a44586d86c22f4ac1dc5d304615f96a3b97e4af1b33bc1668c5aaf131474c1d48c7918e5e34bc48afeb0d70ee44d25869838a4dda719c5071c65576605895d8b0cf076c1d080e1057a054ac32c5df0461618e32f8713255e5e9c9595861ab0a31fac2fc36730bb0d6c63d585b88ee320abadc755068d5cc6b9880d6809f0f1c9f397312eb6013a2cbc5970d5a125c2a0854308d213ec3d857878a160dfc39d81832f0e417cc26c8a5309a4f4ac2cc50b30955efe2b197beb0af0efc289945f00fe100ac2ac0d102a9614e2558696b09f14742cd43c9879250b2426c73d03160c6c42694cd1022613ac28d5c911de23e47d894cd309f4efcc26c52b0b1d612e2ae858eb0931574721c50b1c85611e2b78a2caccf1374b33584581ce3a5ac21c73d06f6062c18f87610742289c0ed5841895a1be2c1fd28722860954929583d989e0b2c565583b895e1682c1cc65f19e560de16583a0b06b1cec8e8540d881a0b34a0658338c3e376ac18cdc92bfb187c7a841d789ca075a3a8c7512bf960be1688ee481b30a8c06c582d859636bac15c6df0f6160a63be982787221ecac12c2df2e5d608e39987230b95608624b890cb01b0f6c2488519156610042f7980d0f395b1628396c4b03f1c2c3ad581d8f861f62c0dc51909221662c0cc61f0eb5501ea03875c883f196420f581788f24fa2c0ac37f2c411ade2d786b6a8df1444a3758138a320f6c2488402a8bf0ed4a2f581187724cbac07c699282d5fe6adb97f8956712441ed851915665e3ac06c5eb0bc21002c05c2d11ddd3846a978e10b01320fcc03c85f07415f56287873b06fe5f522cbc6ad092e34bc2cb8598af1715fcbc5580589be1fb2c01c74f0f615e2e20680e708f25e2c0ea84df0fda202aadcc2cd0c3e56e2c00c40d130920fe43c94f1109658449e0975329120c6c18f86fd02ae20fabffcee5059a36ba41fc2f72846228a411c823107e0bdabfec37b1d0d5e167d894b92f095fee3be9708aff31e6c3cc872127855fde206888110b2137ca0b57f5afea3d0c1bf8f72afeb0ddc1c28fa4afe73ab4bf8c3771d355fbea418246afdb16d42de8632af7b16bcbde57eb8b7a171c3a99754a727171c2e183b7272518c67358630a57716f41da85c3076e4aeabf4c5b70b7e18cab3fc5072cfd5f9e02e80faae5f0224b9757e58c3e4aaabf1d4b90f51) (q (ReplayFast.packedGroup 6 0x14dc2c6969708c552a63a7838b0f6d45be2068fa181ce5a52799c80f1f622214452976e8fd7370c30f8f3286a745bc976824b262905de0bb87eb1f420d4a7ccd8930ec132667358632900b5374a61435382ee3ab40bb8c9906a6142c40296a51d693c3619a8e7c86a732640bb8f991d5a0d4c2af94a9100a5a0c0bb8da4900b201419a8f0ca95305dc757540d86ba3872993c61f2b253c760c6816f03713c360bb8e7c86a71fac40295010efa0d4a6f9c69f1979201678e8df32bba20126f9c1771d5a32646f994ae9cdf059c2664df3915253c4a068f0d1932143c0c1880502ee39bc6f98167094206940389326a81b3c340c1880502ee1fac39a94d51be53ee62af96829e1b05dc64c87eb0efa3c347dc532782ce15940c181bd114a229c7d8880303aa585c0e84f0d900a05dc3f58f0d1d493e862b8863b1d493e7e287861f2b8a542a402c8050fd615c431d8f9982ee3a9278ec17717a920160bb880517a9378e0e78436993b059c7554805900a32640bb87eb0a1e060c6f98c9d02c2059ca208e6e993b060c0de89012fea3f6a402c17719321fac2878183037a15fc78e8c9d1f423e7c6f18f8f1e863e6430f856902ce53d4a8588050fee07449f8834d09963f0621389849f3f060cb8c8eaa993b143c0de8f9f1f0e3274a204f9f83063e7c7524f1d8fd61df464c81771e3a3ee67d083732a0e5d6a7d0c183037a56fcabe880d1f3253c4a854f1d830632640bb87eb1e3a3e847c48f9f92023d060b094409e3b1fac64c81772eb61df4bb8874f0f661ec41b9957d14c62984af382fb29853c0ea6b84d70a26509a3a4c7490f6539be7cf960d1e8137ce7c6960d1e7533662f59438993b0584bf98fda993305dc63e4c97a4a609249324c6d89de11aa465c853119531a637e8157098e00dc4754c0989a25864a6b498b86b23a8a4c3d6bd10c5251639d840f0ec214a4b5f440f8e76567a177c1671fb5075e1ac8bd282ef0bbc3f58c0902ee27ac99394e30ae218ec28e859b08e612644a281bd03ae15c431d94e3264e103a0ebcdf91bda37ac6f9873b06fe1a7c3d48913122a221440881d7282d103e19a898728120dfc39d8fb9081e3c724c3c1bd1f823c8c166987a928b336462b8cd30e62332ca068ccc91db450c929824b24c9103e283818b2dda5bbc4858879063e0944ac943538a420224256835302ea5ad4ab688ed0f62100c37180472e5d0d4ea5a84ad0a4202244a29715061e13ecab8982b0f2d05de60495010fd5013e2908177009d0bbe604952518d2325c3f5833506b20ddc0e280890afe261c4c58c9b03161cf4b49987b1016203415e8c7310f2212ca808c6d06360c7c6768cdd06a60bbc25c85070ac21fb427495c9081e1034300805b2a11325e3f58335195e06f478097fd03161cf49e2987b101a21e44259501063e3d9c283876104a23742634cc092a4a1fac64b8c9906b20cd42858089193a156ca808c68993b163ca5088a52df2328a64cc335193222ec4528fb1278a39ea64cccb71a52324264bcc090fd639bc78180892a023274634c1c506b2325c634969330f60d5c7d882bd114a31b49de8c7098d30ddc0e28c990ab222b41d08357057a31b46344c97992e5bd466d4c9d86ee07142858521011210842ad858f115a22947d894a92d2605fc0dc8359061e31441d095b9057a55c464e4f03866a3022737c7eb18120cd404495011cde54e445288b11f62219478184a12bfe54a40c59866aa7322ec9de8cacaa533244aa482bd18da0d8c7184f03995254a477e4e6f8fd6302419a80892bf60cd4a80850b0ab6163c4528fb12a72229c9f881611cde1c2c285855b0b1e22c443288a910f222944248fb108420cd4aff83a1057a55c4781818b0e7a4f1418f876104a2314a781cdb9059a3c0aab8c4ad2be255c2affc37b1cf557ee3f581d32d6a60a2a9cccad278a3bfaa94d3c5298222ea912c37f24495026166861f28115496749835918fd538e2b8952498131fac60485710c761d542cf84af0c724aac398835930614e7639a946e9f2b1c2ca374f0b8c3e36ba604cf0b17b63c2cbf98c0903063e5463994e3273a3a6aa71c2bd0fd65ffc25686812be21bd418686a526f14f5e1278e78a73b060cb06835919f13e569ce9493037a32ba785cf0b1e272f4c1ac8b809e173c2c6044f0f938650e2785c1830fd63c2c1bb93d706ae0d64a54939d29c601c47d882bd02c22294a2096ab277a336c6368c709e171fac78596ab11764ef46548cad1e1b1cd4a6a4f0b8306142c3f588a929e255e40b0944118f65c6474c4c6d89426152605c7352a71302675c8bd70fd6060c60493bd2e3222947d894a9194d3026bc381831d260d5ca54835918da3ec46678cd9114a1cd42ba877d2d561e743458cca970f0d6474948918a861eca3f5d67130e615fc4488c0b170e27ac6048f0b1e22062c39e87eb09423e1a3f5c9eb1f0e141c3898563011214843f54f0b866a2e1a604c891312e302c283856330e63c2a3f5c7eb0c2a1d6478688f102c25e8a5c3c8912bba61ccbf28b871816141c2b1889118123c2ec2588a727e26284a948d27839e467a605c89130e662544f58c0b1f3232fc28581bd309622944548fb110f262846938f9b1f0a27ac7cc850b0942022429092a3029a11ec0708f9503aa57ec27397409a4f61cc4489895181632fcc508f85304a) (ReplayFast.packedGroup 6 0x15c4c6a4b07abf2081c0fd82050a3a319c68d8b072ace040498898d929fa388406d98d6b1b338745838e2905d20b449035567892e122cab358d781724602711ce231c4d404e30f9012b1ab0d9c7164e23834257e4ad0839d041208040038b071a36319c486856d0306387ca8a8491093a38a471196c31c41568670e95a118cd634e187942caacf319c7108e291c3a2c1c17482d12acd57e6afc95d71c3d57e6afc95851c3d57e6afc8e2d0ae2348470f55f99c5257e471058d1827a049c0f654eda9da3ba2c67cee9319b0d8464353d980ee14249ec90dab19707240f658c9801a0bfab6bc0392dae0eeabefc77d2fbd631e1b48c8693bb19e44ee46a78d4e5aeac62c1fb286500f60d9803d025a5eeac61c69f08fe1dc499888d7110252e4a0bd41709c61e8aa82c50d2a0963062408590abc7578c36f9428b17f1a04ad756398a1658e2c5ec90f0f495a5e0368242acb3118c45248ad8a165894a8844e190b6138445694b909b65962490c4a30cfe15c43cd87971242153cb4b47c78f8e20caa06c0cb01a6009226fc4752ed2137c4524def86b25032607c7430f6d196e25f84c10a92152c32d471b8bb61c6a5aecc0f1bde01dc5ae58bb8bca0f4a8d8c64123610f361f883cca86714742d0471b898e5174a19871ab1731bb47368638842f0a5c10b58b78d061142035c245048e01ac28058b58502085ac59c0130016023ac58c2a521994856c58921b242a092490b58b1b162073c8c758b1839e46541249190a343004c005808a896b12d414d828523414b8636192e087f71dac1fd8638845f177401a822eaec75d8c4e88402b15f154c0fa58ab83fe58a2c53c5e50c6d628e25585190b3162861c68000b13f1fb448787aab137017444c5899838e07b2b5fc207145945be4408fb1037a45bab1ec4992d7d05c60c881f701e207b2027c0890a4215cc1df97470942013c201817128be0324b1e57d78e7e5f5aa89c4772a254d2e94d934b2521625e1409462b12b092c12a930ab127624c16582cf1d5d624e59282cd163561be00a801b01fd5dee735977aaf7b0aeca3bd7bd28ed61ae2ac855b0abe336ac33d5971c29618e159879d0f0209c2c2ac6151c77142c71d58518a1658aac26c1ff0c75610ebc0811cb06360c49b486c726c160c636586c9273107760e2818b07020772c15c051004e042403c5829836a022ac12c0a904e15de600580feae835d04bbc57f5ac22096c3e555438a2e550abf9c3331c395f961b08c66afc7073c0b556df9c4e386471596df1a355f36bdf94bb2a215efe285859288c72204a5c8462af4f1c4cbea4f9582c23e52bd1c6ad2d3d5e66234846d07c603eabc9d4132ee3004c121576f805e073c05f576d8132030abadc06101215d2e0e78c6eae830a2414b829523915cbe3be94c6ae531cfc18f571f8cae09aab5bc55b0906164226fc57b0ab65ada22dc4df08b61fb229ac74f0f71118e232846309c614d2b5fc0f52d7e07fc2a0854508d65c4627e81ecad87103423c80e70ad202e40de81d509ba202c40788730fca5b0ab85d5871c3157e63c495f8ae0f12bcb1957058c9e51b2b6fcc671a5238bc0de850b2e0a38b4000877d06e65b7ca868bbd05de3892b82ce1b29835a4ca609858adbf0684b838d1b18ce157c70d850b2dbe5c1470c570787120e3470d8e191c5e319cb7cc55f11a55bd62af858eadbf0cd45de56db8aba142c39d96211cba516c48886cd2f7d5b16316862929c148962ae85909acb48946b256bf83fe5b6a734c5051cd11966290971e8a5b1964be640558a5a0152b5ac50f2dbd1fbe14187eeacdb0654ba54461870a0714073847d08c14dde314876c88c34ddc2978460aa77138c3d553c98e4e5352799c0771b91221e0e294b91f621de49e4453783165ad226ec0e7110e118a26cc7b306e6039c23e8f3309ba1364b3685372a754e0eb2a96be9ce71a0c24f845291ff18a41ee840090c73ec4a5c87a70f5214e49c144e186fe216c43188ff2972533473984e0ad7f22942c8520587524b728bfd17f022a481244dc89b0e2d5ae63fa94f11f6222a4b5c56bd890e57dab5cd73f0a5656fa82fc50d03060e1c39f970d20be14ac9e956b58e7e4f4ab55c51529b15a76b5c8914ad2f17bc22656958032007c1da80fb08d5076e0c181daac8f1434c255619a0be060c285873b2f0a6132b0bc4952f311496315961681b3011406c41c18a4a0702b0bc6270b9502be20c80aeaaff2c842438edca8470b4474e53bf897e5c1a7adc4870b252396bf188a490a32d242438f88909b123c20a846c8bf71a2c3ce45258a16062c1bd88ff074261bc39e82cd058e14942c785930a561b4cabf93be8a4b1cf40c588a511523ec442488792d26076c18f876106de015c2fe8f5b10a10706285985106f6213437e818b11fe0e84c37873d0afe07042c793bd0a5614949df880d10f2212c2748761063e173c2fd825111c907061bd83a10e7a062c45288a91f62212443c9693277e076cc21831f0ec2070402b82bf0bfa508aaffc1832ea50dde1bb95feac1b1054b8555338b0654ca1e5c3cb09a157ee04986390961579eba394d502c25c42ae2c78d273d567e20b826caae30e2c5e855398cbe10dc1d69728aa531a64b235509882a1224b5d5507938656da230c80f1f622214452976d08c13cce3d887b30d320dcc79981d90a56))))) (q (q (q (ReplayFast.packedGroup 6 0x3212bf0d5a1071a5f847758ef731d6146476057e1ab4207f41c697e11d363a84b1e95031d2e1ae474e869f25615f861a08779308256840fe838906e65f847438ee70746061cacc850f1222103c42597291b5e094494357e18ef215f40fe83892c7a6594a818d232ea23a3476b8ecb191a3b84acc840d037e5f82cb2c779308207f41c4996732ca3bbcc7585191d75659e77998eb0a323af2cb2c3732c86244443c9963ac52143c73f9961a64e369ac20d5a1067e2f6cc208be131d614645eb5841867e6102b1fc5152c7d65769898c8cb0832f4c1b08b80ab435684cae833f071a0dcc1a0984117be3bd477998fb8a1a5ccac20d5a10746657419f81fd30822f846da97f519196106c20833f06e6588448a94cd31f652bcc3658fb867e2e04ad0838d0a16657439e83733082588448888790eba1c2c2ae87711cba11cc2078615109663ec1d1833f03fa061c18f831b32c2321463d8c4f0dee1be412682510c9231fc96e94d5069e17b434a82a526496106cae838d07460cfc0fe8be31b6e5fd464755a1b2ba0cfc0fe838d06e60d041d199650a161cf4cb089dd2b422e0463d8c8f189e061c3bc9599081e244430a884b18fe0c7cc208253049a094434092dd22ca021411b55a18abe5684bfa8da311a636daad0c55f0a161cf45e98be30ef2103c72e861508e61be4340835d2b415fd6a5788a9250e21e4a7897f4b2c3142c39e996732c2157ccb194af1152234c943887929e25fd46db5963b2c62eaacb3ce9d1b46519c63d42ed861a0bb411b5961991e3224cb08c4eb2cb2f7c74f8ef52626322acb1cbd317c62f74cb0c7791ce965761c4995d32bf0d04745595d867e0e245e8838d1d1e39ec3bc83732c862454a6694af18f1656eba89959ac523adacabcef51dd6527c77b5955843217fc45e57e5867e5f941c69954afcb0cfccaa80011c5a5f9470d55a1ab4265567178c67160e386cacc8915299a52bc5de55a1867e5682b2cc47b0d3e5962c04c1ed0aa2536a9f3c1870e7a0df4bc19808833b06749f3808a85f71c8c17d59538d724dc244dd8ef0996176c44d57c18e1663baaffc1612bfd574ebe095d2b2a31544226594f83165bbcb94594d90ee10e2ca5c69f2cf2593ac02c18f072607bab3cd679300a243aa6fc04329be05f2ca4c37f05dd225e38a870f112d544e08595129117059c4455947892e1682ca2c69f0cbe4eaab61c1832d85650e0ff9706b28312bca8b45338a6613a2b47c56f2d7d45ee05c917a8d6f192435b968eb27f1624583593d921a51bca1685e5009653fc1f884a30c695c8e2619722830315dc0c0593b8efe513caa054c9a992542a0cfc0190046067cbaa59398942114ab7bc743181e5bdc3d959378b0a39dcbe8854b08254906920825724bd64d612a9240b2670b841d55931864e39dac97c04b079d0bbe0de850905dd64b6286992b830e55d2b1fc9cd0e4e15d44e1963e8c1f090473b860f0f6d64a61208e770e9a50a2c93c24125ca08fc2de80090815649600f802303964efac64c7350aea510426b8f032d9e6324189592389265aeac90c5e30e6e16ec31b591f874a0002c46c4832bed5bc610496f0af3301dc0e2988cab17128c4865243837a3f6a72ad7512b162432728ce5508ea3942348c6490dbe1a427dbd799020123a622194fe913b17f4311889d1f6d0a0614282810cba09cc921991f24da5dd4148926711d20c2c90c48e9806e23a2a2ec03728b9647e1409243323b09cca0e48e9a83a49b42eb97b524ea131ca2e886d11d21e3438c86fd060249a2c8dc01301a9474e0ab91d285030a0493b524fa4860a149275919898e4a72c8bc29704fa49ca137c6e904dd645602096ceb22713ec3b6591185060a549214cdb99b602ec590590f850649da5b3cb67016e02ec670590d850649c25b3cb67017a2b72c85d9053213467c943827924ed641e2e08694b20b09cc06d48eb82ae1bf44755903840a05dac80c1872915218e1bf88628853146424897132d75108e2118429023963feb118500b1fb1de43d345ab875a176c1dd886910da23a438b85ab0dfa12ec3dd5659acb22a7ac7dc50b1c9d63e62838e4f8e261cec72758f5b1ea42fac7bc6c50d9e440ac7ac78d21850bee3bf82faadcb5b94bb944cb82ce132a472c8e5295d06160288185034963ce389888eb1e30824a0143c38ada1444397942d07864fdac77c5651cdd5aae39796aa811b00ec046801301ad63b62b2816703a163ae100959cb1d33ec4b6458e7840a527ac72d3c32b5d638e3979542b11739ac31a5843b0861642c2bc183121538ce43c8e32b00f53c4c0343c38bca1db20aec3c30aa21514250974731160574064985702e50f0e2a8854509420f0c067844ead4f15dc34596a6b1c3147c204446788ce1ae264cc5e71931637e3a18891280563761b08c4e86a7637495c825306a56376113825906a5636e39d87a8b1b3178434658d78ae60efc22658d5aea206c4a37587ba3460ac470e55b1ab62163aae9c61f2ba558d608481a4aa4711fca91556f82c251baab3c1bd30f5028605080d68593231c70e95671bca0b2457b556785820b0c5a85421a32a0424898437786ee34c41ba8d32a6235084062500b853217648054e278b5e55ba711d7b72c6938867488d35070239f21aac355062e39ea583ce271c462ef4afc8c67040e387428e8b070b32) (ReplayFast.packedGroup 6 0xd0474f8ee7164e3a2c77a9599122a53349dc950117bd393e07b8eca83d703e407b8389071a07ac7728e891d3a3b747278ecb86823bb2727c55911a63bc20f5c0f91d020e241c681eb1d1e2cac7758ee3090e14141a08ef5153e22a443c93271b6d07ae0f58e4f1d020e247858ecb32bd3c2e2438ed986822c9a765cecb2b323b5e1a08e9e9d972454a668a9f32c93b261ae8e189c9f07ac07c83411dcd07ae07c837310fe07ac7278e9b0ef23c2c2074e4f9d020dcc7278e991642591473fd4bb2771393e39d87551d020e241b985591c9e1de472e84870ea5393e1c48e7b030e5c6463d41eb81f221fc1c481eb1cf63a6c74c85591c675a0c6d1487f8a16141c76d41eb86e6591448a94cd01f23a040f58edb1eb62c820f5c3732c8a244443c8e81071207ac58b932715e507ae1b99645122a5334488887901f20e2443f8a9f03d61594643487f890e3a1c9938dae83d70dccb228915299a03e42c6815f867e2f6a07cc0f707120e341b980f902be21fc28c959d03d63bdc7778e8d2c8a244443c97511dc2141c9938db483d75d4407c80f71d9203e43b98e4f02be0e241c681eb1d1e3b8c766873d0ac61c4c32f89078f1e38cc48341eb82be03e4727837303d6158c1b0871328b6197c640487f81f239fc43f8ebe9cff0dcc07c838d1d82057c07b8ebb2c8a244443c83891d9639fa727c15f01f203dc1c4838d06e6575c75d8e7f1d82591448888791c9e3afc765d8eb0a066582727c0f92bae21fe1b08c7e82bf057c2b795d728063af20afc0f901ee3a041c4838d1db21de47278ecb02be52b4a01963316423b747428eb71d8a32142ab84910e7e197c05c887f1d9d3b2ecb394ad293e3b82727c38d1d0203dc07c8ed907120dcc25c8e4f1ffa1cfc84099670ef215f4a01949f2c6632342ab8ebf1d9612440df8ed70d3e1034c4f50819dda527c7774e4f81f203dc2b18ec9071a3a0407b80f91db2393c07c87791d020e241b983610cbe31e45658c7f19161cfcb1984911906630ca89887e9db31624595995b1de23b0477a99571d9a12e4b1987730ac6121432f8c8f092206fc05c8ed90af6103442c994c9ffb3a34a4f8e8a9d930d846444e4f86c2322c9e88c8083d70d84642417f86c23b820afc361191503e61c48e7b071a3a8c39f80f71d3a3a0458c80f92b3a16842ce8ea118f6155c2b787711d2a197c05c887f1d2e124474940f98a323a4a07bc0f702fe0804ac28e9281ef05fc1008d232b0a1624740838907460cfc04981eb1a5e125c2a085450b42255c27784f3048211ac23480f701f21aecc858b070b46369c727821f060208ccc20815f004a2f5c4944e4f85661b6c25845a386164ec415841eb82fe0804ac28e81067e024c1d197511a460e241c683730b4615142a981c903d61674a538503163a3b2472791312242580c7fcc10b22353b2669197090f3257e406d8269061a468a727d4a70a8a500c0498e4f0142002411f90808b4705fc10095851d020cfc04983a32ea2348c1c4838d06e6161cbbc81ed09e613e40ca959d0b3a5f44a5385571d9242040499131225a614c89080db014609ccc20912f060244ac12485a29d930584c97817d06060d0402197e11d92446c7fc8ffd034644dc89987f5084e0d42840d4a7012661bc88d9131224e4204890586f81ae0114a538093226244b489582491b4d5de60bf82012b0a3a0419f80932ea2348ca53977930de027cc29586fb19e03fabbcd86f15fa5de40be58cfaea200240498afd01ae529cc29d11b224e073c63f4e4fa236449c0e78c8b1c9e3232c20d12f069e44caa53cbd716393b267668ec91d8a529c76557f586c22ca2bf0cb812f970d845f04bd79b4e01dc5eb417f874a05fa5dec35d177905fe1c68373068205fc7518e9b1d3e5f2cbf096391d415f861c68ea31d020dcc2ba8b1918f6157cbb988a52972590c3b797091c3602dc8cf94b501b55f2e74f83891cf63a642ac8c7b2ee622a4a789685067e2f4a0bfc33f02fd5c2e3bc964329765dca712cbd11c4a2f8a0bfc34107120e340bf8e6d9cda633a737c3611dd139b61b98e6d17c62f84b1c8bde9cdb14341b98e2b1cda5ccccae4e6d9d1a58e47454e2b9d1e323c7158ef482ff0d047408389071a161cbe5817f1d1e323c77a8be31c570e8cbfa8db682ff05fc5e88e2597025be45ef417f82fe1d4e58b8acb2df22c9a0bfc3a302fe57c43cb867f1166642c7158c671c325fd46cf417f8e161cd40bf8753190a0d7471247538ab21d4c64596e518f11d4e1ae970a82ff0c3439a87230e16143434082b3087e195c2dc86550f361d4c37886f50a7e155cba484731cda58240bf88a72dc24fc46278e6f1b595f2e1b98e871dd62c8c7738bdb0ef2061c6d796572f961fd2b1fc73f2a0a2e02ad0c3611d3154feb1f83b313993a06ad08e811d366334bf04e83b18e2c1a740c1fd1d063a04a9f96291d7554feb8395851d793a0674197e1308207f41c4838d06e6614ca9f8e7b1d1e3a243bc81bf0afa590c691890f2ea23a04bca8e84b0a7610428797e103fa0e341b997511c9f323c7278c849d0758f4c2081fd07120e341b998531cf63a3c74187790d3e1e9c48888790682658c7455853afc261040fe838d06e6614ca9f834106c23a7acb2c3411dbd656e77a94ad1dc554fe39e953f32b5614e64783411916143c7278c7f30a6)) (q (ReplayFast.packedGroup 6 0x229c40189312a6e0d844798a8b06ba2aac05889f10e525a9a498c3b302c2059c7788a9888b70d0422d8ffd126229c47fe897714ae44841b08a6d2eb25a7a22dc343005a3ff4503877908b6298c4a589310a1a24dc4d489b514461cfc1c1853b2e76299c8908a56936b393c28f8a56926f0d0c7fe845b129600b44da8a6288b7116c19d89f288b7279c4c6891f125225b40168a070ef2143439f83830a765cec54781870af606fcb998a752c12229445394b90f56116c44a84b9126e07f407b9076951f4c4c4c749e7931a00b450789b5870a071428694fb2b7e3ec440988a5122e281c55093bd0b2629d4927498d8686251a25ad37d09692616b4e9598927b5a84b64493787660044011801f003226c44e689b4923f00b4507453b8a7626342b58565151d14ee2ae945a83bb07140df895e805b3ff4503802d123e077449898e7127a29b20eec1dd135207ec4bb949f126d11960fd984683bb16040c98a230af60ecc0e981c501ce0774409893d14da27342b8951712ee649452f84730ede1df425c856514e214ec232840d14ce44dc52d493d86c225da48fc34500592006073917a80e70044011801f0032260c1b08a96805b3c2c5048a07005a3ff4039893d13ce103421080111e16008c0be85810af6007c25c8561130a0804104895f01ae247c0df816708f202e4a9b91891002165442c876f32492616016851b0022008c00f80192b3a26144af8361136926165038ffd005a01cc28d959d127a54744c29081246625f2840c99d1332108450385c30b7a16d4359868d328a263a4c2c51b2b3a5474a348e4f081a15ec0df8985121e42041b08aa7155628c434f83830e7e1eaa840d23314f70d8453e49e7881a3c2c28d857b12a224fc4a081bf2a3a63ac727946912b625244c283830e7e62f249eca07005a3ff4039893d0ade4f74a018201135924f628d89af130263ac26ec361150d01ce4d4897700e6296c26e893786c229b226ed517093a295a039cf0b14be12e44a5897702ce15940df851b1c9e008c2e382ff002205f42bd801f08421034039893101ae02e4a9b918706a22002039c42102ce170c2da81ff3286527c3468a6714da11dc32f92370956295a016cffd140e00b403985712a2e11cc49b894b09ba24c4c518a5689bb0ecc4e68a5f0ac2060c20681c5101e13743b787790d32104c5384937a93e15c41d989cd0f1207140e98581041264943b7877d123224d48408b210ad2203a49ac40d038a15ec2b08985101e202cb3e893c923310340e2857b12a224644ad8985101661a2039ca0100e622164ac8361127d01ce44280111e16008c0be801f03a6072c20681c50b0212fc0399469272624dc2ab9233101e24ca039c183038a074c28d85810e8624d40cf85432952166434c847309ba01ca49bc4210b6a170c346801f0046074c0e581c5097e51a49c98557101e24ec49b8b21123a197c0b3923c910b3c2c0e9820931e258a42a1893513ce51a4442895893cf1dcc4a68885910a29fa49ac51b0b021d0cbdc819e910b10340e2857b2cfa202c4c28a76901f060cbc5402d83a63ff40168411101e4f7452b480fa26e15bc28d8581097e008c00f81cb27261d0c0cf9759295110465438361130101ce48e8361127500b67fe949f2a2e00b403984a5068224c2039ca5b041224d2016c571076627343c481c503a616043aa8a070af60044011801f0032203c4a789e7030612e428496d9324a2604405880d0ede1594403816727e253c43f684cb034a10440168072901f4f74a458a7b2a2e11cc2b88581038a060cb6c80e703a664943b7877d14fe11964098917101e221434f83852a761192a45d3dd129951a63bc87731555516e2af855921014ec60c7946894eb11cc53a8d2d14f9493e1d98a91139a2a9a919c4a91a5929ee89b93dd14f545562b8851b2b1944de28d94fca24312b46964aa18ef21a7c3d34a8f87662a844e68a8ea1030ecc0088023003e00644c189cd13313ff61ac896c9e170ecc397942c9de3145439784d49d97142cc794eb98ada4f2a740d51d1cff1df4c924e6d8b02146cbaa4e5db22e493a727c7470b0e066cbaa4e2ba50e09449324e258a8a4552602c0e70fc6557258ec56f0b3119c633e867093cb15c42cc45ab8a361db21c4c55f23a2139c48041eba466073c8ed40f7874a03da039c0730b5503de0f580f901ee633474d40f783d603dc7408389071a0dcc4f28b1d03d60dcc1c683891d0203dc4f2875306c231e4645873f2a0a0d145c049e58aba2c6473d8ea31d3a121c39f89e48ea707ac07c80f71d020e241c683730eaa3894715850b0ea639ecb998ea28ea71d4c58ec361191d1d4e3b9855d0a161cecb6d87531cba1c4c24384812afe2ad458e8c05163d38ae3c48e9b067e39b2712c0f9071a03dc1c48e2483d703e407b8389071a393c0f58e259dca3a2474e8ef12df232220f5c1eb01f2393c76585751d020e241c695010eaa0dcc75c8e2b1c4a2f4a715c75506e639fc3a98e2a9cff2c649dc88a91cf6061c7858e928ea71d54b228e7f0ea53ae67438e9b1dd62f6c3bc81872c863ae44888f0b8a26522a765c0f71d020e241c683731d423ba477b8b291dde53a43bc850b090e39742af8c8c9c9f07ac07c8e8107120e347278ecb1d423ba47798ef716523a34acc8915299a4ee41a28be09d9703e47408389071a) (q (ReplayFast.packedGroup 6 0x142c2af81bb08f6163445288a91f6252e4a7881cb06720c244a3841107165a1426f952b13e5104603989770abe281c28581bb08f6163445294b903960c242ba81dd14350e2e54c98a12a5628e2184c33900e6157c50389770a1606ec23d858d115253c4184836112b22a5cb42838a861301cc4bb81bb06720d844ac83b314fa144c184816109aa1c2ca4a838b866628c2184c38913b1080e29083b3076a5fb420041dd8b0a22120e5c7792cc906ee0dd8a1080e7283c0dd8977005a171c2da80730396558c75c8a5b09b9072e0dd8073131e25dc008802312aa24dc55389b512562a440be8aa902ce2c244d9820106661d4c7448383246101ce4bb8a070022008c00f8019082201cc26c8203130626d44cc877303965474ba881dd12be20041048981123a159c40741cb933215b42888581097e008c00f899d2726072c100859b2d1a260424e897c8407281c4bb8411037601cc26c85c30b7a0c24359820315321cec34f9227256208044d8420386120d845038977082201cc26c850f076650b44da870b155651a434f820286130d845038977082201cc26c83b3003e0064a8e892b136e2a5c997942d2ea20c2438582092f8e24ec07e8a3101ce0e2c9058349241101ceab18eb900e513664a8893f136a29e2208c4c50b8e00b42da84110f121cdc38981bb06c21e242e185b51002260434693ac88230044262802309b205f40dd8977005a281c446841112b2059c2b093ff14f91586503801f003224ec2b0951d136e03f407391ec8ac3281c2e185bd0d662aac34f923e882306fc00884c5004613640be81bb12ee00b450385c30b7a24ac35984110ac214649ee98eb129e29b44d745618ac2059c4a64561a47e1a7c53f44119256158420684770822246453f492b8ae2160474049198ae2160428c93ff31d6649448c876f0efa24d44ad488d8ac2160449f89990ae220044c0897d0a324ffcc75891d03ba257cc92876f101d15862b08565130220069ee897c89b325dc26c956309db170c2e385bd0b6a439226cc4c50b8e00b42da89772ac61cdc38984d889bb1cdc26cc207256510462bd8779329506ee0dd8a0f067225dc503850b12da136426e9381128e10442c298a1000254ac3be8373324a15d427690db101a3ec4a7888a52f4a2894b428a8289db628428589af111a53ccbd24411a7020b84285841115165e944528fb109da26e40fe8753075513b6b4984df866628ca208d381140a1de40df850b09be42140fe841089bb200426e847509d920061d9894b06c20d744f644ed86c2170c2e38023003e0ccc17f827126fe12b453e44d9925225b42af850b067225dc503847d0b1a22947d8880109b213b44ad836112b26284a95892b128113b62af850b08fa163445494f1114e4fc44528fb106ba24c4276888d13e22a64be095f0911b0044011801f00326284a9589b12d0a268a26cc55f0a1611f42c688a51f6222341ae893109b213b61b084ec89b315d426c44ed86662764afb8a3089b313642768919314227c4499c7352be1246673f89b8911b256c2c2836112b215d4442d8a11cfd200619c894712da20041b08a18900325b42af8a0708fa142c2c6835d2df2229c9f889771406155c400870b2be20ccc4ef48018a1663bc50445578a2613662ba83b313cd104650d959713410ce619f8976837725dc008801f0376081ca198d232b0a12bc06b841112ee081c28e8581005a0ce426c89ad2a3a267a26cca07003e00640e980fd12fa2004499441192ee558c20841bb92ee281c44281bb041258a4aee960529c65d442ab894d09b226041b0898c89b32824206857b097229f44be87732a4e06fc44641bb89b2253426c80110376007c06b888512ee29cc48c82011341246600880232ea205f44be8a7702ce460c05c8932910b25dc2c08a0703a6297c10484d90376299c44299250ae229ec4be48858ede24643be8a75110929e61b0895894eb1dbc48c877d0822071453b8561101e24a248cc91914da24d453b4a6d93022c245454a678766298ec69932e94bf004401195852ea205f453b894d2442059c4be494983064f6248cc919129d24aeb498949126224aa52dca910e262a9a52bd31d05124b1a3dcc5430f71288e16883a089b30ecc00883b50032146425484d893cf1cd4a6749b5876626a639a942c933f063cbf5498d950e26dc4c2c1ff2bb925de7fe8a009297129c06898b6923f15cc9e544d98116100a230c49f0d06635a22dc50f2f310cee9978311285906ee1d98011076e007c2b794fd27ba128c28896a9089a1a0c06a419f871e51fc0cd98ae805b3ff4500898d08b600b448f8a0708fa0cec50c89c12daa27ca016c4610e8616141a1802d1ffa06ec531952b2e42067c28f8a7883771184b4f86990efa1d0c22d83431ffa281c0dd8a012a565c844a3855b0022008c00f801909b2268cc46899e8377281c23e969f0efa0ecc4e68585130a252c52d8a5f0aee2a7c9df88a70376200c4bb98ed2eb202c499a4985ae4228143be85850aee6492230c34108c123ce34595ae88c3281c22d891f08fa3ff4016834311e61184536855d294226144da89a888c3247c1a18ffd1296143422d8a0708fa00b447983b3139a297c2ac8a9f08c222944d494b92b3226d64da8a22926f0d844c748f392b62a8c23e88f3133924c60e297ac91e714341d981bf281e) (ReplayFast.packedGroup 6 0x251e3c68e2c925300ec25f84c3013e621a410d8e911491e3e2b984528b8f171c14d82852369171e8e482832641170e21890e68b7b16bc2d886b48b6b10bc87540198032007c07d455780ba26da29dc53b23b64e3c21793908a7714ec9cf842d23cd14ee215843123c1104605480fa87670e44c01839687171ad4a40882086131f343354203a7aa0e420f2c56f0ae2273a0c9d82f1645029e8c291c280e75b44b4f4023805a008c0398493140501ce01181e50406029c5008023133a286c1db802d076a11ac0398a0f0d7e170c2e385bd0b6a064c8728b0d140a120c494838b01ea5e1c4d042038046267450d8073141e029c50085c30b8e16f42da830921ca2c34502855b0406284c285858d114a52e4a8889fa8613008c4ce8a1b00e6283c01683b5076e11a434c81e50aba142c738965084070c2401140a7805a0edc1da846b014e03d44d0802301c201cc50786bf14060e2c6968183142661444b641e58612284a0c9c073141e008c4ce8a1b005a0edc1da84690d32142cb288915299a5bd44b640a78046267450d802d076a0edc234869900e6283c4948a031a5a284c28580a7090628144c68a19309652ecb2840a7a546256c0fc894712da01cc50789290046267450d802d076a0edc23486990022170c2e3801f0b7a16d4a5788a52972280c6968a132ca243945868a0501ae563a039c023005a125c0c98073140208240f240738046029c016849712da545c03940a78046029cad18a0283cb08044ad40a7805a008c2cb8a1b14261cec1da83b7092e11a434c85b514321dc4b28890f1222240c43c8a6714121c4c2b1878f0cba263c28387590c2a029a0c9c02d076a0edc011849708d21a642cb8a1b0b6a58cc4d1869714262864504873b0ee2594428387130ac6243c488890310f21e3c3ac865d0c2a263c053cab31405008e016802303262814245856f0b3e00b40118193140a122c1d983b70ade113c1da94010406160c25f8019024a256c053951d0aaa28044b6877d00e5064e0c9853b0822080c01187431cda280c01683b3076e007c9ef981303ca04acbf341938046064c4f285191405064e011819300591046011802d082215c4b808a028823104429dca111432197c2108023005a064c52d4411804600b40c99632840700b401183b5076e170c2de86b508d2064e2488a028047008c01683b703262684a6d8a028327008c5078a03005a0edc24a970326a203844a3850d030658ac4b64023940628444948023059e2702011ca0f12522844243802d07660ed42088a130a3e008c070896d0a7628e4c2188b101721fa4502811f09125562011ca0f1252008c508802d133e4f8c50296b7114a22ac7d888dd0406064c50c44118046283c5088929090e00b41d997bf114a22c44558fb10fd223744b68411040628640c980e1023a02c405c8a0509125424a948450882300b42e185bd0d6a267ca8480e1278e2812101d8a12a5627ec4d0969313e5064e01683b7076a11c49f1869926622812011c5bd0b6a170c50885c7141e28040118a1312da280c0c9894706ce43942ab8a0902ce0e244e0419392da008c5098a33125228440168011003e080c2448a0501ae2704bf682eb0172187c8e34023941e2804508802d0b06104450493bd114a22c47d8886512da008c0c989f313824f14abb89a106fa4ec450d402394661044504896d0022008c4a3817d042a059c175921a882328041d989cd0821296e508802d076a0edc23485b5139e296c9ff8a0294b728144b68011003e24a406b84850172477a51cc591141d28ce5008a1105a224a2270c37f09c11c6e01b871a944b0ddc7104a078062402a4f8c1fd2ecd27b601797e2928b142c4a2497d8ac625f20e8c27703a11a36282868c93cf143c72b49df8bb631a24dcc55b3119132e28484ca936f050cc1449b38bb2625a13dc27b236126c6152944681f3080407c45ab8e8616aa353c50931dd106e20d86a6935f176ca2e49ad807e5d6a4d1c5711a5d256e1db895a933f4aec016441f85524bfa001c2af000502b6056841e933b4ccc0164999a69e00b24c7d43d005926369ba802c8ec7507c2dc946c89cb13943b143b18ace54e202ac3b100a9260e2b8980c930315ecbfb497d8a0e54f24bbc18b2fad257e0688be692b75a5401649598a1a55e24aac5712e1124f62af893c91d71e3447549518c82026c434886f10e2509446687df04ce19ac1b080c4929f4e9c97c825922ed25361c980f70735250602383d508925d14b6743cb8ae60f2a49fd6d326e524ee49d893f25aa0944976493f849a09249ad493ba62a4c1c12b92b8926f151468e493595762af46118485183107c6ae381f0845b1764116428d851a24ae49586c50d924a92495d2810d8249fa0f8c1f1039209a248ed2b123ee11649514263a5624a8c36192ae83a3191c1a7826282d30814bc440b58aca02d40b481d0923315c42cf89e5115f1474105488f86c664fa446c4f12851221630f82c30dad2006389966e8ea71bac2d044d1a99e0c4426846b3898e4632346c167111d15869e0914b1cad13b6104970689bf0824b1441d9837a076226ec3870e7e4a9c9dd44d985024a02208ca1906ce25b21c5c947142222bc50143398dba47840859360861334b4501402d805a27ea039c36709d900b60168073142506ee104975080e725b4503897700e6)))) (q (q (ReplayFast.packedGroup 6 0x404414781cf06020c348039019043a1bf408582a5202a1e743c689970b51042e25e941d18e2131c80640978c1216bc0758057006242d411182bd097e130c01f8061046e009415280a91172025c8249203039e042c1184097806242d42d7803f046e12fc261822300c2009445c80a9054a152c29f809706020c34193833320861e7482590450f1a1e7a04bc031216a16bc01f823711720a9430480eb00ae0af4085809722061b140e782319596322437984ad066a26b204bc031216a16bc01f8237097e130c1118061004a22e404b827301d6015c18a8301061a0ccc08581cf2ede1f643ef88410f9a08c486a9001222108c645a985d18f903ae02b8031216a152c29f906901d6089c11885af0c12419412d8a671fee0c3482d803f20d6087437e8237051e0a94833879d0f1a285c2d44231806242d407582270446152c26084bf0a7e4b3c7fb825b14ce4194186905b0bce41ac2e5864f20ce1e743c690e31d420d2482e40eb8446130425f84bd14264154145825704aa41947fb85a70c12254c81d90610132042c2ef8231103a1f74061825f0c9e55ea02bd06d006242d4111826100ae592c15e80b105762a044b681cf2162313c05fc2491435015e130828f039e015c05f80eb207e410412a860d259e3fd2075c261142600c485a82bd0162026408594570fb2506407582bb0bba422c50390ac81d7088c4b680eb146618348458257215503ae18988fd211603a61918e76817f015c1478261142600c485a80bf28ae1f64a0c8a3d1066422a05fc8332081015e01890b504c2284c14782230caa015c14782bd016240fca2b87d90f8602fc84b82511c9102fe2a5853f12da02fc15d879d2136251c84e40578d3209241148815103a205c41287e10fba20e482780990216015c8a2945701860b5c169823b01d203ac30093c5081a11dcb35845e90671834bb886ba8bbb1834bc94261806242d4130906d051e0c3411186551066073c2ee8c670a9614fc152879d189e094450090fe8bbb44141288c4e84c30984c988031216a0c342ee90568fb71f7442245dd839e152c29f8837263642bc152879d140242b2130c301006242d41118655106613dc27c8b3d106e0cc41478261214a415c8519041073e00bc0e7834910aa515a130c28f0bba1f6c130905b054a0d2418b8e308bbb411486e85dd04a2607472447db839e1f6c821883b86920c5c64847db873e073c017828f28ae1f6c3ee885310760dac169834904a2434241bc6550446130425f860d0b9608d498d4833898212fc30185e70b95098681d906504c2419a2eed05d2122411216ac1cf06d5098608586cf144d097e833843120c102fe26084bf2c3500c641b8a11106e0b5413c809b006220cc12f8a5b060a297c83585dd0462205440e94250fba098405f4a5b8062089413c809b060a296c4b68a5f2ede1f64a0c98b5046217748864a5f859e367a52dd167220d23f6c1d82310bba441212fc22704be0af405882b0906720cc11388fd106e0b5413c825f057a02c41588a5b18ea130426182ff14be392a130c83704f2026c26084c304c20bfc52fc3331bdd296e36e910e906700c413c809b0bb220cc1184a13806200bc82a48fda0da073c13c80b10a7e097c15e88fd056e15242298c6f106e284c1808a5a8b6b10b42da4a5b805e09e404d84bd14b60464216842f2ede426c87590ff0fb2254ca0c901504aa08a252dc4bd21e643d484a8a07086204548738953201d284e13c80b10a7e097c15e88fd056e15242298c6f106e152c18083050f3a38b450990f514731e3487c4a13805e09e404d8119085e5dbc84d87d9283260ea47ed0fb106e0b540e7809b005e046413c80bf0fb2506447e983b14230c0484f48fd844a25b4883483791fa4362419ca1310290b5641b82d511fa09e404d8a3921aa416c85191a7005e073c41788330f861f749eb976f28ae401c8398107208601745084a39860220de13c825f057a02c415888372896415241bc2bd0162097c16a88fd14720ac413c84bd060a20dc52d824904ae095485790ab2006073c4a98c71098e42a252dc2791b3d28e613c809b21aa428c84691a70492488a16ac8fd04f2026c16a839d073e20dc01781cf14b643548659073234e20cc3ee976f28ae04548219007036a28e252dc1cf04f2097c15e80b106020ac4633483791fa09e404d905b20d2469c1808305105e4154835941920790b5647e82790136297c3048a5b20b641a483291a70d92509441b82d504ae299e180905494b709e404d802f28a2073c53391a714b620cc86587dd28ae410c536c32725c9299e26084c314d9297e47e8a6714bd29b686a97b321c1299e13c809b14b643548d388330fba5dbc08a92cf200d297e47e905b14b71304261832305fd215642a836a91fb0d3c13c809b04c220cc3ee906d039e23f4bb782cb18a528e60f4812b041528ce26084bf2dd1227e3788e0e8d43191c8d386c90bf220d444f86a09437094484b4a19a3a61f144188260942750945424a11807e60a23cfc39f06923d22178c79f05e1283e0b38bfe94134f5c1279448940b04acbdd4a03897a13d427584070812110cb4d4a018f1a32324fdc04119b127ce2f086e70c6925b6301896c9383179420149a3864e4b224d0c1490b31263ea8c93bc92db130425f85e12dcd256e01d84f509d60244045813b0801) (q (ReplayFast.packedGroup 6 0x284e991828f04ee46f2508c2832399281e13b828f237d28062a789572b6d171e2e3827705220a3c8dd49df8036003406e49d7807603724e0c5b10d7926f6c1f8d9e935b325c9434997893611aa4bec6f50de212b4ba44281850249ca4b2c2c12261251e2ba84d6928722ec780493d8c921b6ca3948fda95e5dcc5fe40d58036003406a46258c4a5262475c0473175233615e811b021e45fa17cc5af05f12236446959c9193060c286893c917f250cb6848bd8ade613a45bc5bd286a1ae42de8ab28bf7154c2a297268b7716eca26431795fe2bec32f8b0285ab15dc2fd422f9b42368c1c18db680af0e8c19988b7045e4a6c02b8da0845f22dc19983a304e60e7494d89bd1b4236dcc93838324ca0c5c948830306020c149109253256608bc40d885305aa0db48cf878d2f5522de19f8bab07464a6c00082dd05b60ccc6d883411b4222dc68383811b4522de6da98dd2a3a5984a738dd11baa375c57a93b928e222a4c808dce916b0cfc04943459a0e368c1a2836118b90d166d0834529820d8463043459b420d146d148a1a7e21a9a1a2c3611142314c62e82d7068a2dfa450c8a118a60d6c62a48a186c20d9c6e3478f8d06252c06884a712be0adc3f9852d0f1d1fe60b387f92a15227e170988491331054ada485583fe527a423c725102d21061be8e5e90730d9c7504837866a39ea40bc51f0e8657ca40ad42d27d651ba3f0c4972c651f0e2eb803307751e7e37186e508111e0e155941c8e5716bc85346ff8aee114a333c12711310f4e28a83d28c4314ec64045f7890e4a8a2e1c3671dd116d660f8c1d0a0a142461244bf938218e2238c7830f0a530cb44445f8d06034422943cd8a2a0f3200cc3b5005a266400c86ad08e10f36169872b0ed90d561aa926485eb150c2ce42f1871a07f4c9942d7838a6242169c5e50bc6533a12fc3811e69023e006808e8457079c1c84229aa4206e210cd8a3041503ae24584152cbe57d205fc5b50b8643d204bc0970d8a1b4487b4097a2161b2c87a40579b6e0e1c6834031812e02fc509821904be08a440f87cd00ae03ac04b80bf1426086412f8031216a08a440e87dd20da073ca2b940b209d03ae075910704564452145c5e5079903ae25e9115221e1764362863f01d6199c8788421085e17941e690fa84bf02fc84f42318b72507a10cc0bf0516427a05fc0bf012e015c01890b5051e367c152821920ca43fc0e798f70461086602b8097017e086401890b5051e367c152825f0462073c834906705a617e42e680eb11421882118c2bd04610b4e25e906920ce41842fc969b084222fa12fc2bd0d9e480a10cc28f017e025c02b8031216a0af46cf82a50432419c90181cf04631bc462f4219806242d404b8d9f054a14fc05f8057057a152c25e98f706020c343ce82190462444488290d70bf217340e7815718b6317c4b28c630de611cc12f86ff309225f462e84310946316212fc21d0c7e22dc45e88c9108e03ac17a873d12f908c63aa84bd113d0866834906520b641ac10e86fd0f1a275c2d440c3a0ce443426390ea817f030c05880bf04c2025c10c825f0b6a073c878843121ea0ffc62b4219a19a09cc058853f017e15241308455012e015c62c81cf20d2419c83085d701d600cc0b2c8c9021721ac1dd40c3816214fc05f854904c2115404b80c31fee403480a81cf08623162061c0b1017e098406190f10862443a061c28f016214fc05f854904c2115404b805718b2073c8349067018641842eb80ea8187009c08a88c5119a20943ee93d70186415c04c8609283e40ea05fc031216a0a9404b828f1b3d025e02b8031216a13d427b809702ca093c05f810b04620a9430990cd2035042e0b28249213d02fe1478165049e092415e80b10a9212f429f810b20aa02fc7ff909b12a61154849843105765d2a085c28f02ca094410c805706020c3416990652206434488281cf0bfe1bf408542d3816214fc2a4826108aa152c3ce910f04320b4c834906120b641ac2ff863f075a175c07586fd28610b4e0e782d305ae43ba169c2190f1a17544cb8ce3086243b486785ff0d8a18fc37e943a82cb025c85840eb8d8a18fc2188666812f025c075828f02ca18240e782d325920c5422f8323064e4234178908e88bf0c5412b8323064e434486e82f186920e7c17842d385a6095c12a901085a73ffc12d909682cb025c07592cf0482073c169832702c90b4e1cf833318f9059684782552011025e01890b5012e03ac02b8165061a0b4a16bc43119010b4e0e782310446152c29f879d2ee20b4c80a8a0120310b4e25f84c3007e454a11dc78d22090596118825b061a073c147802f016208ec88283010b4e098486b904b21de08740ab809900a2515c1d68164847714fc2a5879d022a073c058823b0b4e09840e784bd06020b4c86990cf0f1a4262169c1cf005e08740ab82d3098e176c475910e85a70a3c87590470f1a02640289457132e0592130c549097a14fcb4d87f307e2114a11dc2bd097a440c87f83010d8a1e3486889df19fa2b7c87486f3094e5a6a118c223098212fc32785ed0b95025e0758057006242d425e85f70c12025c12d910306020c348689105043a1bf414781cf02160a94a0e8c71098e43a2085d1050a9614fc3ce90ff0d8a18fc3c685d50cca265ca1840978c1203ac02b8031216a152c29f8097202e) (ReplayFast.packedGroup 6 0x5fe19f817e856b1fcc15a4a8f894e1a0c4a589530df12a2e79696931b1d2a1e79596931b19295e74496931b1529360c3965682ff05fc74c833314ed05fe74c8ec514ae3a140bf855f1dbe3b74b418dac946b28d4742417f9d0a29340bf85770efa559253fc5770d165e7252bce9914ae29de1ac8eaa94af3a6452b83411d0a16242da855f1642163c45494f117b264b46d64a759d0a56647714a6785ba0eaa52bc589068216d452b8e8505c2157c2c788a51f62299c1c681fd0755299eb498d3894af3a14526cbd9146b4c4c7714a2381a65e6a508ca45140f037c51e49db8db21e343ac49bd8fe6257a4c3c3671dc125d6b2b84e723a1118e23d846292af0324ac8494188860aea464d6831a21230e1be850d1185208e3ba824f104639e2461c8c1074214a44c348219eb652f4511437b9c7e1f2a0e0c37b0316070441088ba91835244a5948a38ae2167a36ed3012e8119e6a1384d08c7b3b5477b45d183961034b3c421384264a1a2c1c58312e629341b38a348b07160c4ca835914d5160e1ad836112e9149699784431219126eb9a84150bf90b6628695b084d703d424d846d11861544b8841f381ee07ca123c73d1c750416082828916b5041696d828f2351014e19f800785c2001c13591f10d022d62015c02d047e160c07a9924800f001c015804513ba08da015c2e10056014c1998105000e5acc29285d10dee0b64258860d048d1746170813f2489149613582e10056014c9608333020a001c2928a7b0cf2197431e80b12d661afc4518473095e12b424d86dd027e04a4b3d83ab23f64b4c1b985d1113a276a451c2e100a600ac082800706661494451826b14f65acc52b88c1041236bc6d48da708ea10146d583db12812306170924491470b8416cc1372489014e015810505c209ac19980070a4a18f41ce86bf020e230416c813b02461bdc8fc8e7714ee094402942d991820b841358105000e0ccc292863d00560e7435f8107228e0b6408282e104d60ccc00385250c7a2304015914704b65acc53d8a7711461974058833305c211cc25784ad09361b7409f83ab06e6276a460c105000e0ccc13b8524914739dc37b42d984b60b64451405385b23922015c333020a001c2928289020a0b841358333000e149431e85d314f6197405896b30d7e041c4ab89bd119200ac4608473095e12b424d86dd027e0eac1b9805313b737c46f68bb11bd636f4206855b030e10e443b8849063e5ca439c94291bf12306170826b066604140038525137a2324015863d12ae174c35f81070dee014c73b8a74848f091c2fec00900260372029c0530bfa23024dec26b05c204dc13e926692af0b84126825914ea4b24464c27d22b114961708d9f1192255c9b4824d04b24c2c292916492af0b8412b8255049245d4292931891930b8497b92dd04b609448a792bf0a4b04ec03095950ded001e199800704d60b848d1993f0682367c2928a7f135914966cf92c905c229fcc1f423f876e299a003c9dd046e0024199823f05c204144ee8237009250741ce85251b3e0c344a380071c564aaa292c2e104d6135e5038a112649041613582e11cc62324292821f219a26f40fe84d725fe053c2e382370db60d041868009001600440828a010f3215044ab96bb0c6d135e17088c90a4a26f41ce80070aea0c2ca0e830d09ad26f686692ff02a91496135833305c214948d18d9f137a09ac170852523460ccc1ce81fd000e64fc4ed953f2dbd29fe0fe96de94af295c13b92d48a4b0b841358525147b5e7c730827725b9149619982e1073a367c2928721000e26f64d68e67307d149617089bd0cfe64fc464866f0db628f46cf8a7d1cc609ac2e586070c1226b409288c30a4929f61da83b708d200b24dec8c904d60ccc170879714f61bd41ce8d9f0e6a001c73b89ac919309ac17086e7119204fc09d92ff137a29ee53d8a7d04ee0a449654a7da5b20a149604a7b85120a5cbbb48c98dce1e5c256826b05c2171c53d830d0f2e398c4648d9f0c1226b253dc2e10dce09ac2e38797073a1cd40034a5f8146037c9fd879a93af028c4eb4a1b943611a2513c4ef3225286eb25941508d51c9671a823684d71c94459879705c209ac2d885b90caa1bd437884ad11931da431b426b84d61c96111872506660b8446481fd12fb25341d548c985c2088c39288c906e60eac340879705c20c34a4780a3027e297a392c6810f2e0b844cc872513ba1c8c18694c312fa4de2464c6810f2e1c2c19982e112662a1c464830d12be523c05186bb0dea1bc423984af095a18542da8a271f7a29f471b8a1b1b125f143af4a27b0d6163445388a927e221e453d96cd144d29eec35858d115221e44528fb114f629fc7014a878d021e5c3b486f10caa2a16186937891931a043cb833305c20c34a4780a30d761bd423984ad095e2322541c7350f2d29feb498a7f2c3e059c6244a7f974a5c2c5d44a7d9822334404a8d7894373d9c5fb8a1b1ed529eec35858d114a3ec4b498b9f2dca3632464cc951e362fa44648d4894f322ccb8f879a94e71bd430186f88e4315d43bf87210f311496016852514f24cf453992f094f339447294a77a56a09dc95b4a75851209f497e4a7384fa387a533c3b5132e00b252fc6bb0de9296e0de8183299263b251ec01d2609289e7b58cb30d4e2ff250dcf6d2c32356a50bc57b3001))) (q (ReplayFast.packedGroup 6 0x100403883b9173e068a1ccc39906ee0e74c5f8b0c87330e6419b8aba8733064c51f839917c2574448a94cd277a2f6a1ccc18706ce5c647744377868620e41bb8789066e18047444377907221d40c986890686545ca4f839d0416126435c949f2a2e0e741058149093215c410c833707320ddc760935327120b3495e468990ea20e419b88552abe1e240c98a5318422ad458b8925124e1a2243ac875151931c6b868e7a98df1504b404a438e7e5bf243ac34310e92836242977e90eb21d41ac8a0b866e39ea480c0d12d4d21d60c98a3f10721e24480835910ea2fe2480c167030e24045068a0b0d1128fe5f18167030e24047754601832631bc1ac837d0e7e15f425c8bfb147e290c284860098df0d647bc4a538ae21ca41ac888f0f321e5c3bf867514a530862b882d10e520cdc6108c1f06b21e645f2876f18d30df44604c21866e1ca42b8851b05a20d6444787990f2e1e043bf868714a6307450f8a1d278653bc3b686291df5294e34387290a36294c52893c329de1db43148f56983f0d6460048e386fa0de4596489b8e7e1a7cb7e4875a77a22c4432837d2aee2eba3d5c57729a51c5e1c7845108a60f04b2d40eb8ade03aa322c50129065a5a300d685030e561c3fa87f729e22f6442494b9112a4fc42ed831b2e52056630086fd0a1215f42b284b911361c5c3bb88e30f5620f432282f702b221d2344c57d0972061c284873f2d0a1fd444a837d10925ca4300958706361bf43fb93f12972159434494b2983b0df4c03968497d30e4cae74a17942e243a5f3c36706b23dfa081c73f0afa4eec0c581028d131ddc44d438f8d123962198c2df060a0c3418795cb23e2523c111974c8327064c5ad430383360e3c3a7830306612f662b2950b173f528c2654b5d8c065d5ca1a4b5b86b23a7a5acd25724fe094c8984b0f807662cc06b41938686064a586c3632b4d2c0e1ac836314ce62fc5e04019876e00620c9c193073a0cdc1b18b03317e569a581c36706b2299c78395870e16205c7aa4aff8ae25e7257dd4e108252aee1b38e8c9367506c4d94aa98a9a07b254cc54503d9064e1a18192951752742a58e6a83272a2c0c94a8d86b23a72545c83904271ca4b97419383ae2a2c19b81931532059c28494af2e362a320c9c19315320e74175821295330e7410a8aa315512a2e5458a9910aa62ac55d4635aeae18d255dc35906ce3d5254cca8b1532075a426c0f510992a6654c8aa98a12059c54b94af115253c41ac8e571cf51f4e07a87d295330e3cb008838952f0d6474d4a9586b22fea548c4a516392a3645494f11cae34c23cac5712d3e1df439485ab28aa1e52545c8392c020e74543c337072129d61ac8d3290730d6441c4a6786ce2f82037c0f100dd086610c8d2094af0d647b34a37946a245a2e8c7790afa174251ac3591d31280630f965709ce5df248bc0071d5523ae12d959290ef4abc156919e90275d74159480f922a5334b5b4007867e001c6424625a39a460408991e0887319f431586f8839b2d7458740f989221682003c1cd140215c400382011a423d344758ec5039a10e4a818b21017208048cf80db01f2299a21cc1bf039a15c41008d2111d63b142b48439164202e48cf808d16ba450a21cc2012a3a58f435c8ecf114611cc2bd840d1dc61de421c91130fda220c487941688731a7c76e4007940228d474c8bd908720734ad18d77000e10e40e695a3101e3eec3bc88cf2cfa0e14409891706ba1e9cc9f869912aa1a0416e87810f2e1bd43788497005a2a343128fd0901f165c76740078872001c59088eb1d8a073469c85710ad2203c3b7835d2e1264fa21ccbd9039a10e40e685711d9e606c75b4439868223ac7628a37164211e420680b90ad2295c21c887694af11e4206857b0ef2203c6c5994b1b1921de6c896c31fbd10e62b885692a565e74b97865d0e1610e443b887b1f6221e454393c11d0928de10499588c971d0c491864a946b06f40df8d5a940356847704619a9e264aa212c149027a47820e6c34103990d462a0854f0f31073674c8c850c3223ac7628edb039a0d441998425000e2c84b5b88a5297229d2212cc211e5a4c4c7f143518c3223ac7628edb0ab615e40e683331402001cc508b21041a02e4b5b919f210a229406d95f10d020c14bd792af25224a74212835094032a5c54a8c21295e22947d88a8b06ba0e34716847105ba23262d8867d046a4de230ccc8517b23b6c0e68619066628d230cc8eb1d8a52bc4548879114a3ec42ad85b515221864c50800114ae2a1c1b9957d1192353230ccfe11fba3cb49938e06839b321476d85b5140223ac76283330c3206fc5fb8eff030e073448046198af2159c1b08a3717ee3dac77f94af030e525439e88a5114e22a4388870d10f253c41b496110f96391c16e8dcf0c32096c02a90c50f161fb2500c8eb1d8a159c1998a0106c23dac7b496831b9d28061b08efe891b03dc1d54181891a06044e18a008e9329cc37a8749082a2a62475caa927ba3ada3a4c6f9089a23ac229447188e21d22554c42115523b6a555c2092bb92aa60bf8c849043142c4104aa7ade63d6a551d5c10aa651fa15ac4a705be03440fb815503660ad253bc55f16250ad634184a705be252c0fb95a5056905fe74c817f14ed2a861b48f9c856b0ad40aa815112a62cf43794a99882e1af2548d52b1dc1) (q (ReplayFast.packedGroup 6 0xdfc10c81bd148625dc29b95670c861c0402d40e38aca15a476240b5892e246203dc8e50bfe1ea451b85650432141c11e81bd03a620e42b8839d05a2559c4c5877d123211cc1ac888f2e5e1e6c385865d0d0e19d440391b928521ecc34c83730daa202446b88d911c23ec440193f10fce0764b6480b50992133407280e303120eb40e7812100f61f444fa87ba8bff20e42b885ff06b2223cbfd8e9c8bff20e41ac8f792b463d5a11ec5ff14ea20e4aaf88390ae20d6438a87a9146e08640eb81030e1621541ac8167104e141c39d87a1107215c42c08e9313f227d458c8519107e0b4473d819b111e225c248823d0f3a0b5432e8e951306121430a88da912f3a5c34f847f136a368a42aca8d104f0d6441c87a9146e209c41c95a317e5209e081870b14691c56c268e928bff0d644c588390bfe557c69945ff86b21ea451b88392e5e1c2c0818bd2847b152c2a787810ea21ad4b5d41038aca226c10c405b948627a42ff96ed10f21cec283875d0ec2040c38a8251075e016ccaa8827047920fe10c81670aca21541ac85070e760df460e9685030e20fc3fa87cf1222212447d94b331b65ca43b087770d9217e4128889694cf0bbc5f04a578432141c529c1672af1282e20c96a8936b574c5e3489b82ce215206dc0db073a0d1a42ad4a509ce59fa3d4c8392a02075c42a8359113634cc10c856d0a2220e49ce816103ae282c42a87a906b226d425e8581170e133c73d819b0ea2223c17d89f702b356dc0ac47a98e76143c9f3837d3202395c48887cf0f5223ec364977c90ab20e442a898a94170d6474e88390a2215b4a7e9515141528d6af8888e94171cd4a6789c327ed27a61c3994e937b29f4a42499d88f245ba4c3d54904311f0e21887c28997159426548e9800e32fa249c04711d1106e249841a924f22ec10c40db8eaa036a356c6a90d4a1ab401685ca89cb5a7c35286a92f4600b4a4c44e389c6139241fc187107d1586287856091c71df44f443398dbe0ce2463d93b0f2d0d4e038835291872efca10810f1ff123062b6851105760acc05197309137086428781bd2faa0dfc385956f1fb521761b08e9c90ab1cd4b9743098612207a407c161302210d2393c3611de508a628b81792a8608a418295ca8453063c0fb94bf045119e6af186eb1339117e616957d1b35086606d8b5a82b34f0c60540db82b2036c461821906860e7472a9155130d0f36194988a8433230c1e682190ada638a10cc3cd1186036c397946f02f650b42b6851b073a5d44486821904162a4409f81490cf25b3c15d888e879b0cdc1a1815901b6230c4de83cd06b23da21e6c3cd073a527c1059517093215c410c879506b23bfc7b6889b1ec10f361ce8571043235da0f2c7430a36248c0f241cd901e57420bfc4a708bd036e0ac885502fe20e42b880db0e4e273419b81cd226e54544e18814839b0f344da885d039a2304025835914a1012ea6289cd00961c9c4da95170a36231ca7f876d0e8a541ca8648c1a98a27340258727136a545c28d8359111e54344e188f30ede1e04a7f876d29de238c4608a1c91c70df41bc8a1c839b5314a8b851b057a0b140e6993f003a088c47985a2918f273439384410f2d21764da95170a362e7c471885d039a0d64a868b2d0ede230242ec35912590736a6289cd00961c9c1ce81cd29fe1db43a2874131ca231a0e6c8f30591036e19b955f01b6084c0e640db964244dc76280b90ae25454c5f80da839b282c59087290ae20d643cc8f691dfe1dbc1688c6881b7036c0e6419d897a06721e6cf0b0ada1d0c1e69403097a146c2c3872f0b5664f42df8e6b03ce5bda411d5151d7d05fe42a8159124e208c0bf9501146905fe42e817f298a05841ac89cd07721c9c19b8a5314ae2f9450e94af114e54fc74484872d0e3bf49e48efa94af0d642af955506c62c0c5e08bfb090e2c4c45288a729725a1ca598bf50ede0b52529cb2d2aaa2ae20bfc85d164205fcb5b835917ee22c43f4848306c6391cc5f94232efe01dc6e7485d90ba0cdc1ac8f0090bb294c52b8359298a05841be8a6705a223041d08f4f0a7221749e488032a6e3d62533ca3b2a7e3dba529c359167d208e49385c310460cdcc3a482386860d644118a66924f056458f8a352a022aec19b8a53298a05844934b9f86b22d1a55dca531dd5282e1ac8f6c91cb0d6458c43c7878e135242ac159118607fc42a8b9e9187056451a88c311ca0d64a808bd291cb0d0cc368be091872aec1ac8a971416208ea5788a929e22294a5c88490a1a1cfc1be818711865554b9494b311ca0c6c0d5816310452f9ea6c830b12bd2e7eba8898695772aec4c54927924e307a58fcbe71577056441c8a3514a71df4a354a3f88d600b21e2c3c509a926f60ac8986924f55541ac8f0891ff128447f4925a85e1a3a43ac4f303d91a2654c859a8c03252caeb89bc82b305645ad4399866a0e4a1bbc54529ed0c760de81bf1ac1068e7128171066102f605e8b1e8327008c012415986860e640ac8377317e223a0acc39914ce0cdc1bb86010e16068c0c98377063a0d640ac4601ab0e2aea18ec31d0e16068c300431dab0e3c241ad8f3882b30d9c790857d0a1212e4ac381872d0a1cfc1be8bd90fea1fdca788895075a176c42494b927e25ca418e8159063518061b38fc68347059c28d8565095218bc3b684fb31c2) (ReplayFast.packedGroup 6 0x2b3a60ecd6700b630f25a4cb4900b62b4a5fbc1bd1aad2f6685d9005022e40921acc3591d692efe898927f04b249125adcb5b1e963c6238acfaf0e2a35ca5add2d116b52e7e1c18e74970f5b049934b5ba3ae351a58fc73d2bd1209e02d88269627016c6404b0d80b630d2581c1130232446255dc11722f92a5e02d8c8a952b016c6464a8d86fe30d253ecb6100ee305253ac05b189d2986152941c94af060c286962a8fab0cac3ea4a438bda0abc34a4a3f8c9e0a942f6872494773e1c23a8f82876f0edc4c448c78246626a205c2230726102a1dbc05b14c106560ca9898876b0ed41db8a3e90671c74463466d906652a445c46698012646a136c27304d9169633485a50cd928d605182a3016528a658d8a1780b62b2a0acc1591911018e02f806294171c8c35649e98a8a65424dac3a905d5267e2a1943e9317150cb3949878a8a5aba4c1cde500b6317a4bbcead00b6321a4acc5e7286d16f630186b90d6a16f43299641286d249eb8f87b08f535edc17c86bc803f15bc9ed40118022007a383c4310e0d007e00f898d01ad18d624c86348e130c0438440918026002c04840ad815a1ea248cd83d18f91dee3bd8cc691cb624c6d848e18bce50d246dc58731fd2366b1181f491af182c35e46378c06179c31b48d1807e4c32456c7d71869030604c80c091370d14631489789ee152c3d84079804e01e23b5d69b07e22432035c6090ed601aa447c4831dc908b62ec8a290459220e14e86550e490306013810901810596970803902c903068d2981d01811a8e04d86a30189218e0da82148fab0cb42804623b0561f5431147678bda0aac859470780664c441dd46058e0e1812035c76700d52156bff8eac8fcf1f9c5c5483f80ee37c241ccdf319910df641c96fb196e0df46484839994a33241c18c9286eb31f463d837518f120de63e882798f60de464740f98a3203e2404d2e9191d201e2d089370b3d195e32b98248fcf2e445ca98f917251f5e56580e7190514b6327852d0f5302ac138477b998a1c4c47447579ad2197c6b945d1881a174238ac38506fe3d22380c52d28851b5667b983919b91a8e3eb91a68c87460c8cb84c7233916ce2d985c10d1d18ce7a381771aad17fe02d85690ad63e4a2e8c57f0fda202c4418fa08b8709cc3ce93fb14f50ba613982e88a7307f42464537849e4afa267c5b3320d13360de94ed1d0d118e1c3853688bb2d2403b8dda873315a41b3c4770ba10d66757869f1d5108f602d8e9084331dc43b98f7c83b3016c75941d7891658520d1d599320224420acc05b1d5d04ce50b959882435d4400340db97aa016e1ce805b161901ee26785130ea2056202dc07b124e22a4a78883900b6036c1ac971b12b228dc0b094411d25036e06d8a7480f704cc03d97f1026608641ce807b00b6068406d820f02ee060c0de8121292504ce22e80db81b604cc16683591b4504ce0998a8c81b720e403d80db03b2068c1ce879706ee066c02d81a1130e0dcc0f781f5042a0494098940b239a0ac40e7830b245904ce41c868101b6066c02d821903b2249c45481a310f256cc0eb873b2efa185411e82df06ce0dcc0f781f5026603b409286f30d760ada1b3c05b0432249c45488790e765df430a8359114a52e4c6d86990de612b4749423d80b608640ec8927115221e40eb873b2efa0d6441c8681034656cc4538803114a52e42af80db0336068403d839d042a07bc1b989872c8614e43b78c0b146e059cc7682d9022a096c57a41d786b220e406d95e51d45068e02d81898e161cd43468a3681b7016c0d080da80b7075c19a805b124e22947d88189278a0d6473d418986b2068c699405b83ae0cd40c4839903ae08f4a80807b1d0e01ec02d8eda8313075c19a818907320d641b381a303ae01ec1ce8ee92a02118c00c89dd072228ec238446380f60864bfe81bd146e141cbff8daf10123b9222ec07b1a750e6603d8d3b0347075c0d181d90432157c456846308ba086449388a910f2142cb75870b0abe22b43d0839d2c722c6475081f706ee0e64b03445d8432157c456845d08c70df441b445d8432249c45888650abe22b4c1b8da2847f00b407a823f133d0d8e0418dde83470d8c0ec898b03ae0d6419a84630432157c0118b191c3639ec41c81a308b9118e1ac84632bca20e2231c927115221e410c850b1c3639ecae4870b1072118caf8942288c708644fb80230abe261c1b988e308bb38cc74e42d385a618ca1cfc00b1415068e34081a32be108f603d85c283b301ec54b418980f63baa090d82d1645040e34f846281cb2f44b418baa80f708643d488390f1208f42bf81bd00f628dc25c85070aca0394090818306b2295c177810314b665245ec87f50ff60e7c385870f111e0ee47d888dd2e5e2404b168ecd0862109c21688590daa1b64321877b0c2e1d5c468889508ba1a8a090c219073a08f441c857100f6640cc51835917e5039644787a904320e7411e883900f6640c51b85ff06fe0bbc2838a950e7612bc16f86810dea1be434c861510c623bca9a875880f701ec11e87a901ca2c8402d837f05de2c5c19a8ab481cb08f403d80e5043250241bf87a9146e0bbc09083351755048603d823d043203943d48a3700b650246d040e586b23a744478359047a01ec1bf821903a620e41ce80b512aa1dbcb218915102261140ec405b8972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7411e42f186ba3d220b9c02302e5015602a83c5078e0bc4c5080532be20ccc3858735000e2f8c0b386a711261f3cb428dc5178e2cda178c3c700aa0f1417880f705ba23240118a1508e23bda211d4f132590f1e02a83c5086e0cccc5f85892be21cd42da80070e161a0416e855f061a47c49bc86550dea1bc423986150b1a380c454816710f2306c3af8bde878b0bc402a8333078a0f1c7168d9f3142014c5e78e41162a1434a5794f332550f1e1e2833305e201542af8d913142014c1ae8435168e29446ec8f092bee26e423e8f5f03023d921e2c33306820bc402a83c51c5a157c21180752ee62c94454879729e20f1c00396851c310f1e33f8721319205844f38e18878b015421b805306660d042af8075078a5dcc45494f106ba0f1a21bc33306820bc45f0850d086e3a342af88d31d4110de2af8f7b1b0e3cd221acbe131422f8a211cbcb1c990f161a0835d1d3d069e9db9781034d0ec63e596110762094c98542f180aa0f14178833306820d845e994af115253c41e3c1ab16310f16199834100aa61b41b083c505ba1faa1e2cea30a1a3a7cb958007295e22a4a7888790abe58e439d822f0ec2185425e850d0b0e39ec0d58e930f960ec46ef851300e207f4be88b58876323ac3e541ab9d3e368c5268e7a834f120cbbf40e586c22c6203acbbd17a5015629c838d00020154777885d00ab14e41c68001078e0d0403a8487020e157c2c4833301ca1434a0788a5114e22a4458887310f253c43f48ab5030e64b40d581a72a16384c4ec89d313aa058451b8df72c221cf4a4a85132e8e186c30b870b320215846fe83c50a820ee405c8435086e4fa402a86cf0846380437d80e12da25e5a072c5ad17dd01d619980e5078e0d042439225114e4fc44df8db32a4e28dc2439225114e4fc4a9388a929e221e44398361138a36e43e589e7292a584403a8dc9039e1c4438686171a4a0ec46e549bf890e489445494f10abe0d844df47eb86d2386a1e3c53901ca0f1c58c853901ca0f1c1c680012fe90f1ea5788a929e2157c1998341078e3b5c3f596832d0a279ca4a8a3702c21c2c4e389c91b5237223f5c33306820f1c76b8a1f1b710f1e1c694af115253c4000855f06c23bcc1e396832d0a279ca4a89d513b228dc0b0870b1b5237da1e3d4af115221e41c680011b861fac5178a31071258eca7a89f102c23c8438583c7146d287ea5788a910f2157c1c496832c7605840b38a1d143e3bec3858a371b530f1c4f84d1197ca2ff4b418bae983f37246ea8db92d0a279c7a08dce8ad715ac68843598d7e0d625d5c4192b3d1a8e13c86a283030604a5a43b5876a59b2593c3b527991dae3b5942691ff147c47f449b893619a24c6c007183d138e1d784e2830326340c0478f85be1e3a4a8c28712a11806c3b8600951f0b7c5474b258e161cd46d6469d8d3a3df255acf3512ea370a4dfd92d12ea3c122d6cc2d2d062ee229cc5390b5a2ad44df4af38d165924b964ab586663a241a094af115253c477689e72d0a1a6c75d49db9c520d7474e49bf8b5a2f724ddcb4706ba2c522d6c0e5068216b2072c34101ca2f7a03dc4bd05f601ea3d1c16128823c8a34ecf092d06376234dc1612882001a2d6c55f066616b47478ef52d0636da2d6c55f164e4c4c7198e9e81cb157c19980e48a7314e434d8bdd06663a240c3850d068252bc77688a91b6221e4a7888eb035514e629c855f1dee0d043d145398d36157c19985390b5a37945f145ad8d3a0ccc2af83410b591a7655a82cf175514e615e85388d371a6c34e8bdd295e22a4a78850d06663a24592992b1b611a7634d8dab03fa0ccc744928705b65f9234dcdab0d3638b434e8be1295e22a4a78855f06821e8c7f88b7b12ea385a3d1cef3306a36d234ec1fd05b64a1a34dc3331bb6276c1a0855f1bca16b657984870ee252bc45494f1114e21cc45294b90abe2c9c0c3873f2d7a1e8c6d989bb137e1a6c34e888b292a1c4438687cb13ce16b40038da72bce01d40b187f11b5227b41d84b279d1660d46d04af3964e1cec8e88af29bcb3a3c59596bd1b6d276e6ed8341156a2f8c5ef848714ee142c39d8bab115222ac30f887911ba276a6efcb191b0e2c5a6edcdab03fa0ccc94382db2fca5c5a6d6c68d000d36ae1b48d9186ba3a826c7c5050a1a2e2a219c05508650ece3be83b289c30dfc2704d87ac4a56626bacc4b02ce2e9a507ca0f196935be788805b193531de626805b1ae92f2e63b8bcb262638f2622cd872d263c9a295c38317a114a66b7805b1889138642d84e11f6252e42958529276936367d7805b1a0924266598f05121235826c5c20f2535362630f8bc89af314345c04d77a4564d5c263936c9ae7131c93e4d6d9942318c56f96bd19f9359e16091649acb2a7c4f19328905320a447d4d5b8a165bd44528d4d9f62351a6a4c17b078f144c1e34d47ad263a3269cd6931d150f1628983c487670eccaa24d2da6c24d6421691cc9a3b24340034d118ee606fc42c4cbf997e2e22671cff30062401266cc4970fc2146c31781b5295533461269156997f01dc62b4c97a6e247a413c9344992b4884c8c92b2992707146524c759a02016c7d54c219f4e016c67e4b5b9aca2d6a41cc839198524c64988fb3184131a60b7973c9887016c63d4c2188fe526a4bfca5900b625fa60fcd6d00b6310a59ccb3900b6) (ReplayFast.packedGroup 6 0xcfc06d4229804a3502085c02506c2350206dc0db000e4ef44528fb12d2601e4085800106e655f4ab8410b81b6001cbe593bd114e4fc440188a51f6206fc25c855f0af21a34abe962d31da132c1a6835d0066176c42c84272eda042c3ec40db80f2001c01280db2a5606165cc81672aaa34c206dc007004a0ccc1b080999aea2e9caaa8d5280f3036c03c8ea281074ef445494f1114e4fc440188a51f6206f428281670d1a060cb1698ed0996279c1c4809880f3036c74e833f000e0d0406d808300f23a7a04cc70f034a061404c8229305501e69de88a50a0a5a9445494f1114e4fc44018fb1037a157c5e989f513f2059c34681832c5a60d4c7684cb0e1e06940c2809900f208a601987d1107a1eec17984ba8107036c041417986ba38ba06dc33f01b5056e0128d3e81b7036cacb8b2b01b6001c0bc8229277a22a4a7888a727e2200c4528fb12b2e06fc28284b90abe15e40b3957d030658b4c7684cb164a0d341a4815b06ba06140198099075a0ee442c84272eda1f643e08a89120227ba114d59717c505e69de88a929e2565c2828a5306c230c206dc341000e009406d8d9d175236640b383891a31036e1a080250abe34f469f98351a0d020e0128d3280fb2e64012c05b0a2a3a444dc80250592145402a805b00fa0074007821f04460d84535835d1c3a0cd434082b91442035cb7c95ab14dd01f64dc850b0592145402d843713a622ec454887906ba387403e95f113ba1c2c39186ad28521ce43ae407d9372145402d8eb52df239f2015c36116a9009602a8025005605e4ad2402b80aa063c0fb80250106145c25e94bf059214542c3805b066a54040bc81b900fa5fbc0158c090a8a23ac0f68999025a048c06d95cb2a42087c111987a81b7016c1808361242a379a015d50100b615cc48f802b0451009602a8025031e07dc44980892b4a148416484ad137252fc28a855f00b60cd478e8175056a5c54a2f85b714ba288452c94390e7a11d4c2a8404804b145402d8a55004900ae1b08a6a804b01540c781f7297e0b2428a805b0056266406d817502de00940b889d50a8a5fec1bb8e251c3a0c4433c83c681b70b2402a802b01b607dc4cc818f297e54840e381ed0246158206dc05503ee0b24015899913a614540c7956d06c237bc4e495f1325201bc198402b856a274c02a818f03ee52fc164851511d615142a981c70056548406d817517d1036e02a851513a623ac2a8805b137207dc164956d0b1a3e0402d975f0abe162451d8e430e16142cbb4836106ee217406d458d81ea265a15ac0550592145415a8dee896f0224ad28521031e07dca5f817502de0cd42c642c98a2a016c75789b9059214542af805b13a6214425b8a77115221e4285851500b63e62428caf72d062cba25bc61f1b490b2602a82c90a2a016cad2817502de0cd425b458d8df626fa25bc18f03ee224c0168089297e148437d89fd137d0b26164816113721d5402a8179146e157c285805b0a2a271c428858d114e4fc4734870b06c2162431c89c513b21e5c9cc8def0d1612da4ecc51513911d661b08fa68593157c4dc850b00b614544e388510b1a22ac46e88a910f21d643aa80550b1218e44e289d52a021df451b89d9303e0b2425b9235272e131c0e7938b2d624772164c57705aa1e7416496a293b3016c7c449d586c227224e3c9b90a2a271c02a475980aa14544dc8589138e157c285805b10a2163445488790eb1274e19a80548eb31d5402d8639138a48ec9cc8361039e12dc8f1844713921e5c38587590e763e324e4c05b1f15271e3aa805b03ee18e495589c5b0663e2221bc515086d204e40982ba9373145402d89b91d6126fe012945f00dd26e61a1805491d707dcc02489381ea602242ec8a5297256647e347ed8c72148464c47e995f22d823c7c6c126bd1bee2c392e515525f422d6c2db0919158669392208a2b0cfc02a4435a2864a1c08a919e847308e458f43c7947a297c52242678c82504413343c58d161e5a16cc05b1bba3e7211fc05b1e760d847c5423d80b63e4c1b08f3c81b7016c06d8ef880f714543978be680ab01ec2d68055068d036e1b08f1680f7015411e84352bca10d41e2819b0b5a01542c3858900b60f1c06d8215047e28dc39a837703de0dcc16c8a6f14e201ec7c642d98abe016c37d423fa95e229c9f88803114a06fc2af857900b612e4346816731da132c38580b107725a9c11f85611d99036e2d6843501b60f1c1e2868100aa0b7c16c8a370e6a15d4605861b0f024de4390c30b1e051beeb858eb085b30b7ca5788a727e2200c45488a50d0206fc2af857900b612e4346816731da132c38583b9120208fc7d68ecd1bd210b42188f8d29ea0b64256825b26b908fe3bc8859084e3a9a06dc5ad00aa162421a819b01b606241bb8797047e08540f781ed281649dc1a7832125211586a9b8b56847f016c02a83c501b627f42b0823f0336161c03d805b1d4915860c4805b146e15840b38fa91f5a0e246f4461b92960efc3c745ad80aa10d419b83c7047a016c2d694c506e2058430d95551e31186e02d93131cf916b602d8c9d00b6555473e456180b63aac3bc94af114e4fc440181bf0abe15e402d84b931da132c3f680b10772109cb538ea6886f0d840ec443580aa016c759805500b66272178c05b06d20bc21e3c05501b50f1602a805b1c3a)) (q (ReplayFast.packedGroup 6 0x185421b431d841a117ca6a8639116a1184180831d110e44c493f927b24f2304441f83491682187c53e431d8c72020c18e873124fe135642e8cd288bf001c26a8ee708be23f43898ee889ab135421b861f068b0d14744490784120eaa480d31704a64e6247ecbdb2a5a34ea475d1e9039e48fa230cbbf08c244ac12d924c912711ac23683e12901221e59182cf1dc91f6642e8c888fa3485c128921e8a6f1f643e898950a6d21761678aca90b31e5c18682ba9003141c40048518a325c523ffc33f17c11fae8bc916d098e44a23ecc7d1229e09248ab47d1a2ca625496e4749a7ba128c341856f0e911f0698592dd312a09348b2936923425c74bde47bb88822502393cab105de2b8a387cce519fe197c682469da3ce1e348f5468dac9a595a30dcc9f19f65af456e458d8e761dc43898906899b321c19984cc8af331945bf8c3320be3142297cd9917523554b5e8af08a2f32342ae8acb18f23224b5e8b80899b34ec2668eea863b340456e8c49063a2e42282c2512259135603c8c8a897735b45c94461977e095c12a913a88bf326c6798b8d2f862b6221bc0070a0e01e49de88a910f2564c3ad87131941109e30f8ee4873711ec2438ad6868b001c03c8cfd28e22e3a198c55923a10c762ae807703090b2695583a926d10ad65d08b7d1746519c5cb425fad16279a114d1410f1a44f210ccc2f17e25a0c61541858a1a060c3ff973e8133113406f844e8107023c114833f011e0ccc04c8d5b0132023c1a083330105056e1c08e8c821714bcc0740999d42023e1b080251a660cfc1b0810b06820ccc0478bd303061434012858902b63a7cabe88a906e60da443c94f1068a595c04c8e1b05ba232423882210762287204cc999125d023e5e9834102b6023c1998e951dae3a744538025115221e42c483450cbe120403c963b0712061438585130131042e1b08341004a157c08541a58d3a3de20adc55f11f90266439816109aa0ee46f1408f867e0d04047815b1d420ccc6ad8082811f162401280990682023c1b083331d3e22ec45494f117a6060c0d2408f804a01e404783611ab25d1ca6a831106d2347c16e868308c2105c9bc408f867e023a041c02501050696b2b83448313157c6888bfa82170ccc198850b056901ee2538683129601ec37c8a73077e629a04cc33f0132042c750417993ee11c2085c08f01322c6403c861b0fd50266be594af114a3ec41b0810b0666351a047c0991d4205e404780990666061403c80250b123494ba38e8902c20e241a24185804a157c2c48efb1ea25a0c1a2417981322f4a0adc08f004a026403c8b9b066635146928d588133023c28580992dea22941b083331a9902660478079004a0d845d383331aa634946bf408f86823a7c1a087268107097c22f407d867e2f8a03cc0070a0a01e42af858f013206940de815b066601f44548879114a3ec40418075020e00942c481792be21c2c19f83052cce083410c92912d920d240474179837a001c282855f0b1e22947d8808302f2023cb498ec882f3157c0bc82b482b70ccc03c80250f42041c2c4839b28ea061494d40db8b1e229406d88872caa3c1206dcd611b0e354203ec0070a0a157c2c788a51f62020c1a08025063a06240ad807d01b634e404740dba7de036a03ec341004a020c03a807d2be22c9419f8ba48313001c04183412a563bd40adc5050abe163c452815b110e3a7a047d52b00020dcc1644075867e01d203ec0251ac20d746954075810601e400385050abe163c03a81bd034a0864a95800106e65bfc5e8407580f201d41a08083000e01f4282855f0b1e22a4a78802502ce062458887970d16109c6c24075800e14142af80790b1e023c0d28074884f360c4ba8d0e811f009468d835d1a65005600a808e866324247be4083867e020a179c8c908e10b26b7f8e7a856b31c47514083800e141403c8083277a06945f080070a0a01e49de81a530d908665f1959717a5069645494f1114e200c4528fb1037a059c0c1962d2c6a63b2041c00706660d04041855f000e1414012858f114e4fc45cc952702b5061619f820c81b75bfc79b4099867e001c19980250309020e012809880f30d040d2800700f2020c06d821916860ad419f8ab8856b4ef445393f12afa549c1b9800116890866199833f00a6001c9de88a929e208647bd8bff141e6204ba94219a77a229c9f8821903165c645e9421997ca549c78241a5810601e4003834101b62c640298ea105c20cfc9de88a727e206943b882192a4e30020d2d3bd114e4fc445281bd0a0a12e42af857910b206949f997952a4e0da41dc8bf512960b220d2c8a929e2229c9f88803114a3ec40de8bfd02ce060cb1698ed0996069407080b1084e01c45e28f5c81b70094574802500a6358c1a08d610e261a3419f8b9a81070cfc04181bf00f2001c06d8053056a54ac00083732afa5bfc55b42b580a6565c56289bb164a57c206dc083000e0ccc9de88a51f625a4c1b098812e322fba041c079004a042c0298ae480f30cfc06d8079000e0ad40de80832a5600041b9957d2dfe2f92041c341056a001c06d93bd114e4fc40418bfb1eee549c7ba4083800e0bcc5258a4f1ef6020c5ff42f3800e4ef445393f117a6549c74f42c99c9a549c5e042b5800e036c01293bd115253c403c8b9b02ce0d046b08ecb13ce358ca958d4481b7) (q (ReplayFast.packedGroup 6 0x1cec266415b82b62db45b58d891661056e01295970cd9047e36a873b023e117c03b80250abe06140ad411f8daa047c29c8b3e83130d04199833f183607e40c48779041a2fac6118c250706566430f840f121e140c2da85750e6a3044a6794d7314a0ee40b089352d0e3062106c0252b2e0ad45d2418983122fe20fccab9156e2b0455f8abd0ef220ea072c019002201d41a08333067e03940fc8077041a00942af81850a5d08367f48f3128f63f9a0fccb6f03f22de2072cc2f1856309c562820d17e101d61a080010efa647cbef83a32a1a01d4443842680230d04199833f0032039416e868102f22774af8870b061a1cd4a4791f1000e16d405186bb0dea1bc4239861500220d1422d84bb0ab21f0464f83d919351f06c9594f10f9e22a447d8a9f2c3e33d22accadd179a2b3225dccb3195e0f66b3b83d888b72e345c88e3907b3156471d434599f22b8465184bb172900463788011314250a463d95e107b222b46458b811596116c61a40e586820ccc19f83450f82201c41f87d910ba135464f8c9b01ca3a2242ec50d0a1e33d241fc779171a2e445c18b8f1077142c5cf480799f22b846818cff01cb59dc07247d995b62b746c48acc868b0004c8f83a306891f066578acf19622e14648850d325a53cc7ad47b994924dea36acf7d1e0a3dd45a18f71090e00942af93831ac11336b7c80e51d11083639e80e483f32dd472d946682b703946af412191de23e4b2a94cd1285047e59f8b47165a34a457440e58a16187cacd8f5a803307e41068019057a0e8c1d49751000e039419f833306820484a8e94b70f7203845f0816700ee2f1c3fd87e5023e11cc40341219d4235040ad8a6681cb08340fc801907525d44003833f06660d041b08b1917a601dc266818729d63a7a00cc3410666039400c820d03f20cfc3dc8ea1037e3bdc0908f35185a0e0c0c386d51fd61f041008d9b05de001c2b695151f851f06ba88d23000e1fe47e546d5867e30b403b818707061de40df82cf0daa0e94100915d1b3622d426e89310d3210a47ea46d5867e30b4ba89131000e22d43fc95d71f95048619f8ef702421b5428788cf09aa354c100987e8dab2fbcacc891510224eec60b86d5174d04863e0877917de30a41c182cf0c3e4d4c20783a50a0e04823e0c50f1d1a135626a95988f732dec59a8b7715862d145e488cf0c3e2bbc5b98b630dab0804ac2466d95ce2abc5768d8915d503961998019041a07e419f80e506c22534336468d980263e45fe466d8756080473d8bd300ee3a8c74f837b1a65006619981f9041a0cfc00c8ea12a3a35040ad8b2931025b2440694f117c2595c7794019867e07e4106866d11920d8400c4179803a003c10f82230876035c34182b280335474699951d003206f40bc868d074a5d440038b1905de06ac5f2468d88e228740d5892c82f30dcc0bc466d867e0d8433641abac162034a7881ab17a519b658c8e7b1d3e3a74be18bd2899b3c14b958be4841b0d040fc820d05ba0ea464584cd2ea2001c19984230c32323a266cc8b2a3a5d44003833f06663234644871315962e04b7196b4841b07e410684cc8c37186c61b8c4d158e2df4acc96e30d19186e27f88cf245e2e0a27fcae119462e540c58bc2899b0ccc19f894d18f60eac1008c8d19162e0464788df1869083626681f9119208341d29860899b0ccc0fc87d9099a253427f4619b1f2323227fc3ab26a6323c1009474899b1f64199833f03f2547426684ff0c1f5d0c9a944ff83f20cfc1a58349264a4d3433683010f824f74afd44cd99662e145678c91196230e439e9012886f2b841678cfe884710dc63c41f983f20b742118341190e0cfc19984fe88bf13347b8442383f20b741a08083067e0ccc565845f084633f45c997c31941108e2118c788a2f566428784d58c322442266cbf92fba3dba25dc5592bed108e22f855d30b25a0c4548423171d07e619981f9063b321c7378e9a83f307e407b808318f20cfc63d8c8d17020b5e16b8c3483f3020c0fc8c79086e0cfc646963f191d07e6041831d03f110de63d8383191d0c76464820d804625a423841f983f20cfc28b41f983f20cfc04184cc83f3020c3ec81f9067e08341c683410c1e117c1878305061a57ec18e920526161f041269747086d0c7693d9257107649e2106c0830fb2083494341f9863a12ec26a81f90a2f321c1a084ff9dd20d845fc8b3f1ede3c04be18f7089ab0c7425d802503f213361a0845f2cee32342ae91d1191107e60fc897c89770c742668083067e145a18ec31d074a12ec44392868977020c1a2c7d9250d0c761a0831d067e12ec1a2860f09aa13fc77388870c360b2430f8f6f06c23f9227fc4bd0b0a18e4a3b8d490a26204c64c830b11c213fc3dc8f028c3733745c68ad9193633d467986d5090a143c39e97d889ab00943ec802526a61f04985830110764d3225dc20d0976221c9428ee90f1a4a04a3b8427a4fe109c77344bb81062e045658c8d2dc612ec2ae96e08977120c2438cde863b0d0419f831d068a535431c88b509763b9c44382c922ca187c608883f16d512ee1a0831d068a535401284bb0e62117e680855d08bd12ee012834129aa18e426a82c8868b0d040038345110e4dcc77487131dcd0d160038341004a15641a2845f8c362e421a2c0070ab212ec389845f068a217430f936688bf) (ReplayFast.packedGroup 6 0x31e2008c01900220ccc6d0401980ea0064008807d2ac615c40478341012a015c288890d273a298cba898eb02c20c2c1d487bb01b6061c0728383023e068c68a411f837e436c921880b0a1e200c580811f1bf5039670a8d190a1e0e0492140db97762edc8a88b9680af025403a808f037e006403e85712ac6004400380db030e059c07283830e7e056c10098eb1146015c69084f32b0e542c38587f52be21e5c1bb88490d1619d40f6831b096660941a796cb0b4648620adc2ef030e1c9cac387f90e160f1468740e5960a56243fc870b078a37fa06dd56301b6080402b848c81b72eec3bc8463172d025600c807d0ae2558c03a80110efa29fcc8f972f111a5fec0ee950d1146348438587330e46001c2599587117d023e0088da280fb01f403a801106c236d203ec31500ea00640088dd7011e376403e818706823754a7c80070a2215b4c808911045e5882047c3410022006403a951d1a1606f457a807d03163754a7c80070ada1444c808dc9101a606cbd68dcc80fb0cfc5d740758022313a00cc011003201d41998dbe80eb025400c80110666314200cc01100ea006404780db00fa1a043cb870b030e562439a800681b7023c04ac0950105023e643801900ea0044629808f0d021e5c3858c5701b662846328bcd0682318206dc96312ce0c540d08c330af25f1c4238c60811f314c4b18967062a318c44d808f18ca0e0cc7d408f85ba0e341794019802200640478095067e2eca04ac075126601e2047c011011d0066008801880eb025403a801101b6313c19983411b8236fc28788bb004a01e44548d0929e255e47a08dbc81b7025403a801101b60d040728dd11c1237c40ad8d1331423834acc891129e2279cb42869a82b7233c1c08e0d05de1df4a86800681cb009403c855f0a1a55542c78161114a51047d88dc92d26343206dc09500ea00445648c5318ba317c28693b9154e229461994b93142566463240958022023c19f833306822ed45588bb3175e2eb45db80550a162a9c5cb408f867e2dfa03ac01100ea020c03ecdd106c2382a03ac01100320ccc1a08ac912c2318c62e8c5f18a2318442e98590aba121c0c3873d28e222944538e431c76162c00388730e221c3430a87310c2e01c4c5285132d2231641dc865f0865006619f8bb916fe023c5d940118032004407280db003200442b88341066601f403a809500ee057c0ad8f05031235441008d211e3d06261c281892cf9056e0af80db00ea0064008807d012a01dc2b88341035607e46cb8f7504020e0c0ad41f98032004406d807d00ea025403b81ab02be15c416782b506820cfc6b08383041a18e445a940503f1083669093dd074a0ea46c2915d01724684b8e91c083570e1c9dd818985de203400394f12b7a4e720afc0db00ea0064008807d012a15c41a083330e76143c0af8e89059e187c80982c92a4618e428c981b31d6352a0afc0190022036c03e8075012a01dc2b8837b2f863a741c18d3d0402056e07b8d21116a44d208fd5370ff2047a04ac57106820cfc04a815b174a08046908c1482b70cfc1a08bfd066648bc5f6409586660cfc04a8e8917ca1de4295815a812b15c419f80950ef20e0c0ad922f174608046908c1282b70b3c30f840f0a0656741d4860e812b15c41a08333067e02545cd82011a422fca04ac1bd070e06aa03ac07d0032004406d857106820ccc19f807516862dc45998383012a2bb410098eb114634841fd88b514fa1fa40af409596861de4599857109ba1a7c5b4981b16c101d600c83330022036c03e8b19162e0cfc199834102b6143c03a8571012a19b41008d211b122d7a0adcabf15722adc560861f0ef20e0cacc840f122a140c40898eb277619b203ec019002201d406d85710682056c03e807703123fb47be82cf041a36741008d211f8908364988fd730363f120c4c019002201d40c483331d1d062600c83330022036c03a815b00fa062403b8571041a0ad61008d21116a450a106c0770f961fd47d896930f9e23ec3fd87e51b320b3c30f961f0e161e5c3458a0d1889062603b8f791e120b3c30f87cb0ff61f3c3f288fb2c3e1c2c3cb868b141a3d7a03ec019002201d403e415b80ea15c41a08333067e2b145bc8b370a1e025457882011a422d9204acf632486025408fc161273a001a06dc0190022036c072c2dd0d022554af887811509036e00c80110ae20d04199833f00ea036c072811f18f6056c64f8cfb0706062462482011a4233520fcd169074645820c4c2cf00ee15c41a089491262001c675890d273a298cc0d848b13864faa0adc33302b5057e07b916882b7145c63c411f97222e0c5c28b8f07061de430f840f0a0663ac30d40e5959e1f6455640db8032004403a857106820ccc19f8ae1196e340c5ca8cff086e01dc27f861f189a0804c7588a31a420fec45a91610746108c8b440758ae20d04199833f0002647cc94972f0746348418695fa80230d04199833f0032004403a82dd0d0257c4385830d0e6a523c8f880070b6a01e405186bb0de2185406d80e5023e1a9c9f888f102b6561c797415b8e761d7a08fc73500f2057a072cf312b0e309a06dd8a111f901d6008834106660cfc00c807501ca062408f815b01b607e4797807709aa566428185b5122215d439a94f12b7a535a0fcc50f09aa3a1a06dc341066600942af850d01b6)))) (q (q (ReplayFast.packedGroup 6 0x87c21d91a307f50ace1598a7b07f512ee2d79756896b150cb9b44b386e61ecc3a78a24891b056c405445fb17e0fea22dc7711a8510de14b92dc856f171c15b83fa878b0f14992828526dd10ce2238b1c85730ae425a83fa884f22a443c88a712062294a5c96dc87f7319c02d8e1d0682319c1fd8c67084e64fc02d96df1c39015e0c5838700ad109e633805b2fe50fee0128b0687b36054bea89110e1653c4aff946e85af0af416b82da878b09dc148934287630ec497c828525990ec613e829726850e367c7805b19b90e2623d84811d850e0e7a3805b19650dee5378a5d0d3e29921b3c06d0fa90d4e4e5805b12c50d1663b8cff2b72340a198d17504964c6218fd0a12212096480e431bb0624dc49d486d327410c5653a8da485e700944bb42dd85ba4d6c9b186c326c90b7616e86cd0d8e4daa16ec78f26b90b6e98486cb0da24e9216bc6c90da64e6a15ac35322e10a6688f91ab04b2478a140c28523f108e61618c8884670b0c5ee422f89b209dc1404219851e083614d936e830b157c0c241f9a32a0a248c740bd816e02f20eed74128f229ea0d5c29b273d06a636e8a7a834b507426841a386be31ea0c4d9112325057e92992af0532467a0add3f1100663b47e084ca827735e4c2540db8c76150406d41338bae1c1a094d58b124104862ba97f8823f56dcba740e58a1e554a041c083191902563808270811f445c87884c720d9020e0418ee880eb521cb8e4057837a1cec3b893d2803319d49e194ef26ed00462ad970a80030d0400c8011000206ec003820905b601d403c80570ae2241c31d837300fb0bbc07b8d0c80af0044000801900ae01e416d80750376001c10483ab06e60bbc1b080f71a2d01e626f8c5680eb137c19f8bb080af0064008800109be372200cc011000206ec003801900ea01e402b820905b601f42b889070c760dcc17780f71af901f603c820905b6137c047407980ae0cfc1048361185a15c431d8c1480af0ccc03c805705b62534483407984120b6c03c807d2b0a023e1d5837305de0d8407b8d7e80fb01e419982db00fa023c1b08f211f8e36247df408f837e159410481bb0a3212ac31d95d70a820d84a7480db011e3a2479c8f2506ce3ca2047c361012a023a06dc4ab116e5aea04ac361037e025430f8fef1fa61de40994095830e0d840b3850709722f243b08fd911de23c447c857b112a4fc43fe83d70996577c0d4408f9f9a36247e4407d8412547426f83ab06e60bbc1b08d7e80f30cfcbe54075802200b4000405780a60824ace88a307f613ac2b883330b020b6c3be972f32525e74186852d096204ec158402d89be31fa00cc011000206ec0038c7b1d3e0ccc19f820905b600642b88053120e5674451863b06e60fecafe805717e6059c177802d061e487a016c5712de200b402982092b3a228c1fd84f309e213bc16d863b0f2e0ddc3cc877f1ab207b435c92e50252184c21d93c280af0cfcb97830f243e059c5f9401986660cfc10482db0032015cac283ab06e601d47aa95731ead01d63468bfe80af082402b863900ea15946008bfb17fe20042c6865d1255015e2b282092bae015c03ac0751d123c244458f0680eb059c39e81872a3e3e7c7bb405798022fec5fa8bff0cbe163200cc33f04120b6ca8e84df07560dcc5f982ef1ab100061a080751b5e01d477380750002004400c805300ae0cfc03c83331c6e07f416d807d011e308c54e8a9b1d12061c1c18bc92b322444425831f01ee25c411995ce811f2f6c6c48e8680fb01d40008eea80af01d4000805700220064029833f00fa0ccc0478d951b26353c6c48ba0811f0044029807d06665f2404788cf17b5023e6138fe71e62143c5c390da80fb3dcc7b78d5d17f21cec30f850f0ec20ccc09040799d3601d600080570a2a0d0403a80791baa619c68a40798002015c00c8515068201d419f88bb114a3ec4a5c8079066601f468c95991a1101f62af88d52f9d01e645d88a929e22ebc1998c1e80eb015c03c8011000200640298515067e01f4199808f00ea02546ce9313174902562af9597043253947a08fc4811f3df46b08bfd20be3c1203ec0110032015c000833f00f2014c28a83330abe01f40478e89012a60d46aa4095ab2e2fc43d18388811f157c7dc88d31b324c7c10c407d8abe0694bb9873b114a47447d88d5f27763a2203acf372b2e3542000c05700ea01e4003801900020dccc50833f17b60bbc69d407586e2006202bc33300ea004400c8053067e0d0402b8c5d195e33cc64d8cf9171a362467a405798f2004400c805300ea0d0419f805718a6319462f8b7f18c2566442e8bc9179a2454398870b299a5d9462c868b01a212844cf82d480af004400c805300ea0d0419f82db00fa07f463d805710ba023c07b8c892b322454a668d892eca264c4c88ce12b9e1a2c511408f80220d0402982db19fe340c99388f9299a5d94672868b01a2216203ec07d00ae2174047905f188e3624624408f99fe313468181c507022e1cadf407d987232dc82f833f170901d664380192a561df40088053189e0d04a86800718f2322c644873d0661006600c80831dd2006404192e28033004400c81fd0b59015e41f8b9480330ccc44d8341067e31ec00882db00322e4c67b8ca11a02312c42e969307022034b5c8879109608e41d84019990e0ccc19f8b8105ae) (q (ReplayFast.packedGroup 6 0x64c3598049009a20fc228867f124a0b840988745924e016c3a249278ac231f2492c4a7043e03c435980ed0326013441f845101da06b426b49218e8a32941af8cc6923f0c4418395ca921f112c26b49098b0e5c8c483c21f03261acc026844e920b064c481c30b0602572a3a2c36506ae32d23a0c7410e8a138e11c807d0f390fee3218158803300641fd427384e6138a47ec2732e1d171613985c491f709cca2944cf84e6133a2acc2730ab1186e139861a834b09cc0d2402380460fea388c71107f5077613981dc91eb39cc1fd417982f20fea386c70d07f51d263a483fa82ff05fc1fd407b80f60fea409c81307f5000600083fa919323241fd43c784e60f1a479caf307f5238e13995608bbb09cc2ee48df84e6275a46dc2731c8919a6139866891b309cc493483384e620ca46ac2732165234e13992de918329fc1fd48bf84e62eaa45bc273299516ce13985b2916b09cca6f48b391820fea1c7c38f07f5229e13989248c0318041fd489b91e60fea43bc87707f506b613981ac8e4b09cc392443988720fea44ad72d07f5222e13989de893709cc24d45fd84e617f2443ca8f07f521ce1398a5e90bb09cc53c485984e6286a395c2730e5502ce13980b281ab09cc06a41f184e607c2425c27329a12126139930087170e2c1fd476384e61d8a338c67107f5211e1399704907f252c1fd46b784e61ada137c27304dd1a46139869090775a9c1fd480784e6388a402c2732e3d1ffec3183fa8ff709cca0a47e992be0fea3ecc95507f51f3e13988b28f9709ccaa047c184e65ea22e5c5cb07f5137e26f83fa8f7709cc8e547a3abe20fea3c7c27321991dde13992fe8eeb09cc987475f84e64c6a3aec2732c951d4613994128e9709ccae3473fa91e0fea07bc27301ed01f603e83fa8cef19dc1fd42af855e0fea155c2ab07f50a8e15183fa85530aa41fd42ad855a0fea153c2a707f5034e06983fa854b0a941fd429d853a0fea150c2a107f50a7e14f83fa8e6709cc63940cb81960fea11bc273046d0b8e13982e285cb09cc17242e784e60b9a134c27304d10b7e16f83fa8d071a0c1fd469384e61a4a34ac2730d29037613980dc85770aec1fd46878d0e0fea33ec67d07f508d611a83fa85630ac41fd468f84e61a3a063c0c707f5033606683fa85ab0b541fd468b8d160fea00cc77f0f220062396c19b0ea1047e08f83fa8e4f33bc02d8f9a81a303441fd471786ae32c2321cc890002276a00cc687003114c6c65819289d300041fd81ad09ad138e31c93dd2395118e53e8df483d707ac8c684c723d50e1e00380a7814e0a3c14891d923ca131c8c542ed80020c2ca0e830d128e0fec176800b008a1e5c0d6800704f20ea4321828324da4864263927485db000417640a79aee0a6c053416382c600b40008e8282c700b47744121919e06f40c1850f0e7615f41c384632caa5bb4b7792430a621ddc3ba88ef02c613a43ae87610b9e138a011c0230241047e011811e8e23008c38b401980460062386c02328191c1e01189be896f008c25b4701804656b2205c02308151b76011976a8dab008c46d46c980462362361c02315f50d8e0118362871f008c1c746b38046255a34dc023100911c6011847080e7008c039468d8046238a338c0230ce119d601195a88ce7008cb7b415d80460572331c023304518f601196228c33008cb6245cb80461d2a26fc0232e990eae011932a8473008cadb423380461cb20ddc0232a3503de011890481b7008c47a4099804619ca03ec0232785014e01185ca805b014c170802d09be3aea016c4df00a60b84104802d293e01f4ab4402d80a60b841048001005a5774349402d89be014c17080db0d7200b400083fb037618e407b84a50ade0da431e8233274a0a5c1428098846719d46fb4099a5ea4cfca0e9415013103de01684df00a60b8406d86b90412000407b83fa837700b426f805305c2036c35c820900020fec9e880f786d218f495686631f69036e02982e10376082424c963301ee575c06d40f78002082424c88a3005a01e41fd407d9b4e187c75e407986d23afa029c07d191e0d0403e807909be01f40dd8007041203dc02983ab06e6186464540f780fa184c104863924fe01f4000823907f501f60dd800704120cfc00083fb0d1a5674a71949f120e146431c837300fa08cc177869b058603dc6bd469b8d1a0824a71949f2b3a146431c807d0d3600041fd835d1ea11a6e00083fb2b060d747a942338d36000411983fa8d37304cac18c1480fb1a34483837303760824ace8519000e0cfc03e8bb08d1b17ec3ff85fb0376001c10483ab06e60bbc07b8d408d033efc33ac61f1f8519b66438c8f19125964641461b8b6e623a30bc61705120a5c9b14617a5e60a4496b46138e623352307c0012e1d17ee000836907f5171e0008a4507f506a600081a907f51716a0982b88b5b35a402d8c3e8b1f42e4aed905884f324fc2c782790b4747ac35991da8b1f4d1c91484c726711636863827920710d5694d83552521162e64a80068af30aa4a0e45598046389c34785c50c922bea295c52b23560a6c97c452b852e14aa297c52f02bd14e6929827d24ed14beac081888a5b00040af83fa8a570a548f345178d020fea28ac05b132113fe02d896889b317ec1fd44d58dd60ae206bc0d70571134602d899a899b016c4b7443b8446) (ReplayFast.packedGroup 6 0x11760e9836d29fa14741058d2286db128c486856f2a2a0db4b02812900a90db641f87f30fd10d8e22e8c02847742b43c690ae816b152c2a4823b096d015e8bc878d22ed005624b80150ade1ad420a8497000253f42778858802b005400f836300ae02d466c8eb0816b007c1b18ea480af007c05a83631d66005400f83630b2e3ad469a8c7d00ae3c3200ac363003e082c24b801506da1ad42d084118a8231b21b6c0a92fce5e3c75241eb89de168200fc015092e00043fd885909de0f8cca389e5082211b432a83a9003d036605b81ea80d36414295401fb20a1be434a85ed1489005624b801500021fec42c84ef07c62794208846d0caa1b8c00f85e70e49005624b80150dc6157435a80a90a823eda00ac0b5092e165c00a801f00d202a4bc88813127a1c02034c49700d21ae4235406986c6165c75a8363002a02d400f8069116634d47558363016a0f6c3378699092e13bc2d0820b1f1631f4400877106c6137419a836d1e2901a624b8597127a157200fc66d003d005603484970446036401f836d002a4f9431b4015a7c200544de40d981b20d8c24b80fb16350db63f0815d8686082a07dc15d22e2123c1b64069892e02a407d80692ca66092380cfb70d73150435ac599115e167a1ecc05b07b2320456589eb170114ce0c1850f0a6656fa1b6c36d22451a7e02d8a8d191d19be24b855c87b3016c61a8c8f191a322c1ec805b191632346478c852f4e30d21b1c49730e627942779653304a11ac2a787fb0fb105760ae836285130a24148829722910a268b18289229907e6337828f03f119be0fc82952489007eba081dd320a011c00f466d8c9e178434a4651a25a44c4124912a8abb11bc23684ef2e25143609682ea813f027c0338192891f123c4669170896f440487f85548527467c9578293250d123e4668b028897466414a924a884f000475843e18b0e1cb21b7cec51642120c23c8fce86db044c086911c82bb04440ae4363a2fe046c55d435589620c52194c35524ed0c862c2832106525374545838e85e30bc45a784851dc90bc6241848116a10b5e16b8f9708fe2d3a16bc48708f62d320e4c05b172905c6337870082c70dbc02d836c82bb23348bf8109238904ee38b8cc2825f3d0c02d8cae80df18f4037819281331ccc973405585e22482027c00d009e015424780f5082a1f4cb9a94db09fa0f8444986b50392192432889090a8a15cc0f687f308a2034409e83c480ab013c00686b8809f01544c2800d07f6013c02d80251f4a04bc04c836901a223ac18893af0f1a4eac42a82ab26e104be34c869f109a3e5a027c00d07f6013c34c884d1011040e2f688fa809f323c02a8c7d01321dc400683fb130a015410f8103009e13f40c7819b0fa6321c2ae8b81190631e4286847b1081040e4c28c870ee220dc3d38915299a0fec2ae96470206109c0ae8b8882070d6c25b8ca6809f0fec225810303ee05c40f694bf01c203d435c8163009e0b7466793a1025e0d8a027c4a1009e0b5c9d0410387f6040c452813a82071dc4a5c87a706e607d407080f50206320a225c985190d109e6c78c85277a229421394b92ba231e419b8c8a82c7596425b8ccc8133261404c8055124a323204cc9850132058a1e5c5d728c5026604c81fd80b6243a0f9d8d10192033c31e4099813201544bb409980aa009466481f30132058e34580d1112a058c3cb41f38ef2329204cc055004a0264662800d0aee647462a81f30f56000c44c41f399920fec41c8cbd2c9e11ec48988dd1109026602a800d043e1ca441987970132647447f8cb882c7153c2bb87910e6a1154c9c87f280ab00040f9844b10ba221c0068163067e015435c81fd07960fea225c00d110e1ae40fe833f0aee0fec0b180550797202495841f3801a221c016833f03e603841e585770ae6058c00380550cd90f2e0f980f1043e0f2c48186b287970bb400681f30796221c19f800102c6015435c83fb1012325a1e5c001024e04d4c8e82ed08a2113c2f684170d1d07ce443821f03fa0cfc0068195039207cc27981990c7a1acc024803f02960f2c0a682bd08e60bb40b1805500020fec0038809089507ce0fe81f2910f07f4006848f01ea10543e99735112606540e4890709fa2a62225cd6519190b7623d8ccc85b71b644f1859285af11ec67341978c7a07b20a9c197072501ee16e82d70d9e0b6a006c15305be20fc006807b0fe500360a980d105be20fc00684a7029e0efc443415382a6227c253867f001a112c482490f86ae31ea482c577323a08dc25a9384913f15dc33f84a7323a114425a97b50f39054e2538153323a241444f98d1000627a244fc15305c20034c8e84a730e21d9c0a681ff113d24160a982e1094e13cc58e889e82a70034253821f125607f40ca815102a62414487492b930a227a487c4a7001a112c0f6991d124e27a20e4c0c9039202ba482c05f0d65227e490874586d22492225c045007e053a006c0ed120a1a0c0d6800d089604c4487444b801a241422586830bda15dc49388d50092227c3a24905920a24ac092991d30e124ae482991d094e241422881270dea1d74117492580b600947d1490581da03c410f883f009a2412006c925001a249c49582df02fe034420b9825056d24ae492800d124e129cc8e823708a2179c09386f8924f17b411b8682924b03b407884a7043e))) (q (ReplayFast.packedGroup 6 0x11a41d483290b8d11a623487cf0001132611b8000891f0bb40c1446980020ca4211d90f233d0ca606f800106526414170800314790ca619480010006281a194c0010e561f2c2fe83a30752037c12183330002222c17f8328879f42d413e909e873764140004285a2e60a148ad438187020e6c23f8ce8878f5dd4000439da0f2414c263908287030e6c56c42f585da26c214bd26f04fa492a140d24d052a466a134d24b052e4a820f7d1fd052e07ba0f8c1f1050a0a5c96341f1a67609f497741ef850247f20ccc5ed009208da082d90d24e2466c13e8003249904062d0859f09e2224207fc7b70f6a13c417a40d98002082401681a90d2615c444696f10d6d02de29588490761007e274975100f20004134801f095e00b4b02816929c60b842d083330a8613c43d8875f0d4a132444588b5016e0c4c17f84cf056502de52187770df1007e00f84e92ea2001c134958500f20004c8280b701b22d8c38981050eea284a06cc0b7000215c417683c6816f007c56584e90002561413480b7003e0da45b140b791461bac3cb401f84d213a403c8001020e641400f80b7074603646978937328d0366274801f020e09a403c8001320a0cfc05b83a303e252dca8e9751000e0404279819b03321d4c07f850310322c2cb4d80d8820313a400f810704d201e40009905067e02dc1d181f1296e5474ba880072b0a52340f780ff0a8a002457e859f079e1bac40c833301b3036421140b780f213741ce848e803f0cfc03c8001020e641413484e92ea2561405b801f092e165c69799470992150427783a308d21b7c40c8333070102de2749585020e024c03c8001320a2f5c080840b016e446a080c107020244921c0d4751eae3c8c1c08d8084d313a4ba88079061a1d5400082692f6e1354281860f02bd140e00082b905660b84c8244d5899e5e82134c0790002538c451990504d213540c144e980f200041049905075213a41868a4489d3082403c8001320a0ea426e8a45073b00041ce81a5122e5a6c176830b014e139632785ed0d29069600085110ada069226ec07903060adc2f6830d099215b4a8a88148993060c000839d122e5a6c1858278896f0a148f342698ae2217400040ab8ff62014055826883e307c400044a384fa4cda247c0010f9e06a2106c20d23991236402879a88db44bc13e912a88cb06f4246962688bf096484f445da55e0a5c929443f80f26412213c55b3181102e08388ac87b31a7c63e43d78d0237da1d7c43f05650db645f8000807300e4c32409f8442027a15dc26d000108063be84e52a99076e23c85d083ab000420541c58b861ffa0e1c80907f5060e26b82b082535494c2f95a31529048628d807913ca1ca422f81290f2e6414375843a8053016c5658029095e545cc39402980b600a450b8b0d315631fa014c121152e00a41bf805b095e24340b481832b462e220c1c05b0f421f9a090ca9706fe0e7402c81210ada54545a4412180b62b7cc7c8b2080b3568c5a44029873a233c59c873b06fe5e14477977d0c2a060c3fa9753024201c4c2b82bd073a074c0d08e552a6215f402d84af0dee1a64c6d8911122a204429981db2b7e0f5c1d78059038659a44bc8029199d04a628d94c70f2e555c3bf86748243060c1bf9785291103aeba082ba80f30754075913702520db403c8b5316ee17ec56e407986da01e40ea81c501d6128c090877107b22b4468e82010e262b1ca58833315990f66075836d094607140ea8079024255cc68e8b1a82430db403c81d5038a03ac094893915be2d541008aef02420ccc59a407983aa03ac03c856f226e109c1ec8b792c0a3eb2213c0eb00f215bc0948b7b2c0a36321ecc1d5038a03ac03c83d9000233245ab8601107e07fc63b818329f2245c1df8f8c87b3075403c856f07b203ac03c836915c10f66b02836919910756094805b191a0d940758a1700f244dc094860103fe03ac21083d8838b109c0e281d4884f03ac2b7812900022aacb5f8aad06d22b0a0eac0eb17aa27ac51440eb9a46075409482012ce203ac0ea820106ca0da463e43a79f06016c66640eb81d6128c48693dd03aa44dc094820108ca041c34186ef0126109c25b40eb89462434075846d074e4f740ea9137025201e41008465020e1b7c3d48093084e123a1d3d40109de53f217cd0b504ee0a1485f417d82fa0c4a075c1d5094644dc0948079040211941d3868308ba07842b78581121a16649ee84eb084e132437793f505f254cc3c380ea85f31af417c848e899307541009137025211949ee84270946243425bd921091f015c1cf446d80f20e9c251890d0e911176b318a04884f041c1b1805b197d0e9e0ea812900aa08061008d22873f272466b41d5825207542b7882283ab041c0ea856f0946166428e8d230002082a0ead3dd06d231fa03cc07900b604a4646985f00f10716a7e851d1e2501e60e29137084e07142b79515226e04a403c8c8a838b15bca8a8129038a01e40e281290002627475941c5a9fa14745c081c518fa04a4000951d18720d7c62541c586da53f4281856f2a2a165c25181290306117468e8cd70ac61c4c3eb839f077213244448fb103aa0714653439fa9fa15bca8a836d09e2128c6918001073e236c2368001089a12d420c87b301660e9c0d4446d8cf60e94238439f921a15bc1cf8451089e153c3d983a709d1) (q (ReplayFast.packedGroup 6 0x3441ea83f10c2a087c04b80c300f218bc34d8c7512322a546c689251f461c544a240c3800a01342f984c90169025e32d80970c4e3082047c005323a02fc85a83f102da12f44a9804d2d3617cc10f8549098214fc13088f50e22338c4b68c210c12023c08380c3006261e48118a092069030e85b9059204a430432387ee811f023c82c902517b2073c56f408f806254bc0479026815f0014c8e8005009a12f4b4d854b05aa030c1f9816d015e249c37c40af800a12f4b4d854b05aa030c1f9816d061601342f984c9043e308408780af217a43cc01886d120620f5487f40af897a0014b4d804d07e617cc2648c21026628140b6821f0a9a130c10d83d5054a02bc0c9807f27ba218a11ac0310da640ba10dc21b0d9e1b4c87a421ba1761b3485f416d897a5a6c2a4853f0f060aa42294133a0f641f436986cd20de1e0c83f410f9842130c0da8343010231d438691070ac26222061c005009a17cc26484bd2d36152427a84f90a7e13ac501840911ea128424e8c210616030c1a181b918ea0844883861f124a318a061c21520a63fec81081cf18c62b7c03b8b92817f0a8c1528260816b602c472816d16a9027e02d808f869e3d22028d93911ea0baa01bc2a3216a0d3c65a400586160012013c78d203100161868005016a009c01b80bf027e420a01bc0b5004e001404790b5218609dc157910d0a9614fc3ce823521de0eb48358037008a0bd410f84f509d6030c20384032032135418090b504ee000426190d7069e055c028904b013e42bc12783171b8e0b446e940518436027413d80510f8d030e05a802721de001404790b5218609dc157910d0bae41ac01b821f1252412c13d882f10d60ef41dd842b21f20ffc882823b11a206d41ce40b5800a0bd427a84eb083e0aa420381393209009e002808f004e163c05a800305f102d6000854b097a14fc157879d0a0642fa013c005011e42d402282f5043e152c27a853f09d6030c13b8001055e08d43ce90eb0baa1e3401380b502664f3c462942504f6411c494810f080504ce35f952f026605b61678de6821f130c27a84eb1252027c203900d215213540b640bf843e130c27a84eb080610043c780be8187176c002808f216a011417a821f0a9614fc13b8001055e08d4013879d0186131c3c68641016a043c494903b04f620d43e683cb0cca10ac367906307fe4192087c4c309ea13ac20384031fee1354099810f2076027c82b816d849e38446f34133862e2d541668b72816b130c27a84eb017e100c09f839c811f0bd413f4027800a0bd410f854b0a9212f4261853f00020abc15182350f3a023c49480bf1642009cb3a813307fe02d403091b30de102d685a86bf221e02d48274133897a14fc275859906de43ea05fc07f09bd023e00084bd09ea13ac203840309aa009c590813f09ba016c83f878d1f39009e01382cb059e3e6a013cde105a23812002c2f5043e130426184f509ee13e4275808f080e100c05f813319c60b64002901f205a409429989af12da1b9c18c8869206a42d4412942527ae07442c69023204e4ecc17f832f2051001616c84bd0062009c82c90b9135e073c436887111d21fc43ef8cad13da05b41ab80052ede01dc62d42d9a06e00c4861413385ea12f405f8ec509d613d404784070bce100c376813321de40dc21882d9221904ce05f84bd000e13ac27a808f0806101c37682f50a8a165c28e81328b2f179c16c4545a03e40b429997b105561e243dd87550e3514ce25e853f000e152c3ce90330a071e34678805b1f3902fe27584f5011e101c2f3840305ea02fc2c786ed0a0614cc17a84eb09ea023c20385e7080602fc2c786ed05b214740008133853a04ca281c0bf0b1e40dc16c851d0a8a030a16cc41d05560a0c85a40bf857a02fa047c08f0ece0b64281858f017f02fc01890368a071d9c25e88e9195a0d5c1ad82a519e242d428b834f09ba0c0485b42d9811e1d9c17a8329097a140c05f82d90a7e152c3cc40bf8b1e00c4299408f85ea152c25e853f0f3a1474000808f00b6140c2cb878d1f3a3e4c299854b0a7e1e7425e805b1f3a00c42c780b9017e051c5aa4597a066073c833408f85ea152c29f879d097a023c7628cf1221e165c218878d21dd165e3c690368a8b43bc81b80330f86175c218803112a2163c14e90b48a3b152c29f879d0a3a165c0618545053640da2cbc4bd19e20d94474451d8a9614fc3ce84bd0a061514003851c8a8b030c14d8533a03e131c816451d897a016c5504503a0d6073c81b44e999120b3463e44ddaf1a23a226ac6e10c4e196a099d0b5026605241754133a04241fc83c90530136073c099423ba1de44342eb910d0d9e412c05ac6410a9a14fc13d88350f9a199411d80b504a2227217ac4dd09aa127c25085490a7e13a422a850305d20bd485a82832071140e2f6858d216a193c39244e989ba1ddc26a844709ba127c25084f509d6101c274930305f113a6174833f0cd2256a26ec5490a7e137422a82ab0616431c018903889bb087c2a584bd098614fc157870d09ba13a40d8830d0f3a023c88b910f0f1a28dc67844e98616196226ec00109aa12742508215210d13562a484f50a7e13ac226844f080610043c782ae899f001c603805b171511a6240848715a902ee05d8ad2865311a41d480010652135c267864f000217b41768694899f) (ReplayFast.packedGroup 6 0x1ce02b83d70509014634788fb0f0a1ec2015c0010ebe236200ec02b011e025c00e80b50142007405a82b301d6028c209878504e100de0288bf2803b007404f851b005610cc109864a803b146c3a18923006e007401595cd0c961c74039409f8686146c0158037017e02bc05480b5056202b49ee809f011e024c3b48337326e0d52056c64f0b0a192c3be80ac817f00ac2a181e5082502d61868036815f00dc18688970a3600dc00e8a33011e14fca01860d12da027c01580af0e52192a057c51b0a7e16649ee830f068657b467184b106c6016c62b40a98a361d0c491803700561ca42ac409f80561d0c28d8001292e027c4918558813f00dc18681a8811f00dc015851b1522023c054809f061a0362054c72f006d027e28d802b1522084c325808f006e027c0ff94030a86104c18680a181420eba04fc51b006e007404f84990b32150c20986b10d5e08ca04fc343013e016c28d802b1522084c325808f006e1c2c05485ad173a35c46b5898d0eae3074206847702ce142473284ab246e02c418880ea8153016c054837301862f52054c51b00562a44109864b011e00dcaa88785061a0eba04fc51b00562a44109809f0c9632040ac8c8d0cbe616c9cf409f895631fa047c51b152200ac047864b293e0524a8b408f95fe146c04796330b3208240ff8543150e5542047c49902925d44c6f84ab028e0e8c01b802b061a0d0c3b4851b1522023c02d8cd300b6332c02d839f18ae197c4a7408f9972146c5488c031f0200dc3858eab074e10342bd84b90d4e22241cf856b1e7500de015851b0b5600dc05485430826527404785a12c5218d2047c0a90a86104c04f955107460dcc2d5949d0ada150401b851b00565cbc548864b040a0524098813d03fe02bc047970305725a6c18580bf18fa02d45ea80d71d8a0bbc2d640d7818626346b5875708ee4e32061c2ef1d5502fe02d8620815f1efc057805b0a76332a057ccb918063e141778c1c8153027c01b851b1342500a04fc01d0b5600dc28d802b2e5e2a4432587430152104c2a1861928061664c7883c3027e0a2c075830b015e027a05acd7117ba0bbc39340af80b602bc658835b184102be02d8ccf194e016c49f82cd06b6318a054c01d0b5600dc28d802b2e5e2a4432580a9056625642f3834131562a1c33940a98b56180c01580a9011e2562054c51b00565cbc01b8a910c96583c07540a18caa19241594037814200dc2d580bf014200dc2d5802b0f0a02a428d85430b32500c3c285530a96028401b85ab2e5e007401585850f5e0e9406180af0169030e1d285850c96178445389f3064208ac73540bf8056104ca1b945512b216c41d740b5875e0e442f383cc815f16140f383af1cd6179c36140a9981e51544ac83ae814300ac04bc0970a8626d4a014097a8c25542028cf33167500de2d5801d005618b43399461005616ac3168629003a1b0c047993d0a365cbc9ee864b05660adc3b5830b068200dc18080511d2228a404b87591985025e54982cf2e71023e81586bb0152521a01bc02b0b56007430c862d0ce60e9417586290d8664f428d972f27ba192c2c2960f05661dac022830b000a0c04a6e80530ca602842aa8595006e014602d891930fa32d46568ca91962197c6bb4037806e330c3ac8f44806f3a4401b80b506c2246201bca29012e121498e834f26910076015851b043e088c01b93dd0426192c15c82b3003a04f4b14401d8446087c007801d0c96035a01bc34109fe2952015c05100b600ac01b808f2b461e52047c34114d500de3c483690002160a015c05100b600dc28d8201066e0d04047802b1671023e3a1808e80a300dc28d8051017e080456f84ed015d02fe48d9941132902be01b87430a36080419b8adf011f12bcca198a92c5d014601b87430a3601440b4994309da56342a18337304d0146567835b06be00045684037806e016cc2e808e806f01440478789006e547404fc23f18f9025e11e8cba806f023c3c481070682146c01b84130a860d0cac640378d521a9404b80370dc20574b19403780f200dc2d540978d4a1aa403c87430a361b6c36f89230d2a16ac0bc871f0ce1023e028810702420d041cf4051902e5454aea85432aa2104c1d286a90d4a01444fe823280a354542a1881708261aa435295a300b601441ad89730465014602d8995046500de1868233003a003c11180d680632d4c02d8adc804f04f4174400580a20014c8e830d0602001402685f3099200dc25e969b043e152429f8031124e127c47a817f31ea0a8c85a80970f1a43e486b834f1672046c08980271252412a018c005061a0c0402685f3099200dc25e969b043e00c41ea84430546034485a98f5011e025e86990f5069e2ce408d8113202a24a4824408f94721b444724031861a0c041858037097a0014b4d842105b21e340189059217e409485b802f14c2073c85a809b069e03143ed91d280630c3418582d9006e1e340028301009a17cc26484bd2d36087c2608031203e40cc813844114c20e3c85a834f23a61f1441881d1206a180c3069031204608d4128898280a30014c8e8001097a5a6c2a4853f0f0615e40284037861a001402684bd2d3617cc2a584c9015e0fc41858301323a0b5405f816d216a023c04b90b7013e00da04bc4bd000a5a6c057991d009a17cc264830b0602152c16a80bf011e))))) (q (q (q (ReplayFast.packedGroup 6 0x32409c8127027a025c0bb81e7027607d4635882d00de30ec1ab8c3880df18f40ca870700de18c20fac615080a30f40ca82dd09361aca0f3c05b004a0d743194181948200d20acc17f006a0ba451e402782fe0acc15c8035004e05620bfc0350cfe0ec20acce5d006904be51e803481b304f452040bf844a0c4a01cc827239d00d62bb868b0f361dfc3cb84d91182060415a82b901a6032c068800108421e241648035017e00e41a582c9025e0564108403985920acc00092cd24524d0c2ec82171036207c42987cd02c6169433583490c7e4cb49a2822502fe4d0436682d704ee1b240f340358d1623040c082b50572034400084210f1200e40fa92cd24524d0c01a85d9042e207440f886f0f9a169406c82d708860eec99c41f58f120004164834b042200040978159804a20da01cc78908421a2c15a8181059215dc3cd85470a961e5c26c88c10572034c06580d10566000403c852527ba0564b5684b505c200e417781f504ee0a2c16c882700020d62177c001033618f41be85bf00b64fe41bd82d9051500e6000820b0072494a170c00111821e24210868b056a0604164857710860cd45ad42c9a4624bac99b82c9270d0606345818100f20ae406882b300020baa16cd2fb27560b2491f428b85c24d1201cd29d24ee4abc01c941b0795060634582b905660a2c0c0800101a20baa0c0c8c101a200040c08393002e08841a98335042a57bc4764211842249dc910925305924aba145c2d908e615dc345879b0ede1364460837305660af415c80d1016200041cb8393033625dc514802518fa31ec64797cd0516322c07081ed067a0852170d2cd24524ce49a182170bae18fc18442d98d16230415a82b901a2000421082d9072e25dc514802508fa320a16cc78905af4cf4978939f059248e216ac8cb02c50b264d98216856b1a2c1878796851704743f187e5297222ac3d284db0b250a263b48796850b1454534427d87f2254c1e896ab0c7103fe508868280b3476c1419338806303fc02c803081ff007c76c403184fa00c407f834115b903fe13e803100020d041b48b76806303fc00e803081ff2c6c02d80fe84fb285c00f8b1a84f70bcc1ba42778dca119a13ad8c5012509ce2e985f90d8e096431142678eee0a8a130c03f1a6e16bc11b42539da211dc763423f89ca01e44d8423d8f9e135a04bd2f104fa4cf201bc23d0002025c1cd93dd18ae0d7401b423d80025a3cc8240978002641400080790c860b0c04b84330a3608f4139861f0591025e2b78001047e0bb404b423fa7ba01e43218001047e0d041b486610c72184c9d3423f800201e432182c327ba0d043408639059108f61cd968f27ba118a11dc139083e64742024235827a1172119c34105c508ae1159343053646fa115c283096d086e8d088e284271214447420d89d2313a104d27724a609d4943420182720b8a0f3c21124ed045649f87eb022a168a0f2c6d1250d013e107804f0429030624c8491169102ee05d80c0812f1e6c3c0809683bb0a5402141d187060d741ab8cc48353040410641a58cf21e5a0d1c2b502865a620bfc5e3075505e6000816d86d2068a0aed69b2bae1fca099c42f0136099a090cead004a31f2089c113037e2fda089cc931875043e29484810b5901be277806e82030a3c14891e681ff00a457040d98702016c16b40198f2e00643cc40d7912a1a2c4c540d5844a003c010817c818721f426540bfa7ba570c245890d2d5902d61b98535144902be10f8223056502b62b189a48157330c65d8477197902a632481ba814347dc086919e813f4bc414a91e0812f23f41d8405181be0e545ad84a325d5010e97b92bf04a6453a015c00100860e8c1d480ff012e1b94015814105cd00ae000804307520e8c07f8051013e00ac32a9774813f000402183a9074603fc04b86e505cd00ae0158001012e010c1d483a301fe0b8424c84bb0e4a014402183a9078d025e02183a907460402021c0010056069418580432d360c3402883870056010c028809f0b620e6c10480a1000100ae02881a900a200041d183a901fe02ac15c802b09e21d342d086e520561264173408f81460372021c0512a3a007404b808f013e02b402180a8815b025c047809f0157014400083a928ca3972054caab012e023c04f805103ba0002021c0b127ba01e4b478001019e00ec02182890a4a001c31c84630c2e1cc4a028a5b2d8e2f7204fc0450991025e9ee856f00a2025c07582b7034a1fcc1b68454812f15bc028800107460ea407f859d0ebe13c415c87b3323a262a047c08f094a15bc0288aff000200742c2809707460ea4a32859d09d613c427998b91cba5a3c9ee809300f20004186807306024d2c01b4097811e014404f8096814323f4117409f8002129451a83c4812f16c4028800111fa0aca047c56f00a2000458e859f09d613c41d483a50f66154c25a899f0be61f04159405180020ca4b4780790ade025cb9785b300a208241d483a5011e0ccc2f585ed0792027c58e84f10f66153c22780d505fe62b4189409f80020ca42238a4480a30ca403c8001012e5cbc2b7859d0b3e13ac278844700a217b404f87b70ebe062204fc0010b0a0e8c0558182812f0ca42b78079000200742f4808f2ea2167c22388070ade167427895dd00f20004a87885d28c2123a047c001323e0e9430d88fb0db9) (ReplayFast.packedGroup 6 0xfec03795e52b560dc4089828b01c60144285810a821b277410b40f9895a0d7416f843901f1042e0e9874f2f4a11d4452888100de1df4a148363021503e628b82170de902a657f972f0bd2543c054954480eb337c02d82ee8077189401d810d0232481a01dc339241d00c6589828a802b125c01d837d06fe0054018807505be03e4075409187b604ba03ac497002a00c401d837d06fe01d403c88df0ff603ac42c814303d501d6159813905710056097810706fe0df401d849700f201d415c8015318a024203ac51907b65d8c03a4091825e041c1bf837d007601e48d0971d01d602443718428812300ec1be807906fe6084097851907b6125c2008ab30bde02421bfc12f06fe60841be803b092e01e41ed851930265c543cf804701d50dfe1bf812f08366094aa5437f892e24341be803b0572125c03c837f2d62011c1ed885086f715c41bd437fb02604ba1bec12f06fa01e4077856d2d36150401d849707b61464b3a992308021b8c59e82b686fb01e4077856d2d361504097967513a2604a1bdd81b025d0006000874484f7000413d42018002080201cc0010071013e000804e821f000408740c180020302089c001022502d600080b483b300040ec40ab800202aa1bbc0010a19054e000815286eb0004294436d80021dea178c00105e10156000805486c70004259435f80020eda1acc00107190d16000834486ab00041ec435380020eca1a3c0011b150d060008838867f00041ac433b800225fa199c00110c50cbe00091ac865300043194321800217fa18bc001106d0c560008a2484070004101431180023b4a187c00125a10c2600089fe85ff000452e42f9800227f217ac001134d0b8e00082e285d70004175420f8002083a105c00104150bce0008a2085df00047c842ed80023e3a174c00116950b960008cbc85c300046b542dd80023e5a16cc00118190b5e0008cc08593000465d42bb8002332215ac00114dd0a46000839685170004753428580023ab2141c00117a90a060008c3a84f300046ab4277800234d213ac001068d09b6000839481ef000475a40efaa2a04ba01dc03b0db610a4097403b80765e3c097408d8442087c2588100807703dc046803b092e01e433e843f026e168406e84ef01dd03de24b807901ee19f4486827481ef125c03c826d04ee087c3b386f70c921aac07b82790d2909de136807905021b7c324827703050a0624b828084db125c2f6826d0503157437b8a2b148109b62f682808037193c13688470016006c4de42818dbe284213cc21f0efe15c4331879884ef048c34a4275956604ba091c7cf0a2d023624b808d01f3048c09b85a10822167a046c497011a06d4a19408d892e243403c8ab30119024624b890d00f21be437780f90bea2acc04882b902722c3a048c497012209d400a409185be05a4048875081f3125c48680792c6e010407c855727c909ce929914311da096496192aa847f57149d14035912a00d414f899e846f0efc097422f8a3e0f4a112c0011d51001625e80050fe505c6317851f0e5256bc4ee955702e1086e1a1820681130224097421794161e8a10ac405025d02fe2db821f0b921cdc05f4211800232ac02d8f3e841b15042a7879a840f2a5c0d141f9abae04ba0fac99d180907ce0f984252b7507ce94392a30282467a0f3c41503a35aec09741ad8e2654b20bbc00102ed068e0008eb08317000474841818002310c748417f800208320bec001145105e6a8c961c825f54940974159acfa0e1422d413b8afe589c232880b0f162282097c0011d49048600082148203000418a40d5a50a35cc90d40cf80020482059c001197a11fc66140a7800249aa052c001020e085421a4083800239f2039c00105c901be0008eb280a300044bb404980020dfc1d0890b09c2062c6b74021800231f2007c0010efa08940078021043e0a141a187292a1a05f2016c2390f3100ae0d1893a800301bc000802b0059001e5088036800301441d480070002291402883a9000e000401b80df009101460288073000e000417381f880a301240008051035a211c039800703f21bac36f86e908960a0419f91a1233e494c8fb92b104e6450a028c05100e70124003800101be1172028c0070a590126003800100a228f201bc0370106149a01bc08326dd001e1a08006803f1ddc0d44007819e0004c8e82ed003e01bc10380070006234c3bb8a350166641410d85f1014a15bc226849d006e01ca003c06f0002647419d8007003e0bb40248101323a0adc0cc880704f10126067806f040e0004c8e833b003e0bb411f82e7000e0004c8e812f014e012458582370b620352097c2ed000217c4bdb823700160352080c00105ce007e03780cf000201e400f8b67065264141d480b681ab0aec15b40cf80026474037833b06160c342c540c9800608ba05bc1012399020e148843680df05e404182ed00de02dc0004099a67a0a0c8f0406f80de05e4041406f85da000419487cf004f009c29c8034804f009c1d4812e80a30ea429c402780de1ca401380350aee1e641bb877d030211244e68a3d06860cdc11980d503e60142037c035147a0564013803500de0a1404c8a41088e112409c813d080a57741db8177135600944bd409980de05fcbf4406f82b2009c342817f0a7a00d403780d92bb901be04c81d114820f3c2238449019e)) (q (ReplayFast.packedGroup 6 0x2844db803d0c760c0c00d96988143088c49d82b1090204dc31d835e807b0fec03f82ad007a26dc1c5863b27324f841294017803e067404580170b95026604c83fb028618ec04740998416166c01b4075808201ce2f9969b148e0b5200fc10500e6007c03a8873078901d604c807380e6037c03a4099820a007c24682b6808f077c023408f825e585c12940758006041451e4073820a08f202cc00105c5011e0f081e301b500ee978824b262d00de0be81eb0426016c1ac846900e9007e02c8073025e15dc02380370aea5a6c01d801f013201642a08571011e0a4c09584732e06094c04fc6f907f502662398214803f00dc01d801e80b300ec2bb990505c606a201dc5750aee00dc02385710a821e4c02c9905025e0b8c0be969b08e6135c18c803b0dee648c3c78199022a0dba01dc4d70eba00ea02cc5710aee00dc02c8541008e17b404c8a3f09ad026623980010d220fec034c1d104a501660018037808e15c42bb854100d200dc02c8099027a284204cca41148a28ac00083fb04a65c0c0974059b20a0bc201bc0470ae215dc2a08059006d01a6003804708e615c42bb854100d2026400083fb04a604bcb5d97030d2222dc09689c3080902660be9905148228ac0504069808e15c42bb854100b301a4239800107f6094c09796bb2e06585c09385c4808f026404f804702920b8a023c04705360164957409f808e086402cc099008e02c404f8059016e17b446a40b7948a1bac0a382e6813f026402380b10aea15dcb4d89c3148a2904375841c80b3011c14a8099016201645228a41229e28ac8ff810913c205f202cc047051e02640588577013e01649ac86eb0631027e023828f0f26026405885710aea15dc04f84d726e60c6409784ad02fa02f466d80a5098e55ac943409f8bda011c04c80b10aee1bac20e82e30292108a04cc047016215d42bb80b7051e027c04c93612d361d9c2f6864f08ae0c6451591710d2209bc98b8001241e24049d08405017a02ea082c2e300e7000403940b78356011a04bc403025d011e09780b7008e023e2bb800704fe000c1e240478aee64142ba8001028204e402383d5080a107c2f0841d012d011ec828139028204f40238405083e09a2023d90502825a6c023808f03e102de2b880b7020a2a948cf4105821615c406740b7820a02dc091857723c2135c52282810631048e0be91cd05820402085c577021605f4c8282c5239a0b8c085c123021615dc0008007026a09fc3c983c4826b000400380030f2d048e085812f000212b408082bf2389042e1fd82c703e5041615e81f2818702e4061981681c7076464640d9892204ba05ac20502f9024e05a803880f71ca43cb85170cfe024cc8280930f2e145c11980930f2e145c21d834302e201ea049c7970a2e0004003800309ae048c3cb407b81260b8c0be81010242529c4b2406f8a4204ba024c6070c0611ba014c3fb25460794957401b87f605dc087400d80f60fea000c04901b2016c014801b001a0004083806f01c626244b781c112b9038e00d80d900b600a4024837100de038c4ee82bd034a1a34385872306e61ab4a148739280d038e285850719d9012606c801b001a000408380e300a209b402d82bd020a081c0e080491945041634f8343068d038e0008b0d01b30b7c010835d031501be103800f0cf256ba00dc01b0053015416f401b895e05a4006951704e9003616f8107001a006c07c802900420da4037402980b600a41b28d048037003400082df00aa0d4c36f8afe801b000416f86bf001a0cdc10380550f120d4c17d89dd01c61ab402d835712e5003619a800d00020b7c107835d066e016c0008328801b0b7c00686e90dd6006cc8e87670429006e06c800d0dd200041aa810105be006c0a1916b065e057a00dc2df0002003406c8a410dd61b7c111801b108e0cdc1038177123a042a06cc00d0dd61ba436f82df027a0804093800301be0414aa5812e801b0b7c006823504760b7a006c2df0a560b7c3ba822a8003062400682df323a036409a81ff027a052418687970a760004640418981b204d409e852b05bd036616f87cf01b1057e0ee829881b31ba416f81350286052406c991d0429036616f80d9026b0b7c09a815f0dbe1ba4375826b05ea06241008127020b0404236829705fe096408242ffa3de494422c82ee83130bd409a818905bd0bd60af86eb026a0b7c42380df05e9057e16f813502be08d416f413585be04d411dc141047604ba09ac2df05fe04d43a5822b05bd04d616f82ff025a04d4c8e86e904290bfe17f86eb0ece053217fc30d05be1e5c02a42f5829a04e429782de85e31f3c52042ef9906016c11241c38386016c19f42ed880e04ba129c38904a50b7616e805b19d10ba69ee812e847308e4aa342e1893e04ba16ac30d0e41082689798412276450489e86410d9e04320a5c14b118605f2064c0c904110ae60c78278850312b40974279832a14c2055c2e5015611ec09795d705ad057634b815c842f0aac22842118a3204ba0f5c2f105da0ba424382ee821b17543c682d50cc9019e11080090026019c364410b85c2016c62040e380de0fec071874f2852516417282ff04220d7408640e387f601bc07180f9ab4604ba071c3fb00de579407182f5050209e407c812e81c70fec03795e52b56044c14580e305ae142c2ad810a81c7) (q (ReplayFast.packedGroup 6 0x1140519142818b446c8988155023244e2051c02f24ca093c943409d8ca2025604a824b049e491204ac02f326a495a022c04500c300bc4d6402982d206940144045801a0c34c58879701c600fe957878d256500be00692c5005e003401f814b04ce0c048718254807f169c006402f801a1824967983e801b00bc0068045248200fc0068461005e011492089a3001a00bc022924104ae0952022c2510492493201fc00d08c2268c12b800d057606041a481b6801b0c0401f800d000617b402280c90ec623540a54045854a0272006c03f06020034022828d0c1a64c4540825505464b3c0a54045801a00fc180804500c20a8c4d1825480c30114006803f06020adc030830d25920c9c0c081b723660d2410e929325324a5494b86fd0f1a04542d44045801a00fc180802f008a0adc118814a808b0a8c186820904b64a94954928b021a49c2006c03f005e0b0416180c90bba0a4c1fd80a3001a01140ff80dc807f00bc180803f061a025406a8251018a4982086c34f0c82043206ad2a5018b1e343cb80e2807f00fc1868095000617b418588d50fa20a940628251233649c4945809b069e2862062d2592322495437e81570136073c1a782f7108a20f43ee884f2ede0b2c1b54095a4c60944954403f807e096c282403fa4be093c89d402fa4fe09145ac9257049a49141869285007e032493380950006465418583010136486c93c973902ae00bc0e791d3108a1f743e480c502d6108426289fb01a902561269245007e499c064830d250a173c94086410f1a0c0493c97390dfa04340b1861f11cd00fe186803f147e4c0c14991950602060494292810f1a038cad9821f20de41c493c834924f609843ce80950efa195c009829103aa066c13c4261a50a1e3407185770aea5a6c93e84310061091612b9279048a0c9c15a927a848b095c9648e7725ca11840a59283048a000c981830d25020a34b9c92850c7e043212bc32306024b242304245848a0984c8e82ed027201bc13a4229861a000c114409d813a49dc1a7818084ab4d2c0c0409d836e49a493c8181269629b48f980c921be02743068609251e4a2c35087a1064e25320dbc1b7046308c4c1241b78302095412b928b036e268c9444257a58a095608092792266052c12a9303248d06de1b9934b00aa0d24080825705420a749469247036e096489941b7a0ea41cc03091b7251e4b3c964947d0c2209c4360800b07f600043ea81b70115095e1b9934b11720d2493c907520e60dcc9a5832d06560404322825b04ae44cc923806128fa06dc01f9303304a022c0a7815085774a4c924825724f50ad61a48180856306941fd429b83c6005c0974299882a041a11ec21104790a5e43c94f114010a5603c83fa851f07c43cb41b383661402143c09103a211ba119c23304290a0611983fa84ff02d40fb88bc84f7007c068821284df1a0c1fd40ed81da09e2135c1410a0106e60378089037109a6048846e847b02dc2cd423b825e556c04b4107812211aa045c107011503f608380fc8473041c5524235820e0baa090c1070241082e083820a82fb041c171415582aa05f20a6c14d02f905460a8817c83b307640be41d183a205f2042c08502f908ce140817c811302240be40d181a205f20ffc4a702f907de252817c827f04fc0be4125824a05f2093c12702f904c6098817c8287050c0be4145828a05f20e3c1ff02f903c6078817c81e703cc0be40f581ea05f2076c0ed02f9031e063817c819b03340be4137826e05f2095c1f702f900de095817c800300040be401b803600da01ac1f10069030e2b480c282670a1c0994153838e054a064c0c9321108ae0f88238844709ec18a40d7803e035a110c01f1135040e00f81028433007c39f421383e21bfa102c01f109508060f5879683e707c4aa74055803e01520f8c01f0d1507ae00f851683cb007c343412f881204ba0f1c401025d0786244812e83bf0fc409741dd87e604ba0ecc4a1025d074624a812e83930fd40974085810a04ba0e1c3ed025d06ce1f4812e83570f9c09741a987ca04ba0d2c62f025d0676313812e83330f04097418b8c5604ba0c4c629025d05de316812e82e70fac097417187f204ba0b4c3ff025d057e1f7812e829f0ff4097414987ee04ba040c081025d021e043812e828f144c097414187be04ba09ec3dd025d04e628f812e826b072416c412d899a0bca091c4d10569047e27f82f8822b0c2402d896a82170d1415d4109803e23ca082c01f0e8103ee00f811e8087010c198825919a102f62408030817704bcc26817c8163132c1dc81bf06c263b407180b1107502de09784ab02f90286254812e8133081c04c93c11f2a279a04cc05b2d0a245a047c01f118101fe24e812e80e70134039407d803e138a011c01f004501d637983fa801b1bcc006403d81f600ae0a7817c8033070c1fd4017802e010400c85ef2a0250e200cc0170f2e27ec0d984d2802f01047878a8300ea0f44020801f0d0e145c4fd9915148e144c1f983e9002e00642cd8037254500664868332802f005c00f851707f609d408095170032088419d835f090200aa00cc2750e6a144c00f8018802f51042898311097a007c28b833705f61f541038101002e01fc1fd861f007a01f40b983e1013224ec4f2808e813301fc4db8099253d00f6080820707f6187c03f85bf0676) (ReplayFast.packedGroup 6 0x106058805b05160104025c03f01c50106055802500b601040b0809a8083025402080a3090a02ac012804b077226a40558a368097016c48b80b9004a597447887f7023e012c012805b0506026404140ab816200c404a805b0156020c0c387f9037e060205ec237265d02c617480248157028c02d8282814700940fd80410d7e040411a8002814302040c9404187f6010401280a13189010601283fb00f2005404a805b0082081c05180ab28de50b40b083b905060a2c04182ef08f2097a055c02500f202ac19080950e1600942b6851100f2005402d82830516020c177818708f202e4206873d32024fb443d880e81571cd410040a3840e025402d8a370506020c0c3958729f21c2c10080e280830fec04a8041004a028c2b680ee8147009400a805b05de01e4141828b122e030c1dc80a1034a0852020c02507f6007428d8079002a03bc05081a50ada028c513955703c601044fd943913821bba051c02501de15b402d870b0506020cac38916812b0cdc04a409d8d7e08d204ac03f040e0cd402d82830a1e047c01280e32bca03dc0c087790e76027408080a3122e1cd49ce817b04020fec30f80e5081e23bc47c837329721ff40e58bc705de025407a8b26814706fc02d80f70e761de42be801f0aca59fc385820107f60394478880327e2056c058828a813b009402d816102ce026e9ce8916812b06fc012805b03ee0304145839905dd01a60c8826a804b016c14280cf04ee009414581812b2e03dc01f808f01c500e619b8206804b009402d8283019e09dc142806908e6120c240847501120fec03782ef012204bc0d281a3117622947d8805b007101a602d8285019e0094141805b0abe16444528fb104ee00e619a80832d260602012c1a100a2009410794af114a3ec4080805b04ee295c070809507f601a4001823501360a2c24092a303a20bbc02881a1004a083ca5788a51f62040402d827714ae038404a83fb00d2000c11a809b05161204abe8373037a157c0c08039062a0d343a789810d321eda04dc05b004a09dc52b80e101a2026c03881d90299026e02d8025030a09da04ac05b004a09dc0de8003057a000401780772f5a069c177960d051501a600f8daa80c301a4030921080d305f414f4061a426107c239806104d20bba030c1ef0c7e01a435f8479012a449482791ff20a20184116824b0356072490087d5243902560b88061a3fe0184906406987f611cc134847f05dd00a61ad802880cb04f4097405980ca03f2019c6f107f500be3728023805e00340be80232c6600bc00f80e306ca0da4c63800d254600041fd80ab0cc2120404892af05920a64b0981270206215a017c00d004658cc0288059005e008c951848709060fec0d280330515016601780232c664a8c00083fb00a21204145803501c6008401fc361030100be01196332546617c071807b07f600340178035017a014201ac27b0a9e07ca017c07b07f6121c23f848505ba0d6420a8213055200d2011c00d005e0fec011803f2112421c95186e90dc6040495792b100b2494c030929d02e2072413988ed06ce5f42030c5d90856059202cc3fb0dd24abc00082a9053a467c93b81170f7a450c0b8929c804700bc1fd8023006600fe02c800c80670fec95592a30d061bbc37c92af000217340808033228646dc932824d24a60aa48cf84510332220c180927725220d3c099403384b2045c92982a9233d008e006802f07f64a8c000803301c607ac45186ef006207ac9578797090611e4217842b06be0b748cf929d0d56270c01197ae806700bc1fd8001254600c424184790066016c142801505dd00ce01783fb30be0b5c00a82e4805f081c030802f1146007c35f92a3006607c4129803f25621b2c943882d05560244080846f06ee23b201fc02f0d7e398ca1a4033805e398c35f8032805f1afc10380e300c200fc0178033a86a098a017c0e3040e018401f86bf0066273cc6c864d005d00ce071820700c200fc00684210cba1afc4168069253a5f6ca1a820525620aac150887724a649dc01985df0c8e026c1dd882b04c901a60b8878311da0402030d2ab0c3e0402017c02f00d24a8a022c6bf286900fe2f085e3007d00be10885a080530d84010400d8202000e0178045019200a40388095001a0184127925524ba046c0aa8003061a498418092630da2043492c400d801a01860c08045005202541809738801b00340148095061600bc127921700c2498437380032322073c0bf4061805e003401480950616485c02292550cba0adc18683010926498c92c925b0baa1e34263834f0dfa1c64a1591d28053011403082b3013a028c1fd800d00522384be982628053018404e802900190186062800300c10316006809d008a060c051830b061a0c0413e80c502d2011406e8182818b10ec2f086030c92014ca6e85ba813b028c1fd802f013a44c4166830b224e0314001911b039e0082062d131005e028c1fd800d013a179c02282b7227a08a436280e3227e0a24a1a40a3808a032401786bf01460354897809d018a000c89e830d060245040869132822b142c02d8c8f190a1cecacd93bc81ab028c01789ad008a032400680d500061b6c34183d101bb01149439277233e4a8c958929d061610b401985610d45035635f8045019249dc957830d06024acc0869290814700340b49142808b)))) (q (q (ReplayFast.packedGroup 6 0x3cc08f402583c201fc01a80d700aa0404043810d088e02bc099843d088a034c06580250292053c0b9815f00324dc2012c06f0202029c46380810386009402f82b901b6011c261816f0f5a054a099c101006a066c03f809d0265067602a807682771afc09d40598d7e0162077c6bf01dd03ae07583fa811f1afc04740198d7e00620c5c18b07f5066e17083fa805f00bc1fd419984660fea03dc07b07f5006e35f801a802b1afc00a40ff81fe0fea081c6bf020504a609483fa832308641fd418d84020fea0c3c1eb07f5039635f80e4830b23241fd41838d7e16f20bfc6bf11c105ee35f82d282e71afc5ae417194e60fea0b5c6bf2889059e35f84be82cb11c41fd41638ce20fea0b0c6bf2fd1057e35f97de82bb1afcaf5415b8dc60fea0acc6ef07f5055e37483fa829f1ca40c481770455052601a807f02660b841fd81490c3e086a0a4c035059e015406b807f0266111c05780d3019601dc210935526c601bc17685d702825b5c0c992d71e3a240c11c413b806a035c1fd82cf01c6111c0934059806a015406b807f0266148c1fd82cf01c6111c05780d3019607840b98059024f4dbc3c6937280b31d9486490c70daa016411c9760814f029c001411fa6d24d6496e861d2dad03ce02a80d70546111c05780cb006a0b8403f8169029e070c1fd8133059e00940c684c326de4da4864878d0c3e14049b98207060e1d1c3a1891f04da028a077c01932a503b60da804281af060402a807701ae013201ac1d9006903ae341808a81c306d410740dd807a0402061c05108f60bba059c04f042d00d601a814a815b01bc0448096814b084404b408b81161142049c3e301e611aa045c04f01d5017e02f818f0115023e103978301dd020e0ce83fa80ef01dc08040798e061cda03bc1df03ba013c021804f02be07740d481df00e30c7c038910708be406a038c7d52fa1017602880830a1636ecc2c404f804200140399872807b083c001400180020fea002c3b903020014108811f00fe00f40388100807b001403c803d0442007419b80b30302013c071835b00f20a0c13b80f700ee0172038c07907f6081c30f89e500e2038a03bc1590122075a038c35b00c7081c071891701fa02b202ec28304ee03740ac80f6809f07dc0e3815c800b00f4002804f0302023c026c02901c5001600281d90045004e00980ec800b0014006803d0241001601e8121053a001401e804d03ba008a026c05d057a01342f9822f03020dcc0808301023e610403b84cf0506263c0614005807a00140908127046901761808254800b00f402e8005014901761548133020100162f9803d03ba05c4188800502920134045806300ba0a6407082370b6a004c038821f044e1ce44cf8987020204841038133032e0af409d861f07f600bc07c8093040647d2070c21f05561a0c33b83fb0376235c18d403d843e00f404081710112077411b82e901c20abc154870d068601bc1888005031a06cc39c810100e2089c103887f0df20fec167815a81c300f40b881dd02ae17cc026806f0622001410f80e1124e114c4c3841708320094634818d05fa06cc029860b0ddd038601e8089046e0ba4038806f0622001411380e1031e06cc1a1873902020fec167820710fe056e30f813b84ba20a43b040e182ae00f4080808903ba08dc174830d06860384155899f0f3a04ea070c23900050196c2c8050807b055c2f9806f02b601e413f83fb02020b3c01e80e100fe0194097834309f604041fd82070c3e087c1868161289e0e3c02980e3082e114c15493630f1a4d9a070c079062200140fc8343035e1fb201ec15b02ae01bc01e84430b3100f60ad8181066a153c3b7823703f201fc4cf82130556038c01e835b01c2245c06780832d2658c440680f710f20074c41820682b70c3411b83b9051e056c10d4161861a1c220adc0e303020c741ad93f3122d055e2bb814b81c604f6014818082770fec0718101040e187c0288487273257ac11f41338242000a093c2e10045047e186830b29b104761078022823301bc108820e821b0b2c01040d180960342085c3250c0902ce1fd804b129a035411a9352802b00540594103802a05fa07ec01506d903e600a840a81df005408540e5802a1c3a06ec0150681035600a8316819f005443340c9802a31e2062c0151701030e00a8b8c8173005464740b1802a30d2051c1810f720d2c1a4932c8143473408b9164809700540254027803e009a04dc1210045021e0ec82e10469008600a802080970b44010403f816a28b2012c0870141005600a809b007e0094105800c804b012c1a182070202009407c83fb0c3e026c167801504221604ace81af26d2431cbbd405b8fca237408e95d90db1005600a805b0161009e14f82a9004d016e012805b00f20a2a00ac03f00b609dc0518025002a02c611a809a81470af404d81f505dd026e01280b7121a009404d80b5016228dc103803f00b609dc14180b9014606b407140b9804a026c05a80b100b60a0c01f8277040e03dc5848180816302c401280b7013602d401f805b003a545c071827705060a2c48b80f702760cdc18740ab8422024411d40a3807e016c3be950d04ee009451b972f0e1654b204dc04b004a02662b8823c808300541fd403f804a010405b8041004a071c01f88a301c502560e3859b0a8203d423584fd0d11) (q (ReplayFast.packedGroup 6 0x4f4071803302a9007e09e801d01c600d4a8b8091014a007c01b8059050d00d600e81d3041e0244056403391460042017c061001100b6004802980624a8a013c7a101aa63f2009c0f5002615440608c6d0129004e06080f510ea0252005c00b031e004a00fc09101b2007a00ec0010041003606c8068800300741a18001001a038a000c029003a00040fd8074800300b4080802f0052081c01d983710be21e4025870b2e5e00040c0400d8202081c020801d005200ec006802f306e217c430887911ba012c013870b0e2600d4c6a8032805b0d0c00e4025804a05dc0c4802c808f084406c8072803b060408080550052011c00e851b02460d6c07185710e5256bc3cc81e50efe01f408281890ed9015608083790ef200ec1d0885b10be52e4a7887a509ce136caba80c4808f081c01d9783040e00bc014983710be21e4038804b026a1c2c1ad972f01c500be1038101008200ec017806d26d100bec398029008e0dcc05480d4805300ec028802f0202015410380410051015603a81210eaa086a014c05506e65efc45588dd115221e4285805f00521d843ad865d0d321ce439d870b0f6e1e5c02e4075820201b4001407381220012000c08f000101c614b8000803300640004005800a0a6a036c09d000101ae0028072802f001400b4069800a02aa00dc00500360002033c0c3000101960008005021d018e081800080c3109c000405f85b6000202ec00501ca000202dc183000101660bf800080af05ec000405590420002029c16b000101160228000809b059c000404bb0320002023c1610001010e0af80008083187c000403b85a2000201cc2cd000100d632f800080670014762403189020002017c487000100a636b8000804f1b6400040259cc61c740c480fa801b0004242800880030084000812900a1000600280270b120094103807b01c600040068031039a02e2013c0c9007200960028001004a00c424197cd0301009605c800d804e0014018800d00025adc4588865066a009401080010202088cc1b4027804a0142006c029040e009c0068025000204845514029804a008403d9872804f1d5413a402580420094c39400d83020014000800d008203e48d7904d004a038c3b9835b051609dc08982250ace076a012c18715fd00360008239001a00bc1a9804c801b000411c800c802b0ed400a81ed004715440494015876a09e2000c2810002008a008c08901b9002600280308003060402a80210012040401980010a6e0d6c09b819101c5002600a800100120a040124009802a1824121806d00120904a0f813f004e0c441588011097a051c3ea4011800a081c00a86152ab602b4107819f01aa004408a8050804f001409f80150c12090c0368009259e2434aad80a4804b1824a0f92cf005500560008027002a04dc0c8804c802b009c00a85c1000200941d74011800a0042013c04f033205140008025013d0056000808d0042009c00a80010052058c159804f033100a600085b900520ebc019c35b061a06340714029830e61f2013c015000204dc01282b6802b00040c28015028a009c32a80530052038c0c38170804f00540a2800100ea00960c3804c802b000400a8025000200ca012d40b01be00ac03b8198802b000435d8b3d018e0a040154011851603dc0088050800f010c73b91b3064e019a002c025002a001401380eb006a02cc003803b00de0404023804b236e46cc03680708097009400a8005004e03ac059800701d900d6002802704de00940038158804f009401a805900ae009a00ac025000e0054002804b04de027a025c015004a012c02c936080970014068401585d200d4025800500ae0a7c15682a9000e00940ac8101002a010c074993101450056012801480af027401a404b8242011e0128022800b05b400280e2800f001c01dc025006a0ba404d4007804a001c00ac1b50045001e30a80050686081c00380150076011c385875b11f2533414a806501c5011e01a806f002a062c0418295008e161c1a1800501c6009411f81170222046c011869d0362536405f812702b6012c0be829f03ce196c030831303d2199c0b2810b00d100ee0808025006a09bc0ab80ff05824d843bb80a0800f0054080800501c600d4003805704de055c6b3400780de00540c5808320360a54023818f0b0e0d0c012803b012e05040038157061a03fa003c18b004a11444f480070ae64e52003c005006a1c1439b8c69061a1724386817d000d00ee002823700f24ff200ac101004a00d41678081002a0cf402c90fd26c243ec8b8804b00d600ea00ac08100be00d408082cf000a1854012820700de01fc0d8805d019e02f403180fd0772606404b88f70122089400a80e700b50176103805f000a038c30a833500b901fe01a802500fd020601a8025036a01fe45e85f700a1017e002987280b300d424382e900a1011e01280470069012e0128035083e05f405940478472008a013c04b26c10016012857703e20014013820d08a5007e10881e2800b00141868108800b007c01281f10116032c2bb81c50f3a001425a4025833600d406b8101010e04340998447088a067401280e3008e05a402c8127272a0572023c0350202021c086802503c203bc2c2813300de067402382ed09fa13ec27a864509620c3409d4047806a01540808087021a0094071819d0842) (ReplayFast.packedGroup 4 0x162ad8008800700c400440018042000409e8007020e038c1a88305027a00840048007020e150400180bb000a0034071820d03fa0a9c0c0805526fd003609e802101c600ac00b8101007200d2001c0030161001e00180f50161001600280f50262004400180652545001609e802103fa0404071800d028602440078287020e15440098215000a013c0038118802701248ea805318dd0036004801100520032008c003002602c2006c00d029a000c1ba835f010a0052006c13d01c6000c016800d01320dd2006c02103fa03340638013032a0d7c0c98023032d000e0e9800d00061d5410d811c801f04f40718091027200143aa8287020e016c2a0800f0049000e09e800d0122038c0e982070022046400180048023006c95140038122000c00e81430262013401b400d827a007a001c021027a007400881fd01c6033401980030ae20844023823d026e0494006804900ad000e09e8033012204040718011003a074c01e806f015a000c00285e5024a00de0228286806704f408080e303a6545c1a1803c803f08444f280e28023002400e81d3003e00ec025810100c602440088033023204bc2d3803700ab00c4028404b82a20384015403b827a0dec0714037a5aa457c1259306806b34b4004401f827a007c03580e2803f00740e9801f0067))) (q (ReplayFast.packedGroup 2 0x3140038005029600742b8803e800b02c400e800100ce0224037812b031e0cd478e81b9043604040ba80410df60034005835f025a0014123400b8256002c0c9400d811205040789724800307440004007801a031410d8051066a007400380c8801b052c00e8571047a02d4062400982f20082003c1c10041) (q (ReplayFast.packedGroup 1 0xbc45294b90006006401380b88007052c0038003040e1df40808043008209d4a3f820f2555000e0a5960106e60014031805100060022003c1a1000b) (ReplayFast.packedGroup 0 0x140a5800100062792002c001003a02da001c21100030074000818100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36171 : (runProg 6 (evenMask 217) (s36171,get4 s36171 0) p36171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z5972,(R u1 Z4 1)⟩,⟨Z813,(R (R Z4384 u23 23) u87 87),(R (R Z7094 u64 64) u128 128),Z813⟩,⟨Z1884,(R Z5011 u93 93),Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R Z5401 u84 84),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,Z3680,(R Z6284 u16 16),Z176⟩,⟨Z1102,Z4626,(R Z7339 u16 16),Z1102⟩,⟨Z2063,(R (R (R Z5107 u23 23) u78 78) u87 87),Z2063,Z2063⟩,⟨Z2775,(R (R Z5524 u23 23) u87 87),Z2775,Z2775⟩⟩,⟨⟨(R Z350 u87 87),Z3870,Z6676,(R Z350 u87 87)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z4796 u84 84),Z7494,(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2241 107),(R Z5190 u78 78),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2911 49),(R Z5658 u93 93),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4160 u78 78),(R (R Z6900 u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1584,(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z7726 u64 64) u128 128),Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5284 u36 36),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R Z5753 u36 36),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z6038 u16 16),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4474,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,Z5045,Z1943,Z1943⟩,⟨Z2650,(R (R Z5423 u23 23) u87 87),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R (R Z6348 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1125,Z4704,(R Z7384 u16 16),Z1125⟩,⟨Z2088,(R Z5136 u78 78),Z2088,Z2088⟩,⟨(R Z2809 u23 23),(R (R (R Z5540 u23 23) u87 87) u93 93),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z379 u16 16),Z3990,(R Z6732 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1387 92),(R (R Z4820 u23 23) u87 87),Z7574,(R u92 Z1387 92)⟩,⟨(R u107 Z2277 107),(R Z5213 u36 36),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R Z5678 u36 36),Z2978,Z2978⟩⟩,⟨⟨Z565,(R (R Z4200 u23 23) u87 87),Z6933,Z565⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z4932,(R (R Z7841 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2486 u128 128),(R (R (R Z5328 u23 23) u84 84) u87 87),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3211,Z5779,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,Z6114,(R u65 Z65 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4538 u93 93),(R Z7293 u16 16),(R (R Z984 u84 84) u87 87)⟩,⟨Z1981,(R Z5066 u78 78),Z1981,Z1981⟩,⟨(R u49 Z2688 49),Z5453,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z269,Z3799,Z6482,Z269⟩,⟨Z1213,Z4748,Z7411,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5152 u78 78),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R (R (R Z5558 u23 23) u36 36) u87 87),Z2841,Z2841⟩⟩,⟨⟨Z395,Z4056,(R Z6777 u16 16),Z395⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z4855 u93 93),(R (R Z7626 u64 64) u128 128),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u109 Z2315 109),(R (R Z5233 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3028 107),(R Z5711 u93 93),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4260 u23 23) u84 84) u87 87),Z6974,(R u45 Z631 45)⟩,⟨Z1769,(R Z4955 u93 93),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z5360 u84 84),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z5813 u36 36),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z6206,(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),Z4570,(R Z7316 u16 16),(R Z1063 u23 23)⟩,⟨Z2018,(R (R Z5085 u78 78) u84 84),Z2018,Z2018⟩,⟨Z2749,Z5485,Z2749,Z2749⟩⟩,⟨⟨Z300,Z3831,Z6618,Z300⟩,⟨Z1247,(R Z4767 u78 78),Z7438,Z1247⟩,⟨(R u43 Z2221 43),(R Z5169 u78 78),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,(R (R Z5575 u23 23) u87 87),Z2872,Z2872⟩⟩,⟨⟨Z459,(R (R Z4125 u78 78) u84 84),Z6824,Z459⟩,⟨(R u30 Z1529 30),(R Z4873 u36 36),(R (R Z7677 u64 64) u128 128),(R u30 Z1529 30)⟩,⟨(R u45 Z2334 45),(R Z5265 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z5732 u93 93),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z752,(R Z4326 u93 93),(R (R Z7026 u64 64) u128 128),Z752⟩,⟨(R u107 Z1827 107),(R (R Z4977 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z5376 u84 84),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,Z5860,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z5998,(R u65 Z19 65)⟩,⟨Z823,(R (R Z4400 u23 23) u87 87),(R (R Z7127 u64 64) u128 128),Z823⟩,⟨Z1888,Z5016,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z5409 u84 84),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z3707,(R (R (R Z6292 u16 16) u64 64) u128 128),Z185⟩,⟨(R u30 Z1106 30),Z4645,(R Z7345 u16 16),(R u30 Z1106 30)⟩,⟨Z2076,(R (R (R Z5111 u23 23) u78 78) u87 87),Z2076,Z2076⟩,⟨Z2779,(R (R Z5528 u23 23) u87 87),Z2779,Z2779⟩⟩,⟨⟨Z354,Z3878,(R (R Z6688 u64 64) u128 128),Z354⟩,⟨(R u90 Z1343 90),Z4801,Z7507,(R u90 Z1343 90)⟩,⟨(R u43 Z2246 43),(R Z5196 u84 84),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,(R Z5662 u93 93),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z525 43),(R Z4170 u78 78),Z6911,(R u43 Z525 43)⟩,⟨Z1604,(R (R Z4912 u36 36) u78 78),(R (R Z7816 u64 64) u128 128),Z1604⟩,⟨Z2435,Z5298,Z2435,Z2435⟩,⟨Z3158,(R Z5757 u36 36),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,Z6070,(R u1 Z37 1)⟩,⟨(R Z904 u26 26),Z4496,(R (R Z7226 u64 64) u128 128),(R Z904 u26 26)⟩,⟨Z1953,Z5052,Z1953,Z1953⟩,⟨Z2662,(R (R Z5427 u23 23) u87 87),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z6374,(R u65 Z232 65)⟩,⟨Z1133,Z4720,(R Z7390 u16 16),Z1133⟩,⟨Z2092,(R (R Z5140 u78 78) u93 93),Z2092,Z2092⟩,⟨Z2818,(R (R Z5544 u23 23) u87 87),Z2818,Z2818⟩⟩,⟨⟨Z383,(R (R Z3996 u23 23) u87 87),(R (R Z6763 u64 64) u128 128),Z383⟩,⟨(R u92 Z1392 92),(R (R Z4824 u23 23) u87 87),Z7583,(R u92 Z1392 92)⟩,⟨(R u45 Z2300 45),Z5218,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2985 90),Z5691,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z589 u28 28),Z4216,Z6944,(R Z589 u28 28)⟩,⟨(R u92 Z1668 92),Z4936,(R (R Z7847 u64 64) u128 128),(R u92 Z1668 92)⟩,⟨(R u49 Z2499 49),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3236 u64 64),Z5785,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z6154,(R u65 Z69 65)⟩,⟨Z990,(R Z4544 u93 93),(R Z7299 u16 16),Z990⟩,⟨Z1988,(R Z5070 u78 78),Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R Z5459 u93 93),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z3813,(R (R Z6492 u64 64) u128 128),Z277⟩,⟨Z1217,(R (R Z4752 u78 78) u84 84),Z7418,Z1217⟩,⟨Z2176,(R Z5156 u78 78),Z2176,Z2176⟩,⟨Z2847,(R (R Z5563 u23 23) u87 87),Z2847,Z2847⟩⟩,⟨⟨Z399,Z4076,Z6781,Z399⟩,⟨(R u30 Z1467 30),(R Z4859 u36 36),Z7637,(R u30 Z1467 30)⟩,⟨(R u109 Z2322 109),(R Z5249 u36 36),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z5715 u93 93),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4272 u84 84) u93 93),Z6978,(R u109 Z659 109)⟩,⟨Z1774,Z4961,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R (R Z5364 u36 36) u84 84) u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,Z5833,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z6222,(R u65 Z127 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4578,(R Z7321 u16 16),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2043,(R Z5090 u78 78),Z2043,Z2043⟩,⟨Z2758,Z5494,Z2758,Z2758⟩⟩,⟨⟨(R Z321 u23 23),Z3847,Z6634,(R Z321 u23 23)⟩,⟨(R Z1251 u87 87),(R Z4773 u93 93),Z7464,(R Z1251 u87 87)⟩,⟨(R u43 Z2225 43),(R Z5173 u78 78),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R (R Z5579 u23 23) u87 87),Z2879,Z2879⟩⟩,⟨⟨Z477,(R (R (R Z4134 u23 23) u78 78) u87 87),Z6858,Z477⟩,⟨(R u30 Z1539 30),Z4886,(R (R Z7681 u64 64) u128 128),(R u30 Z1539 30)⟩,⟨(R u45 Z2338 45),Z5269,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u92 Z3093 92),(R Z5739 u93 93),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z758,Z4350,(R (R Z7035 u64 64) u128 128),Z758⟩,⟨Z1867,(R Z4993 u36 36),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z5381 u84 84),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,Z5867,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z6010,(R u65 Z23 65)⟩,⟨(R Z827 u78 78),(R (R Z4408 u23 23) u87 87),(R (R Z7169 u64 64) u128 128),(R Z827 u78 78)⟩,⟨(R u45 Z1905 45),(R Z5024 u36 36),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2617 113),(R Z5413 u84 84),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3713,Z6320,(R Z191 u84 84)⟩,⟨(R u30 Z1110 30),Z4680,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u30 Z1110 30)⟩,⟨Z2080,(R (R Z5127 u78 78) u93 93),Z2080,Z2080⟩,⟨Z2783,(R (R (R Z5532 u23 23) u87 87) u93 93),Z2783,Z2783⟩⟩,⟨⟨Z360,Z3883,Z6702,Z360⟩,⟨(R u90 Z1353 90),Z4810,Z7541,(R u90 Z1353 90)⟩,⟨(R u107 Z2269 107),(R Z5202 u84 84),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2957,Z5667,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z547 107),(R Z4178 u78 78),(R Z6918 u16 16),(R u107 Z547 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z4918 u78 78),(R (R Z7829 u64 64) u128 128),(R (R Z1619 u87 87) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5302,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3189,Z5764,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,Z6082,(R u1 Z41 1)⟩,⟨(R Z908 u26 26),Z4508,(R (R Z7271 u64 64) u128 128),(R Z908 u26 26)⟩,⟨Z1962,Z5056,Z1962,Z1962⟩,⟨Z2675,(R Z5443 u93 93),Z2675,Z2675⟩⟩,⟨⟨Z247,Z3764,(R (R Z6398 u64 64) u128 128),Z247⟩,⟨(R Z1142 u94 94),(R Z4735 u84 84),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z1142 u94 94)⟩,⟨Z2096,(R (R Z5144 u78 78) u93 93),Z2096,Z2096⟩,⟨Z2830,(R (R Z5548 u23 23) u87 87),Z2830,Z2830⟩⟩,⟨⟨Z387,Z4012,(R Z6767 u16 16),Z387⟩,⟨Z1412,Z4844,Z7607,Z1412⟩,⟨(R u45 Z2307 45),(R (R Z5223 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2989,Z5701,Z2989,Z2989⟩⟩,⟨⟨(R u92 Z603 92),Z4232,Z6954,(R u92 Z603 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z4943 u36 36) u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),(R Z5789 u36 36),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R (R Z6168 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z996,(R Z4550 u93 93),(R Z7304 u16 16),Z996⟩,⟨Z1992,(R (R Z5076 u78 78) u84 84),Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R Z5473 u36 36),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z289,Z3822,Z6514,Z289⟩,⟨Z1221,(R Z4758 u78 78),Z7426,Z1221⟩,⟨Z2203,(R (R Z5160 u36 36) u78 78),Z2203,Z2203⟩,⟨Z2856,(R (R Z5567 u23 23) u87 87),Z2856,Z2856⟩⟩,⟨⟨Z403,Z4100,Z6794,Z403⟩,⟨(R u30 Z1472 30),Z4864,Z7663,(R u30 Z1472 30)⟩,⟨(R u109 Z2326 109),Z5255,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),(R (R Z5721 u36 36) u93 93),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4292 u84 84),Z6988,(R Z693 u16 16)⟩,⟨Z1780,(R (R Z4967 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R (R Z5368 u84 84) u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,Z5840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z6248 u16 16),Z141⟩,⟨(R (R Z1094 u87 87) u93 93),Z4588,(R Z7327 u16 16),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2048,(R Z5096 u78 78),Z2048,Z2048⟩,⟨Z2764,Z5502,Z2764,Z2764⟩⟩,⟨⟨Z331,Z3859,(R (R Z6650 u64 64) u128 128),Z331⟩,⟨(R Z1275 u26 26),Z4783,(R (R Z7478 u64 64) u128 128),(R Z1275 u26 26)⟩,⟨(R u107 Z2229 107),(R Z5181 u78 78),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u128 128),(R (R Z5583 u23 23) u87 87),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z489,(R Z4144 u78 78),(R (R Z6873 u64 64) u128 128),Z489⟩,⟨(R u30 (R Z1545 u26 26) 30),Z4898,(R (R Z7686 u64 64) u128 128),(R u30 (R Z1545 u26 26) 30)⟩,⟨(R u109 Z2358 109),Z5273,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3108 45),(R Z5744 u93 93),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,Z4368,(R Z7056 u16 16),Z774⟩,⟨Z1875,Z5001,Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R (R Z5385 u36 36) u84 84),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,Z5872,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z6022,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4416 u23 23) u87 87),(R Z7175 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),Z5031,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2637,(R (R Z5419 u23 23) u87 87),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z195 1),Z3719,Z6332,(R u1 Z195 1)⟩,⟨Z1114,Z4692,(R Z7375 u16 16),Z1114⟩,⟨Z2084,(R Z5132 u78 78),Z2084,Z2084⟩,⟨Z2787,(R (R (R Z5536 u23 23) u87 87) u93 93),Z2787,Z2787⟩⟩,⟨⟨Z369,Z3976,Z6713,Z369⟩,⟨Z1374,(R (R (R Z4815 u23 23) u87 87) u93 93),(R (R Z7560 u64 64) u128 128),Z1374⟩,⟨(R u107 Z2273 107),(R Z5207 u84 84),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2971 u26 26),Z5671,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4184 u78 78),(R Z6926 u16 16),(R u107 Z556 107)⟩,⟨(R Z1623 u87 87),(R (R Z4923 u23 23) u87 87),(R (R Z7836 u64 64) u128 128),(R Z1623 u87 87)⟩,⟨(R Z2482 u128 128),Z5309,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3207 u94 94) u128 128),Z5774,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R (R Z6098 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z936,(R Z4532 u93 93),(R (R Z7282 u64 64) u128 128),Z936⟩,⟨Z1967,(R (R Z5062 u78 78) u93 93),Z1967,Z1967⟩,⟨(R Z2679 u84 84),Z5449,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z262,Z3771,Z6466,Z262⟩,⟨(R Z1146 u94 94),(R Z4740 u93 93),Z7405,(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5148 u36 36) u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2837 u87 87),(R (R (R Z5554 u23 23) u36 36) u87 87),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z391,Z4041,(R Z6773 u16 16),Z391⟩,⟨(R u92 Z1445 92),(R Z4849 u93 93),(R (R Z7617 u64 64) u128 128),(R u92 Z1445 92)⟩,⟨(R u45 Z2311 45),(R (R Z5229 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z5707,Z2999,Z2999⟩⟩,⟨⟨Z613,Z4252,Z6963,Z613⟩,⟨Z1731,(R Z4950 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R Z5352 u84 84) u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R Z5803 u36 36),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z6186,(R u1 Z101 1)⟩,⟨Z1005,Z4558,(R Z7309 u16 16),Z1005⟩,⟨Z2006,(R (R Z5080 u78 78) u84 84),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z5478 u36 36),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,Z3827,(R (R Z6530 u64 64) u128 128),Z296⟩,⟨(R Z1226 u23 23),(R Z4763 u78 78),Z7430,(R Z1226 u23 23)⟩,⟨(R u43 Z2212 43),(R (R Z5164 u36 36) u78 78),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z5571 u23 23) u87 87),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z423 1),Z4116,Z6806,(R u1 Z423 1)⟩,⟨(R u30 Z1522 30),(R Z4868 u36 36),(R (R Z7672 u64 64) u128 128),(R u30 Z1522 30)⟩,⟨(R u45 Z2330 45),(R (R Z5259 u36 36) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),(R Z5727 u93 93),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4308 u84 84),Z7018,(R Z748 u16 16)⟩,⟨(R Z1807 u36 36),(R (R Z4973 u23 23) u87 87),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u49 Z2529 49),(R (R Z5372 u84 84) u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,Z5852,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3672,(R Z6266 u16 16),(R Z164 u36 36)⟩,⟨Z1098,(R Z4604 u36 36),(R Z7332 u16 16),Z1098⟩,⟨Z2053,(R (R (R Z5103 u23 23) u78 78) u87 87),Z2053,Z2053⟩,⟨Z2771,Z5506,Z2771,Z2771⟩⟩,⟨⟨Z344,Z3863,Z6666,Z344⟩,⟨(R u90 Z1283 90),(R (R Z4790 u36 36) u84 84),(R (R Z7485 u64 64) u128 128),(R u90 Z1283 90)⟩,⟨(R u107 Z2234 107),(R Z5186 u78 78),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u128 128),(R Z5653 u93 93),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4153 u36 36) u78 78),(R (R Z6883 u64 64) u128 128),(R u90 Z501 90)⟩,⟨Z1576,Z4902,Z7708,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5280 u36 36),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3121 45),(R Z5749 u93 93),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z809,(R (R (R Z4379 u23 23) u87 87) u93 93),Z7069,Z809⟩,⟨Z1879,(R Z5007 u93 93),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R (R Z5389 u36 36) u84 84),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,(R Z5965 u16 16),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z5974,(R u1 Z5 1)⟩,⟨Z820,(R (R (R Z4388 u23 23) u36 36) u87 87),Z7103,Z820⟩,⟨Z1885,(R Z5012 u36 36),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z5403 u84 84),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3682,(R Z6286 u16 16),Z178⟩,⟨(R u30 Z1103 30),Z4628,(R Z7340 u16 16),(R u30 Z1103 30)⟩,⟨Z2064,(R (R (R Z5108 u23 23) u78 78) u87 87),Z2064,Z2064⟩,⟨Z2776,(R (R Z5525 u23 23) u87 87),Z2776,Z2776⟩⟩,⟨⟨(R Z351 u87 87),Z3874,Z6678,(R Z351 u87 87)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z4797 u84 84),Z7496,(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2242,(R Z5191 u78 78),Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z5659 u93 93),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),(R Z6901 u16 16),(R u43 Z519 43)⟩,⟨Z1585,(R Z4909 u78 78),Z7798,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5288,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R Z5754 u36 36),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z6046,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4476,Z7204,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1946,Z5047,Z1946,Z1946⟩,⟨(R Z2651 u36 36),(R (R Z5424 u23 23) u87 87),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z6358,(R u65 Z226 65)⟩,⟨Z1127,Z4708,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1127⟩,⟨Z2089,(R Z5137 u78 78),Z2089,Z2089⟩,⟨(R Z2813 u23 23),(R (R (R Z5541 u23 23) u87 87) u93 93),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z380,Z3992,Z6736,Z380⟩,⟨(R u92 Z1388 92),(R (R Z4821 u23 23) u87 87),Z7576,(R u92 Z1388 92)⟩,⟨(R u107 Z2278 107),Z5214,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2979 90),(R Z5679 u36 36),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4206,Z6934,(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1656 92),Z4933,(R (R Z7842 u64 64) u128 128),(R u92 Z1656 92)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z5329 u23 23) u84 84) u87 87) u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3232 u64 64),Z5781,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,Z6126,(R u65 Z66 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4539 u93 93),(R Z7294 u16 16),(R (R Z985 u84 84) u87 87)⟩,⟨Z1982,(R Z5067 u78 78),Z1982,Z1982⟩,⟨(R u49 Z2692 49),(R (R Z5455 u36 36) u93 93),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z270,Z3800,Z6486,Z270⟩,⟨Z1214,Z4749,Z7412,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5153 u78 78),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R (R Z5559 u23 23) u87 87),Z2843,Z2843⟩⟩,⟨⟨Z396,(R Z4058 u84 84),(R (R (R Z6778 u16 16) u64 64) u128 128),Z396⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z4856 u93 93),(R (R Z7629 u64 64) u128 128),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 Z2316 109),(R (R Z5234 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3031 107),(R Z5712 u93 93),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4268 u84 84),Z6975,(R u45 Z633 45)⟩,⟨Z1770,(R Z4957 u36 36),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z5361 u84 84),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R Z5814 u36 36),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z6210,(R u65 Z118 65)⟩,⟨(R Z1064 u23 23),Z4572,(R Z7318 u16 16),(R Z1064 u23 23)⟩,⟨Z2020,(R (R Z5086 u78 78) u84 84),Z2020,Z2020⟩,⟨Z2750,Z5487,Z2750,Z2750⟩⟩,⟨⟨Z302,Z3842,Z6624,Z302⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z4768 u84 84),Z7440,(R (R Z1248 u84 84) u87 87)⟩,⟨(R u43 Z2222 43),(R Z5170 u78 78),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R (R Z5576 u23 23) u87 87),Z2873,Z2873⟩⟩,⟨⟨Z460,(R (R Z4126 u78 78) u84 84),Z6825,Z460⟩,⟨(R u30 Z1533 30),(R Z4874 u36 36),Z7678,(R u30 Z1533 30)⟩,⟨(R u45 Z2335 45),(R Z5266 u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z5734 u93 93),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z753,(R Z4328 u93 93),(R (R Z7030 u64 64) u128 128),Z753⟩,⟨(R u107 Z1828 107),(R (R Z4978 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z5377 u84 84),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,Z5862,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z6000,(R u65 Z20 65)⟩,⟨(R Z824 u78 78),(R (R Z4401 u23 23) u87 87),(R (R Z7151 u64 64) u128 128),(R Z824 u78 78)⟩,⟨Z1889,Z5017,Z1889,Z1889⟩,⟨(R u113 Z2612 113),(R Z5410 u84 84),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3708,Z6294,(R Z188 u84 84)⟩,⟨Z1107,Z4648,(R Z7348 u16 16),Z1107⟩,⟨Z2077,(R (R (R Z5112 u23 23) u78 78) u87 87),Z2077,Z2077⟩,⟨Z2780,(R (R Z5529 u23 23) u87 87),Z2780,Z2780⟩⟩,⟨⟨Z356,Z3880,Z6690,Z356⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z4802 u93 93),(R (R Z7511 u64 64) u128 128),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2248 43),(R (R Z5197 u84 84) u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R Z5663 u36 36),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z531 43),(R Z4171 u78 78),Z6913,(R u43 Z531 43)⟩,⟨Z1605,(R Z4915 u78 78),Z7818,Z1605⟩,⟨(R Z2456 u64 64),Z5299,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u30 Z3165 30),(R Z5759 u36 36),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z6072,(R u1 Z38 1)⟩,⟨(R Z905 u26 26),Z4500,Z7234,(R Z905 u26 26)⟩,⟨Z1955,Z5053,Z1955,Z1955⟩,⟨Z2666,(R (R Z5428 u23 23) u87 87),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),Z3761,Z6382,(R u65 Z237 65)⟩,⟨Z1134,Z4732,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1134⟩,⟨Z2093,(R (R Z5141 u78 78) u93 93),Z2093,Z2093⟩,⟨Z2819,(R (R Z5545 u23 23) u87 87),Z2819,Z2819⟩⟩,⟨⟨Z384,Z4004,(R Z6764 u16 16),Z384⟩,⟨(R u92 Z1394 92),(R (R Z4825 u23 23) u87 87),Z7584,(R u92 Z1394 92)⟩,⟨(R u45 Z2301 45),Z5219,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,Z5695,Z2986,Z2986⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4218 u36 36),(R (R Z6945 u64 64) u128 128),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (R Z4938 u23 23) u84 84) u87 87),(R (R Z7850 u64 64) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2503 49),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3237,Z5786,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z6162,(R u65 Z70 65)⟩,⟨Z992,(R Z4545 u93 93),(R Z7301 u16 16),Z992⟩,⟨Z1989,(R Z5071 u78 78),Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R Z5460 u93 93),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,Z3814,Z6502,Z283⟩,⟨Z1218,(R (R (R Z4754 u23 23) u78 78) u87 87),Z7419,Z1218⟩,⟨Z2177,(R (R Z5157 u36 36) u78 78),Z2177,Z2177⟩,⟨Z2850,(R (R Z5564 u23 23) u87 87),Z2850,Z2850⟩⟩,⟨⟨Z400,Z4084,Z6788,Z400⟩,⟨(R u30 Z1468 30),Z4860,Z7639,(R u30 Z1468 30)⟩,⟨(R u109 Z2323 109),Z5251,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),(R Z5716 u93 93),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4274 u84 84),Z6980,(R (R Z665 u78 78) u93 93)⟩,⟨Z1775,Z4963,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R Z5365 u84 84) u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,Z5835,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z6226,(R u65 Z128 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4582,(R Z7324 u16 16),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2044,(R (R Z5091 u78 78) u93 93),Z2044,Z2044⟩,⟨Z2759,Z5499,Z2759,Z2759⟩⟩,⟨⟨(R Z323 u23 23),Z3848,Z6638,(R Z323 u23 23)⟩,⟨(R (R Z1252 u84 84) u87 87),Z4780,(R (R Z7467 u64 64) u128 128),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u107 Z2226 107),(R Z5175 u78 78),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R (R Z5580 u23 23) u87 87),Z2882,Z2882⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z6862 u64 64) u128 128),(R Z484 u26 26)⟩,⟨(R u30 (R Z1540 u26 26) 30),Z4894,Z7682,(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u45 Z2339 45),Z5270,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u92 Z3098 92),(R Z5740 u93 93),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z764,Z4352,(R (R Z7036 u64 64) u128 128),Z764⟩,⟨Z1869,Z4997,Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R (R Z5382 u36 36) u84 84),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3401,Z5869,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z6012,(R u65 Z24 65)⟩,⟨Z828,(R (R Z4412 u23 23) u87 87),(R (R Z7171 u64 64) u128 128),Z828⟩,⟨Z1913,(R Z5025 u36 36),Z1913,Z1913⟩,⟨Z2626,(R Z5415 u84 84),Z2626,Z2626⟩⟩,⟨⟨(R Z192 u84 84),Z3715,Z6322,(R Z192 u84 84)⟩,⟨Z1111,Z4684,(R Z7372 u16 16),Z1111⟩,⟨Z2081,(R Z5128 u78 78),Z2081,Z2081⟩,⟨Z2784,(R (R (R (R Z5533 u23 23) u36 36) u87 87) u93 93),Z2784,Z2784⟩⟩,⟨⟨Z363,Z3884,(R (R Z6705 u64 64) u128 128),Z363⟩,⟨(R (R u90 Z1358 90) u94 94),Z4811,Z7547,(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2270 107),(R Z5203 u84 84),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,Z5668,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z548 107),(R Z4180 u78 78),(R Z6919 u16 16),(R u107 Z548 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z4919 u78 78),Z7833,(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5303,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,Z5766,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z6086,(R u1 Z42 1)⟩,⟨(R u90 Z926 90),Z4512,(R (R Z7277 u64 64) u128 128),(R u90 Z926 90)⟩,⟨Z1964,(R (R Z5057 u78 78) u84 84),Z1964,Z1964⟩,⟨(R Z2676 u84 84),(R Z5445 u36 36),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z249,Z3765,(R (R Z6400 u64 64) u128 128),Z249⟩,⟨(R Z1143 u94 94),Z4736,(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1143 u94 94)⟩,⟨Z2098,(R (R Z5145 u78 78) u93 93),Z2098,Z2098⟩,⟨Z2834,(R (R Z5549 u23 23) u87 87),Z2834,Z2834⟩⟩,⟨⟨Z388,(R Z4016 u36 36),(R Z6768 u16 16),Z388⟩,⟨(R u92 (R u90 Z1440 90) 92),Z4846,Z7608,(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z5224 u23 23) u87 87) u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2990 90),Z5703,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u92 Z605 92),Z4240,Z6955,(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z5337 u23 23) u84 84) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),(R Z5792 u36 36),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R Z6170 u16 16),(R u1 Z91 1)⟩,⟨Z999,(R Z4552 u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128),Z999⟩,⟨Z1993,(R (R (R Z5077 u78 78) u84 84) u93 93),Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R Z5474 u36 36),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3823,Z6518,Z292⟩,⟨(R Z1222 u23 23),(R (R Z4759 u36 36) u78 78),Z7427,(R Z1222 u23 23)⟩,⟨Z2204,(R (R Z5161 u36 36) u78 78),Z2204,Z2204⟩,⟨Z2859,(R (R Z5568 u23 23) u87 87),Z2859,Z2859⟩⟩,⟨⟨Z404,Z4104,Z6795,Z404⟩,⟨(R u30 Z1473 30),Z4865,(R (R Z7666 u64 64) u128 128),(R u30 Z1473 30)⟩,⟨(R u109 Z2327 109),Z5256,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3047,(R (R Z5722 u36 36) u93 93),Z3047,Z3047⟩⟩,⟨⟨Z724,(R Z4305 u84 84),Z7011,Z724⟩,⟨Z1781,(R (R (R Z4968 u23 23) u87 87) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R (R Z5369 u84 84) u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,Z5848,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R Z6250 u16 16),Z146⟩,⟨Z1095,(R Z4592 u36 36),(R Z7328 u16 16),Z1095⟩,⟨Z2049,(R Z5097 u78 78),Z2049,Z2049⟩,⟨Z2768,Z5503,Z2768,Z2768⟩⟩,⟨⟨Z333,Z3860,Z6654,Z333⟩,⟨(R Z1276 u26 26),(R (R (R Z4785 u23 23) u84 84) u87 87),Z7479,(R Z1276 u26 26)⟩,⟨(R u107 Z2230 107),(R Z5183 u78 78),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R (R Z5584 u23 23) u87 87),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4146 u78 78) u93 93),Z6874,(R u90 Z495 90)⟩,⟨Z1572,Z4899,(R (R Z7687 u64 64) u128 128),Z1572⟩,⟨(R u109 Z2360 109),Z5275,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),(R Z5746 u93 93),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z775,(R (R Z4376 u23 23) u87 87),(R Z7057 u16 16),Z775⟩,⟨Z1876,(R (R Z5003 u36 36) u93 93),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R (R Z5386 u36 36) u84 84),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,Z5954,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R (R Z6026 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4420 u23 23) u87 87),(R Z7176 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),Z5032,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2639,(R (R (R Z5420 u23 23) u87 87) u93 93),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z200 1),Z3733,Z6334,(R u1 Z200 1)⟩,⟨(R u30 Z1115 30),Z4694,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u30 Z1115 30)⟩,⟨Z2085,(R Z5133 u78 78),Z2085,Z2085⟩,⟨Z2789,(R (R (R Z5537 u23 23) u87 87) u93 93),Z2789,Z2789⟩⟩,⟨⟨Z372,(R Z3978 u78 78),(R Z6715 u16 16),Z372⟩,⟨(R Z1383 u28 28),(R (R Z4816 u23 23) u87 87),Z7567,(R Z1383 u28 28)⟩,⟨(R u107 Z2274 107),(R (R Z5208 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2972 u26 26),(R Z5675 u36 36),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4186 u78 78),(R Z6927 u16 16),(R u107 Z557 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z4926 u93 93),Z7837,(R (R Z1624 u87 87) u93 93)⟩,⟨Z2483,Z5310,Z2483,Z2483⟩,⟨(R (R Z3208 u94 94) u128 128),Z5775,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,Z6102,(R u65 Z62 65)⟩,⟨(R Z957 u23 23),(R Z4534 u93 93),(R (R Z7286 u64 64) u128 128),(R Z957 u23 23)⟩,⟨Z1969,(R Z5063 u78 78),Z1969,Z1969⟩,⟨(R Z2680 u84 84),Z5450,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z263,Z3773,Z6470,Z263⟩,⟨(R Z1147 u94 94),Z4743,Z7406,(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5149 u78 78),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2838 u87 87),(R (R (R Z5555 u23 23) u36 36) u87 87),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z392,Z4044,(R Z6774 u16 16),Z392⟩,⟨(R u92 Z1446 92),(R (R Z4850 u36 36) u93 93),Z7619,(R u92 Z1446 92)⟩,⟨(R u45 Z2312 45),(R (R Z5230 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),(R (R Z5708 u36 36) u93 93),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,(R (R (R Z4257 u23 23) u84 84) u87 87),Z6967,Z618⟩,⟨(R Z1754 u36 36),(R Z4951 u84 84),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2512 113),(R Z5353 u84 84),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z5806 u36 36),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z6190,(R u1 Z104 1)⟩,⟨Z1008,Z4560,(R Z7313 u16 16),Z1008⟩,⟨Z2008,(R (R Z5082 u78 78) u84 84),Z2008,Z2008⟩,⟨Z2731,(R Z5480 u36 36),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),Z3828,Z6604,(R Z297 u78 78)⟩,⟨Z1241,(R Z4764 u78 78),Z7432,Z1241⟩,⟨(R u43 Z2213 43),(R Z5166 u78 78),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R (R Z5572 u23 23) u87 87),Z2867,Z2867⟩⟩,⟨⟨Z429,Z4120,Z6813,Z429⟩,⟨(R u30 Z1523 30),(R Z4869 u36 36),Z7673,(R u30 Z1523 30)⟩,⟨(R u45 Z2331 45),(R Z5262 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z5728 u93 93),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4314 u23 23) u87 87),(R (R Z7021 u64 64) u128 128),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z4974 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R (R Z5373 u36 36) u84 84),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3376,Z5854,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3674,(R Z6270 u16 16),(R Z165 u36 36)⟩,⟨Z1099,(R Z4608 u36 36),(R Z7335 u16 16),Z1099⟩,⟨Z2057,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z2057,Z2057⟩,⟨Z2772,(R (R (R Z5521 u23 23) u87 87) u93 93),Z2772,Z2772⟩⟩,⟨⟨(R Z347 u87 87),Z3864,(R (R Z6670 u64 64) u128 128),(R Z347 u87 87)⟩,⟨(R u90 Z1284 90),(R Z4791 u84 84),(R (R Z7487 u64 64) u128 128),(R u90 Z1284 90)⟩,⟨(R u107 Z2238 107),(R Z5187 u78 78),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2893,(R (R Z5654 u36 36) u93 93),Z2893,Z2893⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4154 u36 36) u78 78),(R Z6885 u16 16),(R u90 Z505 90)⟩,⟨Z1578,Z4903,(R (R Z7711 u64 64) u128 128),Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5281 u36 36),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3127,(R Z5750 u93 93),Z3127,Z3127⟩⟩,⟨⟨Z810,(R (R (R Z4380 u23 23) u87 87) u93 93),Z7070,Z810⟩,⟨Z1880,(R Z5008 u93 93),Z1880,Z1880⟩,⟨(R u49 Z2578 49),(R Z5394 u84 84),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3436,(R Z5966 u16 16),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z5982,(R u1 Z12 1)⟩,⟨Z821,(R (R Z4392 u23 23) u87 87),Z7112,Z821⟩,⟨Z1886,Z5013,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z5404 u84 84),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z180,Z3684,(R (R (R Z6289 u16 16) u64 64) u128 128),Z180⟩,⟨(R u30 Z1104 30),Z4640,(R Z7341 u16 16),(R u30 Z1104 30)⟩,⟨Z2065,(R (R (R Z5109 u23 23) u78 78) u87 87),Z2065,Z2065⟩,⟨Z2777,(R (R Z5526 u23 23) u87 87),Z2777,Z2777⟩⟩,⟨⟨(R Z352 u87 87),Z3875,Z6682,(R Z352 u87 87)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z4798 u84 84),Z7497,(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2243 43),(R Z5192 u78 78),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),(R Z5660 u93 93),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4168 u78 78),Z6905,(R u43 Z521 43)⟩,⟨Z1588,(R (R Z4910 u78 78) u93 93),(R (R Z7811 u64 64) u128 128),Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5289,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R Z5755 u36 36),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z6054,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4484,Z7207,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1949,Z5048,Z1949,Z1949⟩,⟨Z2659,(R (R Z5425 u23 23) u87 87),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z6370,(R u65 Z227 65)⟩,⟨Z1128,Z4712,(R Z7388 u16 16),Z1128⟩,⟨Z2090,(R (R Z5138 u78 78) u93 93),Z2090,Z2090⟩,⟨Z2815,(R (R (R Z5542 u23 23) u36 36) u87 87),Z2815,Z2815⟩⟩,⟨⟨Z381,(R (R Z3993 u23 23) u87 87),(R (R Z6747 u64 64) u128 128),Z381⟩,⟨(R u92 Z1390 92),(R (R Z4822 u23 23) u87 87),(R (R Z7577 u64 64) u128 128),(R u92 Z1390 92)⟩,⟨(R u45 Z2298 45),Z5215,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,Z5685,Z2983,Z2983⟩⟩,⟨⟨(R Z587 u16 16),Z4208,Z6935,(R Z587 u16 16)⟩,⟨(R u92 Z1657 92),Z4934,Z7843,(R u92 Z1657 92)⟩,⟨(R u49 Z2491 49),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3234 u64 64),Z5782,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,Z6138,(R u65 Z67 65)⟩,⟨(R Z986 u84 84),(R Z4540 u93 93),(R Z7295 u16 16),(R Z986 u84 84)⟩,⟨Z1984,(R Z5068 u78 78),Z1984,Z1984⟩,⟨(R u49 Z2693 49),(R Z5456 u93 93),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z272,Z3810,(R (R Z6489 u64 64) u128 128),Z272⟩,⟨Z1215,Z4750,Z7415,Z1215⟩,⟨Z2155,(R Z5154 u78 78),Z2155,Z2155⟩,⟨Z2844,(R (R Z5560 u23 23) u87 87),Z2844,Z2844⟩⟩,⟨⟨Z397,(R Z4060 u84 84),Z6779,Z397⟩,⟨(R u92 Z1458 92),(R Z4857 u93 93),(R (R Z7631 u64 64) u128 128),(R u92 Z1458 92)⟩,⟨(R u109 Z2317 109),(R Z5247 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),(R Z5713 u93 93),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4269 u84 84) u93 93),Z6976,(R u45 Z634 45)⟩,⟨Z1771,Z4958,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z5362 u84 84),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z5815 u36 36),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z6214,(R u65 Z125 65)⟩,⟨(R Z1065 u23 23),Z4574,(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z1065 u23 23)⟩,⟨Z2021,(R (R Z5087 u78 78) u84 84),Z2021,Z2021⟩,⟨Z2756,Z5491,Z2756,Z2756⟩⟩,⟨⟨Z305,Z3843,(R (R Z6628 u64 64) u128 128),Z305⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z4770 u23 23) u87 87),(R (R Z7443 u64 64) u128 128),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2223 43),(R Z5171 u78 78),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,(R (R Z5577 u23 23) u87 87),Z2876,Z2876⟩⟩,⟨⟨Z463,(R (R Z4127 u78 78) u84 84),(R (R Z6828 u64 64) u128 128),Z463⟩,⟨(R u30 Z1534 30),(R Z4875 u36 36),Z7679,(R u30 Z1534 30)⟩,⟨(R u45 Z2336 45),(R Z5267 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,(R Z5737 u93 93),Z3080,Z3080⟩⟩,⟨⟨Z755,Z4338,Z7032,Z755⟩,⟨Z1864,(R Z4991 u93 93),Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z5378 u84 84),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,Z5864,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z6002,(R u65 Z21 65)⟩,⟨(R Z825 u78 78),(R (R Z4403 u23 23) u87 87),(R (R Z7157 u64 64) u128 128),(R Z825 u78 78)⟩,⟨(R u45 Z1892 45),Z5020,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),(R Z5411 u84 84),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,Z3710,Z6306,Z189⟩,⟨Z1108,Z4650,(R Z7349 u16 16),Z1108⟩,⟨Z2078,(R (R (R Z5113 u23 23) u78 78) u87 87),Z2078,Z2078⟩,⟨Z2781,(R (R Z5530 u23 23) u87 87),Z2781,Z2781⟩⟩,⟨⟨Z357,Z3881,Z6694,Z357⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4808,Z7516,(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2249 43),(R (R Z5199 u36 36) u84 84),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2947,Z5664,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z542 107),(R Z4172 u78 78),(R (R Z6916 u64 64) u128 128),(R u107 Z542 107)⟩,⟨Z1608,(R Z4916 u78 78),Z7819,Z1608⟩,⟨(R Z2457 u16 16),Z5300,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u30 Z3176 30),(R Z5760 u36 36),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z6074,(R u1 Z39 1)⟩,⟨Z906,Z4504,(R (R Z7237 u64 64) u128 128),Z906⟩,⟨Z1956,Z5054,Z1956,Z1956⟩,⟨Z2668,(R (R Z5429 u23 23) u87 87),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z6386,(R u65 Z239 65)⟩,⟨Z1137,(R Z4733 u78 78),(R Z7392 u16 16),Z1137⟩,⟨Z2094,(R (R Z5142 u78 78) u93 93),Z2094,Z2094⟩,⟨Z2821,(R (R Z5546 u23 23) u87 87),Z2821,Z2821⟩⟩,⟨⟨Z385,(R Z4006 u93 93),(R Z6765 u16 16),Z385⟩,⟨(R u92 Z1395 92),(R Z4838 u93 93),(R (R Z7587 u64 64) u128 128),(R u92 Z1395 92)⟩,⟨(R u45 Z2303 45),Z5220,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u90 Z2987 90),Z5696,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4220 u36 36),Z6946,(R (R Z591 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4940 u84 84),(R (R Z7851 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3250,Z5787,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R (R Z6165 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z993,(R Z4546 u93 93),(R Z7302 u16 16),Z993⟩,⟨Z1990,(R Z5072 u78 78),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R Z5461 u93 93),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3816,Z6504,Z285⟩,⟨Z1219,(R Z4756 u78 78),(R (R Z7422 u64 64) u128 128),Z1219⟩,⟨Z2178,(R (R Z5158 u36 36) u78 78),Z2178,Z2178⟩,⟨Z2852,(R (R Z5565 u23 23) u87 87),Z2852,Z2852⟩⟩,⟨⟨Z401,(R Z4088 u36 36),Z6789,Z401⟩,⟨(R u30 Z1470 30),Z4861,(R (R Z7642 u64 64) u128 128),(R u30 Z1470 30)⟩,⟨(R u109 Z2324 109),Z5252,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R (R Z5719 u36 36) u93 93),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4278 u36 36) u84 84),(R (R Z6981 u64 64) u128 128),(R u30 Z677 30)⟩,⟨Z1778,Z4964,Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R (R Z5366 u84 84) u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z5837,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R Z6230 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1091 u87 87),Z4584,(R Z7325 u16 16),(R Z1091 u87 87)⟩,⟨Z2046,(R (R Z5093 u36 36) u78 78),Z2046,Z2046⟩,⟨Z2760,Z5500,Z2760,Z2760⟩⟩,⟨⟨Z328,Z3854,Z6642,Z328⟩,⟨Z1254,Z4781,Z7474,Z1254⟩,⟨(R u107 Z2227 107),(R Z5178 u78 78),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,(R (R Z5581 u23 23) u87 87),Z2885,Z2885⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z6868 u64 64) u128 128),(R Z485 u26 26)⟩,⟨(R u30 (R Z1541 u26 26) 30),Z4895,Z7683,(R u30 (R Z1541 u26 26) 30)⟩,⟨(R u109 Z2356 109),Z5271,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3099 u128 128),(R Z5742 u93 93),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z772,Z4364,(R (R Z7052 u64 64) u128 128),Z772⟩,⟨Z1870,Z4999,Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R (R Z5383 u36 36) u84 84),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3403,Z5870,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z6014,(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R (R Z4414 u23 23) u87 87),(R Z7173 u16 16),(R Z829 u78 78)⟩,⟨(R u109 Z1918 109),(R Z5026 u36 36),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,(R Z5416 u84 84),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u84 84),Z3716,Z6326,(R Z193 u84 84)⟩,⟨(R u30 Z1112 30),Z4686,(R Z7373 u16 16),(R u30 Z1112 30)⟩,⟨Z2082,(R (R Z5129 u36 36) u78 78),Z2082,Z2082⟩,⟨Z2785,(R (R (R Z5534 u23 23) u87 87) u93 93),Z2785,Z2785⟩⟩,⟨⟨Z365,Z3885,(R (R Z6706 u64 64) u128 128),Z365⟩,⟨Z1360,Z4812,Z7552,Z1360⟩,⟨(R u107 Z2271 107),(R Z5205 u84 84),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,Z5669,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R Z4182 u78 78),(R Z6920 u16 16),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),(R Z4920 u78 78),Z7834,(R Z1621 u93 93)⟩,⟨Z2476,Z5306,Z2476,Z2476⟩,⟨(R Z3205 u128 128),Z5768,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,Z6090,(R u1 Z43 1)⟩,⟨(R u90 Z927 90),(R Z4514 u93 93),Z7278,(R u90 Z927 90)⟩,⟨Z1965,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1965,Z1965⟩,⟨(R Z2677 u84 84),Z5446,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z258,Z3767,(R (R Z6446 u64 64) u128 128),Z258⟩,⟨Z1144,(R (R Z4737 u23 23) u87 87),Z7398,Z1144⟩,⟨Z2099,(R (R Z5146 u78 78) u93 93),Z2099,Z2099⟩,⟨(R Z2835 u87 87),(R (R Z5550 u23 23) u87 87),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z389,Z4020,(R Z6771 u16 16),Z389⟩,⟨(R u92 (R u90 Z1442 90) 92),Z4847,Z7610,(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2309 45),(R (R Z5225 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2991 90),Z5705,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u92 Z608 92),Z4246,Z6959,(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4948 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),(R Z5794 u36 36),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,Z6174,(R u1 Z92 1)⟩,⟨Z1001,(R Z4554 u36 36),(R Z7307 u16 16),Z1001⟩,⟨Z1994,(R (R Z5078 u78 78) u84 84),Z1994,Z1994⟩,⟨(R u113 Z2720 113),(R Z5476 u36 36),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3825,Z6522,(R Z294 u78 78)⟩,⟨(R Z1223 u23 23),(R Z4760 u78 78),Z7428,(R Z1223 u23 23)⟩,⟨Z2205,(R (R Z5162 u36 36) u78 78),Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R (R Z5569 u23 23) u87 87),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z405,Z4108,Z6801,Z405⟩,⟨Z1477,Z4866,Z7668,Z1477⟩,⟨(R u109 Z2328 109),Z5257,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R (R Z5723 u36 36) u93 93),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),(R Z4306 u84 84),Z7012,(R Z746 u16 16)⟩,⟨Z1782,(R (R Z4969 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R (R Z5370 u84 84) u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,Z5850,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3670,(R Z6252 u16 16),Z152⟩,⟨Z1096,(R Z4596 u36 36),(R Z7330 u16 16),Z1096⟩,⟨Z2051,(R Z5098 u78 78),Z2051,Z2051⟩,⟨Z2769,Z5504,Z2769,Z2769⟩⟩,⟨⟨Z335,Z3861,Z6658,Z335⟩,⟨(R Z1278 u26 26),(R (R Z4788 u84 84) u93 93),Z7480,(R Z1278 u26 26)⟩,⟨(R u107 Z2232 107),(R Z5184 u78 78),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u128 128),(R (R Z5585 u23 23) u87 87),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4150 u78 78),(R (R Z6877 u64 64) u128 128),(R u90 Z499 90)⟩,⟨Z1573,Z4900,Z7706,Z1573⟩,⟨(R u109 Z2361 109),Z5276,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3117 45),(R Z5747 u93 93),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z776,(R (R (R Z4377 u23 23) u87 87) u93 93),(R Z7060 u16 16),Z776⟩,⟨Z1877,(R Z5004 u93 93),Z1877,Z1877⟩,⟨Z2574,(R (R Z5387 u36 36) u84 84),Z2574,Z2574⟩,⟨Z3432,Z5958,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R (R Z6028 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4470 u93 93),(R Z7177 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),Z5042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2641,(R (R Z5421 u23 23) u87 87),Z2641,Z2641⟩⟩,⟨⟨(R u1 Z206 1),Z3735,Z6342,(R u1 Z206 1)⟩,⟨Z1122,Z4696,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1122⟩,⟨Z2086,(R Z5134 u78 78),Z2086,Z2086⟩,⟨Z2792,(R (R (R Z5538 u23 23) u87 87) u93 93),Z2792,Z2792⟩⟩,⟨⟨(R Z377 u16 16),(R Z3980 u78 78),Z6719,(R Z377 u16 16)⟩,⟨(R Z1384 u28 28),(R (R (R Z4817 u23 23) u36 36) u87 87),Z7572,(R Z1384 u28 28)⟩,⟨(R u107 Z2275 107),Z5210,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2973,(R Z5676 u36 36),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z558 107),(R Z4188 u78 78),(R Z6930 u16 16),(R u107 Z558 107)⟩,⟨Z1625,Z4927,Z7838,Z1625⟩,⟨(R Z2484 u128 128),Z5311,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3209 u94 94),Z5777,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R Z6108 u16 16),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R Z4536 u93 93),(R (R Z7289 u64 64) u128 128),(R Z959 u23 23)⟩,⟨Z1973,(R (R Z5064 u36 36) u78 78),Z1973,Z1973⟩,⟨Z2681,Z5451,Z2681,Z2681⟩⟩,⟨⟨Z267,Z3774,Z6474,Z267⟩,⟨Z1201,Z4746,Z7407,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5150 u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2839 u87 87),(R (R (R Z5556 u23 23) u36 36) u87 87),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z393,Z4048,(R Z6775 u16 16),Z393⟩,⟨(R u92 Z1449 92),(R Z4851 u93 93),(R (R Z7622 u64 64) u128 128),(R u92 Z1449 92)⟩,⟨(R u109 Z2313 109),(R (R Z5231 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),(R Z5709 u93 93),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4258 u23 23) u84 84) u87 87),Z6969,(R u45 Z622 45)⟩,⟨(R Z1755 u36 36),(R (R Z4952 u23 23) u87 87),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2513 113),(R (R Z5354 u36 36) u84 84),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z5808 u36 36),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z6202,(R u65 Z115 65)⟩,⟨(R Z1015 u28 28),Z4562,(R Z7314 u16 16),(R Z1015 u28 28)⟩,⟨Z2015,(R (R Z5083 u78 78) u84 84),Z2015,Z2015⟩,⟨Z2734,Z5483,Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z3829,Z6610,(R Z298 u78 78)⟩,⟨Z1242,(R Z4765 u78 78),(R (R Z7433 u64 64) u128 128),Z1242⟩,⟨(R u43 Z2214 43),(R Z5167 u78 78),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2869,(R (R Z5573 u23 23) u87 87),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z437 65),(R Z4122 u78 78),Z6821,(R u65 Z437 65)⟩,⟨(R u30 Z1527 30),(R Z4870 u36 36),Z7674,(R u30 Z1527 30)⟩,⟨(R u45 Z2332 45),(R Z5263 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z5729 u93 93),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z750,Z4321,Z7022,Z750⟩,⟨(R u107 Z1818 107),(R (R Z4975 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z5374 u84 84),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,Z5858,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z172,Z3675,(R Z6274 u16 16),Z172⟩,⟨(R u30 Z1100 30),(R Z4616 u36 36),(R Z7336 u16 16),(R u30 Z1100 30)⟩,⟨Z2058,(R (R (R Z5105 u23 23) u78 78) u87 87),Z2058,Z2058⟩,⟨Z2773,(R (R Z5522 u23 23) u87 87),Z2773,Z2773⟩⟩,⟨⟨Z348,Z3866,(R (R Z6672 u64 64) u128 128),Z348⟩,⟨(R u90 Z1290 90),(R Z4794 u84 84),Z7489,(R u90 Z1290 90)⟩,⟨(R u107 Z2239 107),(R Z5188 u78 78),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2902 49),(R Z5655 u93 93),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4156 u36 36) u78 78),Z6889,(R Z507 u78 78)⟩,⟨Z1579,(R Z4904 u78 78),Z7718,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5282 u36 36),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),(R Z5751 u93 93),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z811,(R (R Z4382 u23 23) u87 87),Z7078,Z811⟩,⟨Z1881,(R Z5009 u93 93),Z1881,Z1881⟩,⟨(R u49 Z2579 49),(R Z5395 u84 84),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3437,(R Z5967 u16 16),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z5986,(R u1 Z18 1)⟩,⟨Z822,(R (R Z4396 u23 23) u87 87),(R (R Z7117 u64 64) u128 128),Z822⟩,⟨Z1887,Z5015,Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R Z5406 u84 84),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,Z3688,(R (R (R Z6290 u16 16) u64 64) u128 128),Z182⟩,⟨Z1105,Z4644,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1105⟩,⟨Z2069,(R (R (R Z5110 u23 23) u78 78) u87 87),Z2069,Z2069⟩,⟨Z2778,(R (R Z5527 u23 23) u87 87),Z2778,Z2778⟩⟩,⟨⟨Z353,Z3876,(R (R Z6686 u64 64) u128 128),Z353⟩,⟨(R u90 Z1342 90),(R (R Z4799 u23 23) u87 87),Z7506,(R u90 Z1342 90)⟩,⟨(R u43 Z2245 43),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),(R Z5661 u93 93),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4169 u78 78),Z6906,(R u43 Z522 43)⟩,⟨Z1591,(R Z4911 u78 78),(R (R Z7814 u64 64) u128 128),Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5291,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3153 u93 93),(R Z5756 u36 36),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z6058,(R u1 Z36 1)⟩,⟨Z883,Z4492,Z7219,Z883⟩,⟨Z1950,Z5050,Z1950,Z1950⟩,⟨Z2660,(R (R Z5426 u23 23) u87 87),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3759,Z6372,(R u65 Z231 65)⟩,⟨Z1131,Z4716,(R Z7389 u16 16),Z1131⟩,⟨Z2091,(R (R (R Z5139 u36 36) u78 78) u93 93),Z2091,Z2091⟩,⟨Z2816,(R (R Z5543 u23 23) u87 87),Z2816,Z2816⟩⟩,⟨⟨Z382,(R (R Z3995 u23 23) u87 87),(R Z6748 u16 16),Z382⟩,⟨(R u92 Z1391 92),(R (R Z4823 u23 23) u87 87),Z7582,(R u92 Z1391 92)⟩,⟨(R u45 Z2299 45),Z5217,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,Z5686,Z2984,Z2984⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4214,Z6942,(R (R Z588 u16 16) u28 28)⟩,⟨Z1659,Z4935,(R (R Z7845 u64 64) u128 128),Z1659⟩,⟨(R u49 Z2495 49),(R (R (R (R Z5331 u23 23) u36 36) u84 84) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3235 u64 64),Z5784,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,Z6142,(R u65 Z68 65)⟩,⟨(R Z988 u87 87),(R Z4542 u93 93),(R Z7296 u16 16),(R Z988 u87 87)⟩,⟨Z1985,(R Z5069 u78 78),Z1985,Z1985⟩,⟨(R u49 Z2694 49),(R Z5458 u93 93),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z3811,(R (R Z6490 u64 64) u128 128),Z276⟩,⟨Z1216,(R Z4751 u78 78),Z7417,Z1216⟩,⟨Z2175,(R Z5155 u78 78),Z2175,Z2175⟩,⟨Z2846,(R (R Z5561 u23 23) u87 87),Z2846,Z2846⟩⟩,⟨⟨Z398,(R (R Z4068 u23 23) u87 87),Z6780,Z398⟩,⟨(R u92 (R Z1464 u84 84) 92),(R Z4858 u93 93),(R (R Z7632 u64 64) u128 128),(R u92 (R Z1464 u84 84) 92)⟩,⟨(R u109 Z2320 109),Z5248,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3035 107),(R Z5714 u93 93),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4270 u84 84) u93 93),Z6977,(R u109 Z657 109)⟩,⟨Z1772,Z4960,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z5363 u84 84) u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R Z5816 u36 36),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z6218,(R u65 Z126 65)⟩,⟨Z1067,Z4576,(R Z7320 u16 16),Z1067⟩,⟨Z2032,(R (R (R Z5088 u23 23) u78 78) u87 87),Z2032,Z2032⟩,⟨Z2757,Z5493,Z2757,Z2757⟩⟩,⟨⟨Z309,Z3845,Z6630,Z309⟩,⟨(R (R Z1250 u84 84) u87 87),Z4772,Z7463,(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2224 43),(R Z5172 u78 78),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R (R Z5578 u23 23) u87 87),Z2878,Z2878⟩⟩,⟨⟨Z472,(R (R Z4128 u78 78) u84 84),Z6834,Z472⟩,⟨(R u30 Z1535 30),Z4880,Z7680,(R u30 Z1535 30)⟩,⟨(R u45 Z2337 45),(R Z5268 u36 36),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3087 92),(R Z5738 u93 93),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z756,Z4340,(R (R Z7033 u64 64) u128 128),Z756⟩,⟨Z1866,Z4992,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z5380 u84 84),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3397,Z5865,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z6006,(R u65 Z22 65)⟩,⟨(R Z826 u78 78),(R (R Z4404 u23 23) u87 87),(R (R Z7162 u64 64) u128 128),(R Z826 u78 78)⟩,⟨(R u45 Z1898 45),(R Z5023 u36 36),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2616 113),(R Z5412 u84 84),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3712,Z6318,(R Z190 u84 84)⟩,⟨(R u30 Z1109 30),Z4676,(R Z7350 u16 16),(R u30 Z1109 30)⟩,⟨Z2079,(R (R (R Z5114 u23 23) u78 78) u87 87),Z2079,Z2079⟩,⟨Z2782,(R (R Z5531 u23 23) u87 87),Z2782,Z2782⟩⟩,⟨⟨Z359,Z3882,(R (R Z6698 u64 64) u128 128),Z359⟩,⟨(R u92 (R u90 Z1349 90) 92),Z4809,Z7517,(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2252 43),(R Z5200 u84 84),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2949,Z5666,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z545 107),(R Z4176 u78 78),(R Z6917 u16 16),(R u107 Z545 107)⟩,⟨Z1617,(R Z4917 u78 78),(R (R Z7822 u64 64) u128 128),Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z5301,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),Z5763,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z6078,(R u1 Z40 1)⟩,⟨(R Z907 u26 26),Z4506,Z7267,(R Z907 u26 26)⟩,⟨Z1959,Z5055,Z1959,Z1959⟩,⟨Z2671,(R (R Z5430 u23 23) u87 87),Z2671,Z2671⟩⟩,⟨⟨Z244,Z3763,Z6394,Z244⟩,⟨Z1140,Z4734,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1140⟩,⟨Z2095,(R (R Z5143 u78 78) u93 93),Z2095,Z2095⟩,⟨Z2827,(R (R Z5547 u23 23) u87 87),Z2827,Z2827⟩⟩,⟨⟨Z386,(R Z4008 u93 93),(R Z6766 u16 16),Z386⟩,⟨Z1397,Z4839,Z7605,Z1397⟩,⟨(R u45 Z2306 45),Z5221,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),Z5699,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u92 Z597 92),Z4224,Z6951,(R u92 Z597 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4941 u84 84) u93 93),(R (R Z7852 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,Z5788,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z87,Z3598,(R (R Z6166 u64 64) u128 128),Z87⟩,⟨Z995,(R Z4547 u93 93),(R Z7303 u16 16),Z995⟩,⟨Z1991,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R Z5463 u93 93),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3817,Z6506,Z286⟩,⟨Z1220,(R (R Z4757 u78 78) u93 93),Z7423,Z1220⟩,⟨Z2202,(R (R Z5159 u36 36) u78 78),Z2202,Z2202⟩,⟨Z2853,(R (R Z5566 u23 23) u87 87),Z2853,Z2853⟩⟩,⟨⟨Z402,Z4092,(R (R Z6792 u64 64) u128 128),Z402⟩,⟨(R u30 Z1471 30),Z4863,Z7662,(R u30 Z1471 30)⟩,⟨(R u109 Z2325 109),Z5253,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),(R (R Z5720 u36 36) u93 93),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4280 u36 36) u84 84),Z6984,(R u30 Z688 30)⟩,⟨Z1779,Z4965,Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R (R Z5367 u84 84) u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,Z5838,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R Z6246 u16 16),Z139⟩,⟨(R Z1093 u93 93),Z4586,(R Z7326 u16 16),(R Z1093 u93 93)⟩,⟨Z2047,(R Z5094 u78 78),Z2047,Z2047⟩,⟨Z2762,Z5501,Z2762,Z2762⟩⟩,⟨⟨Z330,Z3858,Z6646,Z330⟩,⟨Z1267,Z4782,Z7475,Z1267⟩,⟨(R u107 Z2228 107),(R Z5179 u78 78),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2887 u128 128),(R (R Z5582 u23 23) u87 87),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4142 u78 78),Z6869,(R u90 Z488 90)⟩,⟨(R u30 (R Z1544 u26 26) 30),Z4897,(R (R Z7684 u64 64) u128 128),(R u30 (R Z1544 u26 26) 30)⟩,⟨(R u109 Z2357 109),Z5272,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,(R Z5743 u93 93),Z3105,Z3105⟩⟩,⟨⟨Z773,Z4365,(R Z7053 u16 16),Z773⟩,⟨Z1874,Z5000,Z1874,Z1874⟩,⟨(R u113 Z2556 113),(R (R Z5384 u36 36) u84 84),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,Z5871,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z6018,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4415 u23 23) u87 87),(R Z7174 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5027 u36 36),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2633,(R Z5417 u84 84),Z2633,Z2633⟩⟩,⟨⟨Z194,Z3718,Z6330,Z194⟩,⟨(R u30 Z1113 30),Z4688,(R Z7374 u16 16),(R u30 Z1113 30)⟩,⟨Z2083,(R Z5130 u78 78),Z2083,Z2083⟩,⟨Z2786,(R (R (R Z5535 u23 23) u87 87) u93 93),Z2786,Z2786⟩⟩,⟨⟨Z366,Z3886,(R (R Z6710 u64 64) u128 128),Z366⟩,⟨Z1371,(R (R Z4814 u23 23) u87 87),(R (R Z7556 u64 64) u128 128),Z1371⟩,⟨(R u107 Z2272 107),(R Z5206 u84 84),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2968 u26 26),Z5670,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4183 u78 78),(R Z6925 u16 16),(R u107 Z554 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z4921 u84 84),Z7835,(R (R Z1622 u87 87) u93 93)⟩,⟨Z2479,Z5307,Z2479,Z2479⟩,⟨(R (R Z3206 u94 94) u128 128),Z5769,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z6094,(R u1 Z44 1)⟩,⟨(R Z932 u84 84),(R Z4529 u93 93),Z7279,(R Z932 u84 84)⟩,⟨Z1966,(R Z5061 u78 78),Z1966,Z1966⟩,⟨(R Z2678 u84 84),Z5447,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z261,Z3769,Z6450,Z261⟩,⟨(R Z1145 u94 94),Z4739,Z7399,(R Z1145 u94 94)⟩,⟨Z2101,(R (R Z5147 u78 78) u93 93),Z2101,Z2101⟩,⟨(R Z2836 u87 87),(R (R (R Z5553 u23 23) u36 36) u87 87),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z390,Z4036,(R Z6772 u16 16),Z390⟩,⟨(R u92 (R u90 Z1443 90) 92),Z4848,(R (R Z7611 u64 64) u128 128),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2310 45),(R (R Z5228 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2993,Z5706,Z2993,Z2993⟩⟩,⟨⟨(R u92 Z611 92),Z4248,Z6960,(R u92 Z611 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4949 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3262 u128 128),(R Z5798 u36 36),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3604,Z6178,(R u1 Z100 1)⟩,⟨Z1002,(R Z4556 u36 36),(R Z7308 u16 16),Z1002⟩,⟨Z1995,(R (R (R Z5079 u36 36) u78 78) u84 84),Z1995,Z1995⟩,⟨(R u113 Z2725 113),(R Z5477 u36 36),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3826,Z6526,(R Z295 u78 78)⟩,⟨(R Z1224 u23 23),(R Z4761 u78 78),Z7429,(R Z1224 u23 23)⟩,⟨Z2206,(R (R Z5163 u36 36) u78 78),Z2206,Z2206⟩,⟨(R Z2865 u64 64),(R (R Z5570 u23 23) u87 87),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4112,(R (R Z6805 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u30 Z1521 30),Z4867,Z7669,(R u30 Z1521 30)⟩,⟨Z2329,(R Z5258 u93 93),Z2329,Z2329⟩,⟨Z3054,(R (R Z5724 u36 36) u93 93),Z3054,Z3054⟩⟩,⟨⟨(R Z747 u16 16),(R Z4307 u84 84),(R (R Z7015 u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1784,(R (R (R Z4970 u23 23) u36 36) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R (R Z5371 u84 84) u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,Z5851,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3671,(R Z6261 u16 16),Z158⟩,⟨(R u30 Z1097 30),(R Z4600 u36 36),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u30 Z1097 30)⟩,⟨Z2052,(R Z5099 u78 78),Z2052,Z2052⟩,⟨Z2770,Z5505,Z2770,Z2770⟩⟩,⟨⟨Z341,Z3862,Z6662,Z341⟩,⟨(R Z1279 u26 26),(R Z4789 u84 84),(R (R Z7482 u64 64) u128 128),(R Z1279 u26 26)⟩,⟨(R u107 Z2233 107),(R Z5185 u78 78),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u128 128),(R (R Z5586 u23 23) u87 87),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z500,(R Z4152 u78 78),(R (R Z6880 u64 64) u128 128),Z500⟩,⟨Z1575,Z4901,Z7707,Z1575⟩,⟨(R u109 Z2363 109),(R Z5279 u36 36),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3119 45),(R Z5748 u93 93),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z808,(R (R (R Z4378 u23 23) u87 87) u93 93),(R (R (R Z7067 u16 16) u64 64) u128 128),Z808⟩,⟨Z1878,(R Z5006 u93 93),Z1878,Z1878⟩,⟨Z2575,(R (R Z5388 u36 36) u84 84),Z2575,Z2575⟩,⟨Z3433,Z5962,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,Z6034,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4472 u93 93),(R Z7183 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,Z5044,Z1939,Z1939⟩,⟨Z2646,(R (R (R Z5422 u23 23) u36 36) u87 87),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R (R Z6346 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1124,Z4700,(R Z7383 u16 16),Z1124⟩,⟨Z2087,(R Z5135 u78 78),Z2087,Z2087⟩,⟨Z2795,(R (R (R Z5539 u23 23) u87 87) u93 93),Z2795,Z2795⟩⟩,⟨⟨(R Z378 u16 16),Z3984,(R (R Z6730 u64 64) u128 128),(R Z378 u16 16)⟩,⟨(R Z1385 u28 28),(R (R Z4818 u23 23) u87 87),Z7573,(R Z1385 u28 28)⟩,⟨(R u107 Z2276 107),(R Z5211 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2976 90),(R Z5677 u36 36),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z559,(R Z4192 u84 84),(R (R (R Z6931 u16 16) u64 64) u128 128),Z559⟩,⟨(R u30 Z1627 30),Z4931,(R (R Z7839 u64 64) u128 128),(R u30 Z1627 30)⟩,⟨(R Z2485 u128 128),(R (R (R Z5313 u23 23) u84 84) u87 87),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3210 u94 94) u128 128),Z5778,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,Z6110,(R u65 Z64 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4537 u93 93),(R (R Z7291 u64 64) u128 128),(R (R Z983 u84 84) u87 87)⟩,⟨Z1979,(R Z5065 u78 78),Z1979,Z1979⟩,⟨(R u49 Z2682 49),Z5452,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z268,Z3794,Z6478,Z268⟩,⟨Z1212,Z4747,(R (R Z7410 u64 64) u128 128),Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5151 u78 78),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R (R (R Z5557 u23 23) u36 36) u87 87),Z2840,Z2840⟩⟩,⟨⟨Z394,(R Z4052 u78 78),(R Z6776 u16 16),Z394⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z4854 u93 93),Z7624,(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u109 Z2314 109),(R (R Z5232 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),(R Z5710 u93 93),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4259 u23 23) u84 84) u87 87),(R (R Z6970 u64 64) u128 128),(R u45 Z628 45)⟩,⟨Z1768,Z4954,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z5358 u84 84),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z5812 u36 36),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z6204,(R u65 Z116 65)⟩,⟨Z1042,Z4568,(R Z7315 u16 16),Z1042⟩,⟨Z2017,(R (R Z5084 u78 78) u84 84),Z2017,Z2017⟩,⟨Z2748,Z5484,Z2748,Z2748⟩⟩,⟨⟨(R Z299 u78 78),Z3830,Z6612,(R Z299 u78 78)⟩,⟨Z1243,(R Z4766 u78 78),Z7436,Z1243⟩,⟨(R u43 Z2216 43),(R Z5168 u78 78),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2870,(R (R Z5574 u23 23) u87 87),Z2870,Z2870⟩⟩,⟨⟨Z455,(R Z4124 u78 78),Z6823,Z455⟩,⟨(R u30 Z1528 30),(R Z4872 u36 36),Z7675,(R u30 Z1528 30)⟩,⟨(R u45 Z2333 45),(R Z5264 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3076 u28 28),(R Z5731 u93 93),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z751,Z4324,Z7023,Z751⟩,⟨(R u107 Z1819 107),(R (R Z4976 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z5375 u84 84),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3380,Z5859,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3677,(R Z6278 u16 16),Z174⟩,⟨Z1101,(R Z4620 u36 36),(R Z7338 u16 16),Z1101⟩,⟨Z2059,(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),Z2059,Z2059⟩,⟨Z2774,(R (R (R Z5523 u23 23) u36 36) u87 87),Z2774,Z2774⟩⟩,⟨⟨(R Z349 u87 87),Z3868,Z6674,(R Z349 u87 87)⟩,⟨(R Z1306 u93 93),(R Z4795 u84 84),Z7493,(R Z1306 u93 93)⟩,⟨(R u107 Z2240 107),(R Z5189 u78 78),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2908 49),(R Z5657 u93 93),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,(R Z4158 u78 78),Z6895,Z512⟩,⟨Z1582,(R (R Z4905 u78 78) u84 84),(R (R Z7722 u64 64) u128 128),Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5283 u36 36),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R Z5752 u93 93),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z812,(R (R Z4383 u23 23) u87 87),(R (R Z7081 u64 64) u128 128),Z812⟩,⟨Z1882,(R Z5010 u93 93),Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R Z5396 u84 84),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,Z5970,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36171 ok36171)
