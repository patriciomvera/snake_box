import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s20094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855211858086892765208) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 130852622024716) (lf 130303739125925) (lf 130303739125925)) (lf 12544182333624451366932) (lf 3178773)) (node (node (lf 11476787339) (lf 11275075624) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 855787294031331388) (lf 1515577) (lf 1515577)) (lf 1597603) (lf 3408207)) (node (node (lf 101715094462601) (lf 12483035194) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117051) (lf 1153051260133146692) (lf 140200686117051) (lf 140200686117051)) (lf 110016382146554406048989228) (lf 107212584878104)) (node (node (lf 100616656707719) (lf 1080977167783411788) (lf 100616656707719) (lf 100616656707719)) (lf 99135754527527676485877828) (lf 2023667) (lf 1335380))) (node (node (node (lf 1335435) (lf 837753101896597528) (lf 1335435) (lf 1335435)) (node (lf 16040583311) (lf 140750239547404) (lf 16040583311) (lf 16040583311)) (lf 2023623) (lf 3260709)) (node (node (lf 1006739465) (lf 113261241024556) (lf 1006739465) (lf 1006739465)) (node (lf 12953526425) (lf 6789149506826970382372) (lf 12953526425) (lf 12953526425)) (lf 15638241445) (lf 3514795)) (node (node (lf 1548449) (lf 13825065036) (lf 1548449) (lf 1548449)) (lf 9371810785588751548574) (lf 140203907735783) (lf 878304192522305566)) (node (node (lf 101716168335525) (lf 846764700003172360) (lf 101716168335525) (lf 101716168335525)) (lf 99740291179273090748661770) (lf 17248886969) (lf 107214598144054))) (node (node (node (lf 13221666949) (lf 8855211861385427648542) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667114024) (lf 8707800029585975410702) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 614427) (lf 3359031)) (node (node (lf 46730922074131) (lf 7600896322462261133356) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466222637234) (lf 1153035864822644772) (lf 104466222637234) (lf 104466222637234)) (lf 16040911015) (lf 3457393)) (node (node (lf 10805829785) (lf 17046683744) (lf 10805829785) (lf 10805829785)) (lf 1153027620231151800) (lf 7584194641) (lf 107213658783784)) (node (node (lf 10994736881380184383522) (lf 8560036922513145774088) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 130855844044942) (lf 1711436586065756220) (lf 107215269625920))) (node (node (node (lf 2751668233) (lf 819741998700740638) (lf 2751668233) (lf 2751668233)) (node (lf 34638441930791) (lf 882796797167697958) (lf 34638441930791) (lf 34638441930791)) (lf 942187) (lf 3277119)) (node (node (lf 12282175639) (lf 1144008871808827436) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365676) (lf 1153035866164822072) (lf 105565801365676) (lf 105565801365676)) (lf 8855486620552901755048) (lf 3506557)) (node (node (lf 88255274378863047984037892) (lf 900822186498523194) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681115943859833552900) (lf 8255348851) (lf 1144021519279570988)) (node (node (lf 24741897609229) (lf 1153049057083326472) (lf 24741897609229) (lf 24741897609229)) (lf 5436448841) (lf 17249067201) (lf 131954482577520)))) (node (node (node (node (lf 155659) (lf 102264782405656) (lf 155659) (lf 155659)) (node (lf 129754989961386) (lf 855774093314916364) (lf 129754989961386) (lf 129754989961386)) (lf 974937) (lf 3375385)) (node (node (lf 1171471) (lf 7084387486198430908456) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 1098981673909780540) (lf 35737953443865) (lf 35737953443865)) (lf 7852597349) (lf 3359063)) (node (node (lf 101715631349897) (lf 109964048269376) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575583) (lf 1153051260938453072) (lf 12953575583) (lf 12953575583)) (lf 1080994218402152620) (lf 107212585271320)) (node (node (lf 8486322021408760414342) (lf 87970057125896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 114912455614601) (lf 17114783987) (lf 16107462768))) (node (node (node (lf 7158066364012550996100) (lf 83569326784536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635782286) (lf 140751447654412) (lf 130854635782286) (lf 130854635782286)) (lf 6510288981) (lf 3227943)) (node (node (lf 106505) (lf 11543740460) (lf 106505) (lf 106505)) (node (lf 34638710399027) (lf 6789167521225479897124) (lf 34638710399027) (lf 34638710399027)) (lf 16443547845) (lf 3228003)) (node (node (lf 10551960965571011592206) (lf 17046683724) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4362575929) (lf 16175194319) (lf 107212987695134)) (node (node (lf 128104447402121) (lf 1044923083607834632) (lf 128104447402121) (lf 128104447402121)) (lf 12248998395249496195084) (lf 1153056760913526968) (lf 878307492936286266))) (node (node (node (lf 2617319431) (lf 102265185058846) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 1153055654555844622) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 778319) (lf 3211577)) (node (node (lf 1243039678253408260) (lf 837764097012875308) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1548349) (lf 1153022670817132582) (lf 1548349) (lf 1548349)) (lf 108807456308923179341512744) (lf 3178869)) (node (node (lf 105563922088088) (lf 7084387493895012302902) (lf 105563922088088) (lf 105563922088088)) (lf 1153027620096901280) (lf 132507192107217) (lf 11544059948)) (node (node (lf 11611234443) (lf 7674674271766769500168) (lf 11611234443) (lf 11611234443)) (lf 44535523156041) (lf 69826975227967) (lf 109964250021960))) (node (node (node (lf 110512261243017) (lf 864777995511398430) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 1071947981517602854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925349) (lf 3522881)) (node (node (lf 12282224791) (lf 12214435894) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 8560172059089269456956) (lf 69823350956091) (lf 69823350956091)) (lf 7449960491) (lf 3441023)) (node (node (lf 125905692598437) (lf 1080966172667183162) (lf 125905692598437) (lf 125905692598437)) (lf 1026930679425286276) (lf 16577880243) (lf 13087719478)) (node (node (lf 59926403964941) (lf 87970459795468) (lf 59926403964941) (lf 59926403964941)) (lf 62128917192777) (lf 3162371) (lf 86871619387416)))) (node (node (node (node (lf 1138821) (lf 131951596797976) (lf 1138821) (lf 1138821)) (node (lf 11476983951) (lf 140748628738060) (lf 11476983951) (lf 11476983951)) (lf 778263) (lf 3408159)) (node (node (lf 43432789794827) (lf 864783493874843688) (lf 43432789794827) (lf 43432789794827)) (node (lf 1405158271937216536) (lf 140750643003460) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 7315693637) (lf 3391835)) (node (node (lf 7969822190145161576584) (lf 12885688384) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309471) (lf 1153052362060709992) (lf 105015911309471) (lf 105015911309471)) (lf 69826572574799) (lf 774706001822973982)) (node (node (lf 2751782921) (lf 7674485120582419595272) (lf 2751782921) (lf 2751782921)) (lf 128106595131529) (lf 16577896681) (lf 1597564))) (node (node (node (lf 4630618117) (lf 7084306415907579953182) (lf 4630618117) (lf 4630618117)) (node (lf 7583670313) (lf 140753863868428) (lf 7583670313) (lf 7583670313)) (lf 6510288921) (lf 3244331)) (node (node (lf 1204243) (lf 819749695282135084) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 1153014974101405732) (lf 34638576115755) (lf 34638576115755)) (lf 1892455) (lf 3178857)) (node (node (lf 86441664369572064459407374) (lf 13825441870) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 141300197744829) (lf 9372026984762366017742) (lf 11274616867)) (node (node (lf 128105521160329) (lf 140748226887688) (lf 128105521160329) (lf 128105521160329)) (lf 100949364644900102929465414) (lf 1153055660596461752) (lf 1080971125435793466))) (node (node (node (lf 11208302727) (lf 113260301500446) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 8707800032884510294036) (lf 837769598262853778) (lf 837769598262853778)) (lf 1585320401457315920) (lf 3391803)) (node (node (lf 1237015) (lf 9371846803936382615596) (lf 1237015) (lf 1237015)) (node (lf 1423172670715281452) (lf 8707664936990316838954) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 15638257833) (lf 3252619)) (node (node (lf 417827) (lf 837769592691966006) (lf 417827) (lf 417827)) (lf 1614019) (lf 141303419347153) (lf 878301994438541356)) (node (node (lf 15772115115) (lf 7674701293364533772296) (lf 15772115115) (lf 15772115115)) (lf 53331750412361) (lf 14093884494345342271550) (lf 13087244364))) (node (node (node (lf 7379454317793297612932) (lf 94569274638376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 135802102669491) (lf 1062942981286101034) (lf 135802102669491) (lf 135802102669491)) (lf 1990887) (lf 3260741)) (node (node (lf 31337759285257) (lf 131953610063926) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 1153049060572987452) (lf 34638576148511) (lf 34638576148511)) (lf 1941613) (lf 107212987195422)) (node (node (lf 1026913085091496068) (lf 927847082797678656) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 5302198343) (lf 68727329300565) (lf 13087752250)) (node (node (lf 4094009357) (lf 91270202834956) (lf 4094009357) (lf 4094009357)) (lf 132505178595529) (lf 3260675) (lf 7084306412609045069848)))) (node (node (node (node (lf 1138823) (lf 819738703387082776) (lf 1138823) (lf 1138823)) (node (lf 16040419471) (lf 140748897206284) (lf 16040419471) (lf 16040419471)) (lf 103367511432038938879508502) (lf 3522847)) (node (node (lf 10671480967) (lf 102266124582956) (lf 10671480967) (lf 10671480967)) (node (lf 101717107875993) (lf 1098992669026058320) (lf 101717107875993) (lf 101717107875993)) (lf 6778560549) (lf 3408225)) (node (node (lf 3959676955) (lf 13422395464) (lf 3959676955) (lf 3959676955)) (lf 12819292319) (lf 13503521126143666995278) (lf 10603749406)) (node (node (lf 7046766629) (lf 747685508200841224) (lf 7046766629) (lf 7046766629)) (lf 7969930299079227113608) (lf 16443580633) (lf 17047249022))) (node (node (node (lf 10000343173) (lf 7379472335485979164702) (lf 10000343173) (lf 10000343173)) (node (lf 532521) (lf 1153012773601722382) (lf 532521) (lf 532521)) (lf 1777817) (lf 3211569)) (node (node (lf 10134659219) (lf 8855256905078282829868) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1153022670682914852) (lf 105016045559979) (lf 105016045559979)) (lf 7449927719) (lf 3195245)) (node (node (lf 104464343359638) (lf 1015892) (lf 104464343359638) (lf 104464343359638)) (lf 141300197728441) (lf 7584211053) (lf 878301994170105896)) (node (node (lf 1044936279962468488) (lf 8560027915313891016712) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 100949364644899552838074382) (lf 8389615675) (lf 107215269232704))) (node (node (node (lf 13355835527) (lf 10604216350) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 846766900637040676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 876645) (lf 3244349)) (node (node (lf 3691241495) (lf 1144008871808499756) (lf 3691241495) (lf 3691241495)) (node (lf 106115557187757) (lf 8707718980185845383210) (lf 106115557187757) (lf 106115557187757)) (lf 16175145161) (lf 3375485)) (node (node (lf 1466531) (lf 864791190456238134) (lf 1466531) (lf 1466531)) (lf 55531042054213) (lf 1153054011731837136) (lf 1080971124496269356)) (node (node (lf 4094009387) (lf 8707800026287440527368) (lf 4094009387) (lf 4094009387)) (lf 6510223439) (lf 140754603065534) (lf 139651063988308))) (node (node (node (lf 1006739467) (lf 109962437656616) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 855785095008075832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925315) (lf 3342667)) (node (node (lf 10330573028832560988168) (lf 109963645616186) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11732696719620923932726) (lf 1153052359242137662) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 62129722466349) (lf 13087473688)) (node (node (lf 10847144912192706764834) (lf 1144019866925105216) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 13893181639) (lf 2023543) (lf 13087801408)) (node (node (lf 59927477723173) (lf 104464342564876) (lf 59927477723173) (lf 59927477723173)) (lf 16107839688) (lf 3326211) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 90119) (lf 774702707113295896) (lf 90119) (lf 90119)) (node (lf 130304812884139) (lf 17181179916) (lf 130304812884139) (lf 130304812884139)) (lf 12544308436063486623764) (lf 3227925)) (node (node (lf 5167489035) (lf 131952670539816) (lf 5167489035) (lf 5167489035)) (node (lf 35737953558569) (lf 882808891795603516) (lf 35737953558569) (lf 35737953558569)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 101715094446217) (lf 131953878499386) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 1153052359644790852) (lf 12953575607) (lf 12953575607)) (lf 132507057873069) (lf 107212584943640)) (node (node (lf 12282290311) (lf 1144046255204073548) (lf 12282290311) (lf 12282290311)) (lf 99135164195684672269221896) (lf 2089207) (lf 1597524))) (node (node (node (lf 1597579) (lf 9371783742546483036184) (lf 1597579) (lf 1597579)) (node (lf 104465014505614) (lf 936856480001851404) (lf 104465014505614) (lf 104465014505614)) (lf 1630359) (lf 3326245)) (node (node (lf 122893) (lf 11543412780) (lf 122893) (lf 122893)) (node (lf 12416524441) (lf 8560036937906308562980) (lf 12416524441) (lf 12416524441)) (lf 16443613413) (lf 3539297)) (node (node (lf 1548437) (lf 786508) (lf 1548437) (lf 1548437)) (lf 1581121) (lf 16175194343) (lf 878307491057238046)) (node (node (lf 128104447402149) (lf 855771899257929736) (lf 128104447402149) (lf 128104447402149)) (lf 42336231399437) (lf 17248755897) (lf 107214598307894))) (node (node (node (lf 13221798021) (lf 774706005648179230) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 8781587005880947834894) (lf 1466419) (lf 1466419)) (lf 1007643) (lf 3424567)) (node (node (lf 46730922074117) (lf 837764094328520748) (lf 46730922074117) (lf 46730922074117)) (node (lf 104466222637226) (lf 1153049058962374692) (lf 104466222637226) (lf 104466222637226)) (lf 1908841) (lf 3482023)) (node (node (lf 12953329823) (lf 16107143280) (lf 12953329823) (lf 12953329823)) (lf 9445602264933595545760) (lf 7584161873) (lf 107213659013160)) (node (node (lf 10994736873683535806474) (lf 1153012773199069192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1071971074416623758) (lf 1711436586065690684) (lf 1144021520621748288))) (node (node (node (lf 4899151881) (lf 819741999237611550) (lf 4899151881) (lf 4899151881)) (node (lf 65424767508519) (lf 936839992696242214) (lf 65424767508519) (lf 65424767508519)) (lf 876611) (lf 3350935)) (node (node (lf 10671546515) (lf 102266795671606) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 7231979464182001549372) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3359103)) (node (node (lf 10773348921001831055364) (lf 102261024456762) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 125907571875973) (lf 7852679219) (lf 12214255651)) (node (node (lf 59926403964965) (lf 1153051256106614792) (lf 59926403964965) (lf 59926403964965)) (lf 62128917192781) (lf 141304358904001) (lf 1144046259834699888)))) (node (node (node (node (lf 548875) (lf 105563317338136) (lf 548875) (lf 548875)) (node (lf 1062952877763674276) (lf 936838887815544844) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 729111) (lf 3424537)) (node (node (lf 2080497675) (lf 9371783751342576058408) (lf 2080497675) (lf 2080497675)) (node (lf 1405158271937331240) (lf 140750106132540) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 7047258181) (lf 3424599)) (node (node (lf 6789122479188201341064) (lf 12885524544) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114341567) (lf 1153052360450097232) (lf 17114341567) (lf 17114341567)) (lf 130307833233580) (lf 1144021517937393688)) (node (node (lf 1384489) (lf 936823494652559368) (lf 1384489) (lf 1384489)) (lf 128106595147913) (lf 16577880247) (lf 16107044931))) (node (node (node (lf 1089541) (lf 1080947480969445400) (lf 1089541) (lf 1089541)) (node (lf 130854635749518) (lf 140753058463756) (lf 130854635749518) (lf 130854635749518)) (lf 5973385289) (lf 3326247)) (node (node (lf 663565) (lf 139649520484396) (lf 663565) (lf 663565)) (node (lf 34638710399019) (lf 6936741473815424745508) (lf 34638710399019) (lf 34638710399019)) (lf 16443547813) (lf 3260771)) (node (node (lf 10551960982613777399830) (lf 13825114190) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1441187619047702584) (lf 17114718443) (lf 1080971123556745246)) (node (node (lf 101716168319113) (lf 1062937482117349384) (lf 101716168319113) (lf 101716168319113)) (lf 12249124497688531386380) (lf 1153056760913395896) (lf 900827140340645946))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 747685509006147604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1040479) (lf 3227961)) (node (node (lf 10268876947) (lf 9371783753541599313964) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 7674728331454972461094) (lf 68723839311931) (lf 68723839311931)) (lf 13282128667113555558440) (lf 3228021)) (node (node (lf 303139) (lf 7379535399074901999670) (lf 303139) (lf 303139)) (lf 1597507) (lf 141303419363537) (lf 11543273516)) (node (node (lf 15772000427) (lf 1153022668803866632) (lf 15772000427) (lf 15772000427)) (lf 53331750412365) (lf 14093884496544902529118) (lf 1144024269602144328))) (node (node (node (lf 756688309476966532) (lf 864777996316704798) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93696104730988573316399126) (lf 846770199171924010) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1990885) (lf 3547567)) (node (node (lf 12282159239) (lf 113261912113206) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 8781532987974186729532) (lf 35738356211743) (lf 35738356211743)) (lf 16040960235) (lf 3473791)) (node (node (lf 774711505958748292) (lf 102262903668794) (lf 774711505958748292) (lf 774711505958748292)) (lf 1026930679425286276) (lf 135256306770098) (lf 12482723875)) (node (node (lf 4094009381) (lf 1062927584632881164) (lf 4094009381) (lf 4094009381)) (lf 6510223433) (lf 3187075) (lf 6715326495137909162008)))) (node (node (node (node (lf 1204357) (lf 10201563160) (lf 1204357) (lf 1204357)) (node (lf 16040419495) (lf 846770192460890124) (lf 16040419495) (lf 16040419495)) (lf 974919) (lf 3440927)) (node (node (lf 43432789794823) (lf 9371810772940340330536) (lf 43432789794823) (lf 43432789794823)) (node (lf 106115288719529) (lf 1044949473497514064) (lf 106115288719529) (lf 106115288719529)) (lf 7315693605) (lf 3539291)) (node (node (lf 7969822190145161560200) (lf 131954281152576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 1153055660595642472) (lf 12819325087) (lf 12819325087)) (lf 69826438324303) (lf 878296495940796446)) (node (node (lf 7046766631) (lf 1152999579059339272) (lf 7046766631) (lf 7046766631)) (lf 119311039013001) (lf 17249001705) (lf 17046683683))) (node (node (node (lf 2483200005) (lf 94568603549726) (lf 2483200005) (lf 2483200005)) (node (lf 532525) (lf 936836692953399310) (lf 532525) (lf 532525)) (lf 5973286937) (lf 3260715)) (node (node (lf 1543675923) (lf 7600878308063751618604) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 8707664933691781955620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449944167) (lf 3211625)) (node (node (lf 88521357582479) (lf 139651802185806) (lf 88521357582479) (lf 88521357582479)) (lf 106115691389089) (lf 1974385) (lf 11275624488)) (node (node (lf 828755251310133384) (lf 6125057697579801018376) (lf 828755251310133384) (lf 828755251310133384)) (lf 100948774286038799349235726) (lf 8523849851) (lf 107214866972730))) (node (node (node (lf 13355786375) (lf 10603888670) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 747687708834709540) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 193520556818520) (lf 3506491)) (node (node (lf 2080579607) (lf 1144008871808434220) (lf 2080579607) (lf 2080579607)) (node (lf 11658900736126696767532) (lf 8707691958588081111082) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 16175145189) (lf 3449251)) (node (node (lf 1351843) (lf 837769594571014198) (lf 1351843) (lf 1351843)) (lf 1630403) (lf 141303419314385) (lf 900827139401121836)) (node (node (lf 8633913990596238000266) (lf 1153025967338799112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 62127843434569) (lf 115457101795695841518534718) (lf 139651063988300))) (node (node (node (lf 900812294652502150) (lf 100066832859176) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015642841255) (lf 140748898172970) (lf 105015642841255) (lf 105015642841255)) (lf 1892547) (lf 3293509)) (node (node (lf 10330428896601853558792) (lf 12214829110) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705591) (lf 7674728344649111994430) (lf 69823216705591) (lf 69823216705591)) (lf 68727060930667) (lf 107214597963811)) (node (node (lf 1026915284114751620) (lf 9371873836529263165504) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6912811079) (lf 1675403390463279188) (lf 12885426211)) (node (node (lf 7315365933) (lf 93469226123276) (lf 7315365933) (lf 7315365933)) (lf 14027440328) (lf 3285391) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 837753098675372056) (lf 1204359) (lf 1204359)) (node (lf 12819161231) (lf 1062952873400696844) (lf 12819161231) (lf 12819161231)) (lf 1777863) (lf 3178789)) (node (node (lf 13892706439) (lf 105564659515436) (lf 13892706439) (lf 13892706439)) (node (lf 12416639145) (lf 140751448309840) (lf 12416639145) (lf 12416639145)) (lf 15906709733) (lf 3440993)) (node (node (lf 3959644179) (lf 13422461000) (lf 3959644179) (lf 3959644179)) (lf 17114325175) (lf 13503584176538450182222) (lf 13087522846)) (node (node (lf 3825541129) (lf 765699906710355976) (lf 3825541129) (lf 3825541129)) (lf 8560262138234951729288) (lf 16443580601) (lf 878304194132918326))) (node (node (node (lf 11074084997) (lf 7600833264370896437278) (lf 11074084997) (lf 11074084997)) (node (lf 7583834153) (lf 7010591488410552565774) (lf 7583834153) (lf 7583834153)) (lf 680011) (lf 3162419)) (node (node (lf 12013707411) (lf 819749698503360556) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 8707709969688055742500) (lf 103916399648939) (lf 103916399648939)) (lf 16040927463) (lf 3342701)) (node (node (lf 104464343359630) (lf 17046683732) (lf 104464343359630) (lf 104464343359630)) (lf 141300197728417) (lf 7584211049) (lf 878304193193394216)) (node (node (lf 1044936279962452104) (lf 1153011673687425032) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 131405666967695) (lf 8523833403) (lf 107215269298240))) (node (node (node (lf 11208417415) (lf 139648580960286) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 936838893184614436) (lf 1499191) (lf 1499191)) (lf 942181) (lf 3277117)) (node (node (lf 10268893331) (lf 1080958476085887020) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 1153025969620500522) (lf 12953559227) (lf 12953559227)) (lf 16175145129) (lf 3391869)) (node (node (lf 1351717) (lf 864791192335286326) (lf 1351717) (lf 1351717)) (lf 46734412128261) (lf 1153054011731804368) (lf 107213927448620)) (node (node (lf 3020251149) (lf 8781587002582412951560) (lf 3020251149) (lf 3020251149)) (lf 7583965263) (lf 1153061708850118846) (lf 131954482479200))) (node (node (node (lf 2885787659) (lf 11274911784) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 936849888300892216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925283) (lf 3391821)) (node (node (lf 10330573028832560971784) (lf 12482871354) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691405495) (lf 8707800059272789360708) (lf 106115691405495) (lf 106115691405495)) (lf 68726792429645) (lf 878301993096364056)) (node (node (lf 10847144904496058220550) (lf 927851479636213832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8486430125394151096454) (lf 8523800691) (lf 1597516)) (node (node (lf 59926403915789) (lf 114359947362316) (lf 59926403915789) (lf 59926403915789)) (lf 696403) (lf 3350935) (lf 7600833261072361553944))))) (node (node (node (node (node (lf 155655) (lf 9371720692151699734552) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 765702099425329164) (lf 130304812884133) (lf 130304812884133)) (lf 729171) (lf 3277077)) (node (node (lf 5167489029) (lf 11275305000) (lf 5167489029) (lf 5167489029)) (node (lf 35737953558553) (lf 936852087324147772) (lf 35737953558553) (lf 35737953558553)) (lf 1876069) (lf 3391829)) (node (node (lf 119307280490633) (lf 12483264570) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691372703) (lf 1153049061915164752) (lf 106115691372703) (lf 106115691372703)) (lf 132507057823917) (lf 107212585041944)) (node (node (lf 15503646887) (lf 936823494854443016) (lf 15503646887) (lf 15503646887)) (lf 99135754527527676485877768) (lf 2023655) (lf 1335392))) (node (node (node (lf 1335443) (lf 7379562404179991855128) (lf 1335443) (lf 1335443)) (node (lf 130854635782310) (lf 140750642249740) (lf 130854635782310) (lf 130854635782310)) (lf 2023575) (lf 3162407)) (node (node (lf 122889) (lf 11543511084) (lf 122889) (lf 122889)) (node (lf 864792845495894168) (lf 1153012775078117412) (lf 864792845495894168) (lf 864792845495894168)) (lf 15906676933) (lf 3162467)) (node (node (lf 12617777300) (lf 16107044940) (lf 12617777300) (lf 12617777300)) (lf 4362592317) (lf 140203907735759) (lf 900827138461597726)) (node (node (lf 101716168335497) (lf 882793497022201864) (lf 101716168335497) (lf 101716168335497)) (lf 59928551661581) (lf 15638143161) (lf 107214598537270))) (node (node (node (lf 1105927) (lf 9371720695450234617886) (lf 1105927) (lf 1105927)) (node (lf 11289668611578869858322) (lf 1153035863346249742) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 12765696389844098957338) (lf 3506487)) (node (node (lf 1243006692703223812) (lf 837764095133827116) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103366643826858) (lf 1153051257985663012) (lf 103366643826858) (lf 103366643826858)) (lf 62129453998121) (lf 3506545)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151776) (lf 13577312605488510992464) (lf 1144021519011135528)) (node (node (lf 10994736881380117200906) (lf 7674611221371986198536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 130855776862350) (lf 1711436585663037500) (lf 109964249792584))) (node (node (node (lf 4899282953) (lf 7084387480700872769566) (lf 4899282953) (lf 4899282953)) (node (lf 34638307680295) (lf 1044926383753330726) (lf 34638307680295) (lf 34638307680295)) (lf 106994141370981130044981282) (lf 3375425)) (node (node (lf 12282159251) (lf 105565330604086) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 7674701321951836094524) (lf 35738356244535) (lf 35738356244535)) (lf 7449976939) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 102262903504954) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125357748953282) (lf 111830139851395719213236274) (lf 12215148598)) (node (node (lf 33538124898317) (lf 1153052355618258952) (lf 33538124898317) (lf 33538124898317)) (lf 6510223437) (lf 17248952513) (lf 139651063988348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201235480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129754989961380) (lf 1062939679260966924) (lf 129754989961380) (lf 129754989961380)) (lf 680007) (lf 3522841)) (node (node (lf 2080497671) (lf 7379562412976084877352) (lf 2080497671) (lf 2080497671)) (node (lf 1405154423445192728) (lf 936853186835775550) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 7047258149) (lf 3490135)) (node (node (lf 7969822190145161576596) (lf 113262583201856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 1153055658985029712) (lf 140200686117023) (lf 140200686117023)) (lf 1957999) (lf 878294296917508126)) (node (node (lf 2751782949) (lf 140746615259144) (lf 2751782949) (lf 2751782949)) (lf 128107132035269) (lf 17114783927) (lf 16107724912))) (node (node (node (lf 2483101701) (lf 1080947480969609240) (lf 2483101701) (lf 2483101701)) (node (lf 4362444841) (lf 140753326931980) (lf 4362444841) (lf 4362444841)) (lf 5973385241) (lf 3162411)) (node (node (lf 663561) (lf 6863008545114027376684) (lf 663561) (lf 663561)) (node (lf 34638710399003) (lf 7010528450110397169700) (lf 34638710399003) (lf 34638710399003)) (lf 15369543845) (lf 3309923)) (node (node (lf 10551960982613777399822) (lf 13825212494) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115691421881) (lf 17114718439) (lf 107212987924510)) (node (node (lf 128105521160357) (lf 1071944681372106760) (lf 128105521160357) (lf 128105521160357)) (lf 12249124497688531337228) (lf 1108019664322756792) (lf 107214866579514))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 846764700808478740) (lf 133603213631667) (lf 133603213631667)) (lf 778271) (lf 3277113)) (node (node (lf 10268876933) (lf 900814489111822380) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860077) (lf 1153049059096592422) (lf 68723570860077) (lf 68723570860077)) (lf 16175145191) (lf 3277173)) (node (node (lf 319523) (lf 837769591349788726) (lf 319523) (lf 319523)) (lf 565315) (lf 141303419347177) (lf 13087637548)) (node (node (lf 102815948431499) (lf 7674692286165279014920) (lf 102815948431499) (lf 102815948431499)) (lf 62127843434573) (lf 14093884496544902398014) (lf 13087014988))) (node (node (node (lf 900803497552822404) (lf 864777998195752990) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091763) (lf 855777398426681386) (lf 105015777091763) (lf 105015777091763)) (lf 1876163) (lf 3178821)) (node (node (lf 6715326495144419672198) (lf 12214501430) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 1153029269363392572) (lf 69823350956087) (lf 69823350956087)) (lf 15906726059) (lf 3506559)) (node (node (lf 1026915284316102818) (lf 1144016568389992506) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 125357547602052) (lf 2007157) (lf 12483584058)) (node (node (lf 3020201997) (lf 140747017928716) (lf 3020201997) (lf 3020201997)) (lf 7583965257) (lf 3219847) (lf 6862900447727854010392)))) (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (node (lf 12819193999) (lf 855777391849848844) (lf 12819193999) (lf 12819193999)) (lf 581655) (lf 3473695)) (node (node (lf 10671480971) (lf 1080956277062467624) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719513) (lf 1062963872007028816) (lf 106115288719513) (lf 106115288719513)) (lf 7852564549) (lf 3318163)) (node (node (lf 2080595987) (lf 12885917760) (lf 2080595987) (lf 2080595987)) (node (lf 17114325179) (lf 1153052362329145452) (lf 17114325179) (lf 17114325179)) (lf 69826438291535) (lf 10603487262)) (node (node (lf 3825541157) (lf 7674512142180183867400) (lf 3825541157) (lf 3825541157)) (lf 128107132035209) (lf 17248985321) (lf 17046986878))) (node (node (node (lf 4630683653) (lf 6715389548831227346974) (lf 4630683653) (lf 4630683653)) (node (lf 7583834157) (lf 1153011674090078222) (lf 7583834157) (lf 7583834157)) (lf 1777865) (lf 3326251)) (node (node (lf 1812111379) (lf 819749695819005996) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 8560118002699601379364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274535) (lf 3342697)) (node (node (lf 105014166282383) (lf 786516) (lf 105014166282383) (lf 105014166282383)) (lf 141300197744801) (lf 62129856946281) (lf 11274838056)) (node (node (lf 1044936279962468516) (lf 6789140484234552836104) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100949364644900102929465358) (lf 8389615731) (lf 1144021520219095098))) (node (node (node (lf 10134610055) (lf 10603986974) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177395601554) (lf 765702107344224292) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 193520556818512) (lf 3178813)) (node (node (lf 3691192343) (lf 94564443127852) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656064114732) (lf 8707709972986590625834) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 15638241481) (lf 3187075)) (node (node (lf 1368227) (lf 7600923349557583544374) (lf 1368227) (lf 1368227)) (lf 1613893) (lf 1153054011731837160) (lf 107213927055404)) (node (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (lf 5436465225) (lf 140754603131118) (lf 13087014996))) (node (node (node (lf 900812294652502148) (lf 102265856147496) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7010591510958326464662) (lf 140749435043890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892515) (lf 3375433)) (node (node (lf 10330573011789929414664) (lf 139650191573046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 8707800055974254477374) (lf 69823216705567) (lf 69823216705567)) (lf 68727060930637) (lf 878294296514854936)) (node (node (lf 1368103) (lf 105559559405632) (lf 1368103) (lf 1368103)) (lf 6912860231) (lf 13724936101522781798484) (lf 12886237248)) (node (node (lf 7315234829) (lf 101165807632396) (lf 7315234829) (lf 7315234829)) (lf 16107839694) (lf 3293443) (lf 6715389545532692463640)))) (node (node (node (node (lf 1597575) (lf 7600896311467144855576) (lf 1597575) (lf 1597575)) (node (lf 16040583335) (lf 140750105313292) (lf 16040583335) (lf 16040583335)) (lf 2023641) (lf 3195173)) (node (node (lf 13892837519) (lf 109962706092076) (lf 13892837519) (lf 13892837519)) (node (lf 12416639129) (lf 140753327358060) (lf 12416639129) (lf 12416639129)) (lf 16443580645) (lf 3473761)) (node (node (lf 12684894357) (lf 13422559304) (lf 12684894357) (lf 12684894357)) (lf 140200551833759) (lf 140203907735787) (lf 819744752982736926)) (node (node (lf 7046897705) (lf 801728703729385480) (lf 7046897705) (lf 7046897705)) (lf 8560262142083443769480) (lf 16443449529) (lf 878307492667850806))) (node (node (node (lf 13221568645) (lf 774706002963824670) (lf 13221568645) (lf 13221568645)) (node (lf 925737) (lf 7674728318260832927758) (lf 925737) (lf 925737)) (lf 679963) (lf 3195187)) (node (node (lf 12013723795) (lf 9371765739143089799212) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 8707718976887310499876) (lf 105015911276715) (lf 105015911276715)) (lf 15638257831) (lf 3211631)) (node (node (lf 855771900802154638) (lf 16107044960) (lf 855771900802154638) (lf 855771900802154638)) (lf 141300197695649) (lf 7584211025) (lf 900827139132686376)) (node (node (lf 1400875) (lf 6789149491433807593480) (lf 1400875) (lf 1400875)) (lf 130855844044998) (lf 68727329366077) (lf 107215269396544))) (node (node (node (lf 13356032135) (lf 7084369466302363254814) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930803) (lf 140748495519780) (lf 34638441930803) (lf 34638441930803)) (lf 876647) (lf 3211583)) (node (node (lf 10671562903) (lf 1080958476891324460) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 1153035865762168882) (lf 12685107373) (lf 12685107373)) (lf 132506789159081) (lf 3416479)) (node (node (lf 10773096719422698307588) (lf 1144014369366736950) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926681079912863791333380) (lf 1153054011597586640) (lf 1144008871808172067)) (node (node (lf 7315234859) (lf 9002947931467330224136) (lf 7315234859) (lf 7315234859)) (lf 53331750395977) (lf 140204243271870) (lf 13087244384))) (node (node (node (lf 2885804043) (lf 113260972589096) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651826838) (lf 1062950677867495480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990851) (lf 3457357)) (node (node (lf 84122774184073) (lf 113262180548666) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 8781587035567761784900) (lf 12953575611) (lf 12953575611)) (lf 68726792233005) (lf 878304192119652376)) (node (node (lf 88859811120682653817520134) (lf 1080973869248512072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1646665) (lf 8523800679) (lf 13825761358)) (node (node (lf 59927477723149) (lf 127554087092236) (lf 59927477723149) (lf 59927477723149)) (lf 64327135043605) (lf 3547567) (lf 774702704428941336))))) (node (node (node (node (node (lf 548871) (lf 100065759117336) (lf 548871) (lf 548871)) (node (lf 103365704237220) (lf 846766893925957644) (lf 103365704237220) (lf 103365704237220)) (lf 729159) (lf 3293461)) (node (node (lf 5167751181) (lf 139649252048936) (lf 5167751181) (lf 5167751181)) (node (lf 31339772715033) (lf 1062952876890751036) (lf 31339772715033) (lf 31339772715033)) (lf 7315726437) (lf 3490133)) (node (node (lf 119309428007061) (lf 139650460008506) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117047) (lf 9003074071839315427408) (lf 140200686117047) (lf 140200686117047)) (lf 131957302051044) (lf 1080971123154092056)) (node (node (lf 127005875298439) (lf 936823495659749384) (lf 127005875298439) (lf 127005875298439)) (lf 99135754527527676485861384) (lf 2023607) (lf 1597536))) (node (node (node (lf 1597587) (lf 864774699660869656) (lf 1597587) (lf 1597587)) (node (lf 130853293572238) (lf 1062963868517138444) (lf 130853293572238) (lf 130853293572238)) (lf 135254427353238) (lf 3211559)) (node (node (lf 663567) (lf 131952938975276) (lf 663567) (lf 663567)) (node (lf 1531963) (lf 6567806592340562624548) (lf 1531963) (lf 1531963)) (lf 15906676901) (lf 3195235)) (node (node (lf 1302559) (lf 1015884) (lf 1302559) (lf 1302559)) (lf 4362592313) (lf 17114734831) (lf 107212987531294)) (node (node (lf 128105521160359) (lf 936836692550746120) (lf 128105521160359) (lf 128105521160359)) (lf 12249124497688531386436) (lf 1153056760913527000) (lf 1144021519950659638))) (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 1153049057485979662) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 794719) (lf 3178809)) (node (node (lf 1243039678052057092) (lf 8855274919476792344620) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 104466155454634) (lf 8560118003799113007142) (lf 104466155454634) (lf 104466155454634)) (lf 13282160193960349040680) (lf 3391859)) (node (node (lf 12953329817) (lf 17046683772) (lf 12953329817) (lf 12953329817)) (lf 1153027620231119008) (lf 141303419363565) (lf 11543085091)) (node (node (lf 12550774955) (lf 7674647250169005228040) (lf 12550774955) (lf 12550774955)) (lf 1712209) (lf 2089087) (lf 1080973874818842696))) (node (node (node (lf 110511187370119) (lf 8855274911780210950174) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123407855638) (lf 1062940782262845478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892581) (lf 3506497)) (node (node (lf 10671546503) (lf 109963377180726) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 7674728343549600366652) (lf 35738356244511) (lf 35738356244511)) (lf 7315742763) (lf 3408255)) (node (node (lf 95119098552453) (lf 927843784262795322) (lf 95119098552453) (lf 95119098552453)) (lf 109964384813188) (lf 16443662515) (lf 12214362166)) (node (node (lf 59927477723179) (lf 1153055654153191432) (lf 59927477723179) (lf 59927477723179)) (lf 7583965261) (lf 141304291786944) (lf 6346391613663047041048)))) (node (node (node (node (lf 1106053) (lf 10201333784) (lf 1106053) (lf 1106053)) (node (lf 12819194023) (lf 140748494503948) (lf 12819194023) (lf 12819194023)) (lf 679959) (lf 3359007)) (node (node (lf 5301854223) (lf 7600923341861002149928) (lf 5301854223) (lf 5301854223)) (node (lf 11511056563710617518104) (lf 140750240350270) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7852630117) (lf 3359067)) (node (node (lf 7969822186296669536392) (lf 12885590080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325111) (lf 1153051262549065832) (lf 12819325111) (lf 12819325111)) (lf 69826572574827) (lf 774706000279396382)) (node (node (lf 3825541159) (lf 720654014831771656) (lf 3825541159) (lf 3825541159)) (lf 114912455598217) (lf 16577781943) (lf 1335420))) (node (node (node (lf 2483134469) (lf 92369580261406) (lf 2483134469) (lf 2483134469)) (node (lf 368681) (lf 140753461166092) (lf 368681) (lf 368681)) (lf 6510288969) (lf 3195179)) (node (node (lf 1225023080049508360) (lf 7379517379178834346028) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 33539064487979) (lf 8707628904894762926116) (lf 33539064487979) (lf 33539064487979)) (lf 9003074085041038983332) (lf 3342691)) (node (node (lf 10551960982613777367054) (lf 131955220676686) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691421857) (lf 17114718415) (lf 1144021518340046878)) (node (node (lf 128104447385737) (lf 1098966279136378888) (lf 128104447385737) (lf 128104447385737)) (lf 1695823) (lf 1153056760108089528) (lf 107214866645050))) (node (node (node (lf 10134560903) (lf 10603823134) (lf 10134560903) (lf 10134560903)) (node (lf 133602945163411) (lf 1062937482922655764) (lf 133602945163411) (lf 133602945163411)) (lf 1585320401457315920) (lf 3359035)) (node (node (lf 83572884127876) (lf 900814491796176940) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723839311917) (lf 1153051258119880742) (lf 68723839311917) (lf 68723839311917)) (lf 15638257865) (lf 3309941)) (node (node (lf 352291) (lf 837769591886659638) (lf 352291) (lf 352291)) (lf 581699) (lf 132507057856721) (lf 819749693805658147)) (node (node (lf 12550758539) (lf 1153024867827154952) (lf 12550758539) (lf 12550758539)) (lf 5436465229) (lf 14093884496544365527102) (lf 131954482479180))) (node (node (node (lf 900812293645844612) (lf 1080950779504328734) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107957927) (lf 936842191719497770) (lf 101717107957927) (lf 101717107957927)) (lf 1876131) (lf 3227973)) (node (node (lf 1253401) (lf 12214599734) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 1153035866433257532) (lf 69823350956063) (lf 69823350956063)) (lf 16040943787) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 927847081992372288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 68727329415253) (lf 12482797626)) (node (node (lf 7315234853) (lf 90170691190796) (lf 7315234853) (lf 7315234853)) (lf 7584096337) (lf 3252619) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 6863008534118911098904) (lf 1597573) (lf 1597573)) (node (lf 16040583339) (lf 1062942977795899404) (lf 16040583339) (lf 16040583339)) (lf 974871) (lf 3490079)) (node (node (lf 13892706443) (lf 100067101294636) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 1071971071261786192) (lf 12953526455) (lf 12953526455)) (lf 7852564517) (lf 3375457)) (node (node (lf 2080595979) (lf 139650862661696) (lf 2080595979) (lf 2080595979)) (lf 140200551866527) (lf 13503584177088541573222) (lf 10940039198)) (node (node (lf 2751766537) (lf 738678308946083848) (lf 2751766537) (lf 2751766537)) (lf 8560262142083443769540) (lf 17248985273) (lf 17046683715))) (node (node (node (lf 4630814725) (lf 6862963501421172195358) (lf 4630814725) (lf 4630814725)) (node (lf 925741) (lf 7010510423617259749390) (lf 925741) (lf 925741)) (lf 14564270233) (lf 3178801)) (node (node (lf 3422724115) (lf 819749696624312364) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559987) (lf 8707691955289546227748) (lf 105016045559987) (lf 105016045559987)) (lf 7449927751) (lf 3178861)) (node (node (lf 87971601760398) (lf 16107044948) (lf 87971601760398) (lf 87971601760398)) (lf 106115557171361) (lf 62129856946257) (lf 13087604776)) (node (node (lf 1044928033423917192) (lf 7674584199774221926408) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 100949364644900102929432590) (lf 8389615723) (lf 900827140743299136))) (node (node (node (lf 11208351879) (lf 131951999451166) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 828752502127525924) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 843877) (lf 3195197)) (node (node (lf 2080563219) (lf 94566322176044) (lf 2080563219) (lf 2080563219)) (node (lf 1423205656265465900) (lf 1153024870108856362) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 15638241449) (lf 3219847)) (node (node (lf 1400995) (lf 864791189650931766) (lf 1400995) (lf 1400995)) (lf 46734412161093) (lf 1085498367919587536) (lf 1080958479508570156)) (node (node (lf 3020251173) (lf 8560226073697495678984) (lf 3020251173) (lf 3020251173)) (lf 62128917192783) (lf 140754603131070) (lf 13087244372))) (node (node (node (lf 1138699) (lf 105564391079976) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 846777895753318456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990891) (lf 3424585)) (node (node (lf 10330573028832560988180) (lf 105565599039546) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 1153035866567475262) (lf 69823216672799) (lf 69823216672799)) (lf 68727060930605) (lf 10939990040)) (node (node (lf 10846928731713944436742) (lf 105561438552128) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 5302181895) (lf 16443654372) (lf 12885450816)) (node (node (lf 33538124849165) (lf 103364830920716) (lf 33538124849165) (lf 33538124849165)) (lf 131955422773448) (lf 3318163) (lf 6862963498122637312024)))) (node (node (node (node (lf 1204363) (lf 8855274908481676066840) (lf 1204363) (lf 1204363)) (node (lf 16040386703) (lf 1062953972912341004) (lf 16040386703) (lf 16040386703)) (lf 1777815) (lf 3227941)) (node (node (lf 927828394254614662) (lf 11543347244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953526441) (lf 140753461575790) (lf 12953526441) (lf 12953526441)) (lf 15638241477) (lf 3490145)) (node (node (lf 1319061) (lf 139651399532616) (lf 1319061) (lf 1319061)) (lf 17114325151) (lf 16175194347) (lf 878301993499017246)) (node (node (lf 7046766601) (lf 828750301493657608) (lf 7046766601) (lf 7046766601)) (lf 5302231115) (lf 17248887001) (lf 900827140072210486))) (node (node (node (lf 11074183301) (lf 774706003769131038) (lf 11074183301) (lf 11074183301)) (node (lf 925761) (lf 1153029266276384782) (lf 925761) (lf 925761)) (lf 1007691) (lf 3227955)) (node (node (lf 1220629) (lf 7379535393577343860780) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 1153025969217847332) (lf 855787295844221098) (lf 855787295844221098)) (lf 16577847527) (lf 3285391)) (node (node (lf 104464276177038) (lf 1015904) (lf 104464276177038) (lf 104464276177038)) (lf 869299194305118368) (lf 7584194665) (lf 107213658619944)) (node (node (lf 10994520700901422022666) (lf 7674593206973476683784) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 114363102445710) (lf 1711436586065756268) (lf 1080971125838446656))) (node (node (node (lf 1122313) (lf 7379517371482252951582) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 828753601639153702) (lf 31339772796967) (lf 31339772796967)) (lf 942183) (lf 3244351)) (node (node (lf 10268893319) (lf 9372026947921477763116) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 7674728341350577111096) (lf 12953559213) (lf 12953559213)) (lf 15638012073) (lf 3473789)) (node (node (lf 10773348923201055662114) (lf 1144014369366966326) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 97926681115941660810297348) (lf 1990771) (lf 1144008871808360492)) (node (node (lf 33538124898341) (lf 1153035862943596552) (lf 33538124898341) (lf 33538124898341)) (lf 62127843418185) (lf 17249067249) (lf 139651063988320))) (node (node (node (lf 5033517067) (lf 11274977320) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 140749837697080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990819) (lf 3359055)) (node (node (lf 101715094462613) (lf 12482936890) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405471) (lf 1153049061109858372) (lf 106115691405471) (lf 106115691405471)) (lf 110016824881924623630630956) (lf 900827138058944536)) (node (node (lf 12282306727) (lf 8855365006862502707272) (lf 12282306727) (lf 12282306727)) (lf 57729259970569) (lf 8523800631) (lf 13826023502)) (node (node (lf 103915460059301) (lf 129753110380556) (lf 103915460059301) (lf 103915460059301)) (lf 12544308436063486623812) (lf 3522833) (lf 774702705234247704))))))
set_option maxRecDepth 524288 in
private def p20094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1422123c135134d05f601581a1137e05f41328b5113a105f61b0802b035a275c0d089bf096a0534059818b02a6091c5b9824508b611842b18995000a277401f817d095605cc31282010bd627644c586b70a7e12a21b0c02b031606844df81ad13ae12d431e85ed0c4e0b5e0a6817902f6099402589d1042a2642059cb89016627340f8898a84e712e4338416d829a09840bc81770972012c4ed82191321032628489df0a66151c2a689db1696275a059c0b31316075405a89950056062c0a981db138a13b40b98b8b16d2074c4e382a70572054405b89d10146264410c821113b626fc25c826516d902d60a98b1a8057054c01581d502da2e2401540b393b207d44c5402b96fa277433689cd04e6164c009802b008600fc4c589d5132a02cc2de89d9094e19b44e68b7d13ba09cc2c980130056262c02189d5007e265405989df0b7a27644e481530192157c2b180b5138e274412b832502da0a9c10082d117562712064c66d139a2df44ee82730b26004c015898b0086275401f89950166277c2de89d907fa054c0b68201138a053c5d582d713a203244e380b7055e031c12586010daa18ea16bc32505560b42064cb7d13ba19b44e682730b26004c015898b0086275401f8995016616f44ec8201138a0ff44e4815304da09441538b9f10fd02ce1fe84951392054c4c3898501660b5c16a8325054e274405a85f7016e271c1368250816b054c2af8563138e09b412a40b387fa12541a686590bde180c33786cb018e03241af83610aea02cc05a84330746158422286930bfb03e42fe860c8ce3085c4ed45f78aea031c2fb86ce8be718fc368863089ff139425984fe82e3054c0b844ff89fe119435b86d50d4905c625081708b2719b44e68b7d13ba054c0b884a1094e275c4ec85bd0b2615742ab8885032626fc2f28915064a2e822c9cb7d13ba19b44e689d90b7a14fc4a1427396fa2774139849517222752139cb5d16fa27744ef8bb3008600fc4ea899507fa2ed44eb854d16fa27745d9803f132a010c4ea83fd176a275c33689cd069a00ac00b89df16ba129c194815310fe063c4df8593097a13841be835f0cde19c45d385ef0be6271c32c86cd04e60b442b989d10abe0aac24184ed13892ed60ce887e97672d745d8c4a7175f054c0b8459f843626422c9c4bd0312016c02e859f0b26109a5d6c3fd06db0db44ea405980b2109a5d5c07b029e19542f5862d0386138c27489db0a8e141a5d4c35106d92d765c8866d139a0ca45be89dd13b216f45d4898b02a627545ae8995007e05c25aec3a500620d342de848f07fa0b5c1b08b5d0cb12e8610e89d08d7313fc1208ba10d712ea625089d7033a22125d3c563174b19c42f986cd0ae519b65be89dd1722275424a866d0942129c4eb89d90a7e262c1d2889f03fe27145cec4e7029e2e72336cb7d13ba2e444ea8495069a054c0b6817103fe0814015803f138a262c4ec8995029e01ec27383a507fa070c1b0862d0daa19b25bec15309562df45d289cd03fe05b25d2cb7d173208045d281c7131627645c889d5074a23ea5d2cb7d131612ac0a982a702e2004c5ad8ba3938e0aa44e88215168d2e8636b8638973312ac5c7c15302d92df6255815302da27145be89d909ce2e3c0a78b911316275403d83a509222e625bec9c50956054c10289cd16fa0a9c15789c716b6004c0b84b7d931608144e689c5029e2dc41948b7d13912e7e4c58205139a053c11c8b70973b01ec1d28b9896ab054c5aa4b4d82a62d325cdc0bb16b52e6628086b70bd618b40e14b9793b62e5611089908d7727140c581a1035a26fc4eb84b502f22ddc0e145fb8bf61aea5c9c6d50c492e460a98043095a05c25c7c9d90a7e275c2ca89de971b1adc28046298bde18a231acb8709ce18d4357c4650bf61aba5c5c1d502a600440b98b899316129c0fa89d8895314041d284a913a92d5e5ab89c4970f139c0e04b8584822e0e31286d50c6d061e2418029030e120c014858f170303ac13e4b69931600440a981f103ea27344ec82bb16d12dfe0a984ab0ace05cc009825496fb165c4ef4b7b93162de603d81db037d2dde3138b758dae18ba5b9c0b704892dc603d81e505a206fc5b2865496df054c0b94b6d848a18f42f6862702f12dae31d86d50c8d2d3e0a98b4e86d70d4402184ad06d52da627681d28c0f05340bc45f78bee181a5b3c153094205b25b2c6d50c592d8e4ec84a702e52d8631386d70c792d7e002824896bb1b443374b5b8ace095a0b5c15302d52d66249803302c92d5e15d89cc96ab12ac2b38257002605ca5a9c5ef0d5211925a8c21516912d3e15b8b4d84a2094c009846b02e52d2e25984c69693262c5a3c0a313212d160a7804b02f52d0e372860e96832d045a1897d079e25fa5a1c3e707b625ea5a0c3ed07c20f544c049b9832606344dc44a986a212a41b64b3f82a612b40b94b3d886e044259dc6990d0b1b743424b398dba1a621d4c39f0751104620b84110b992cde0e3822887870de41e14b35933e266412f899c966708641614b31853a10e40884b2f889a04642dd812d0227173430b86a10dd9042e089841f02152cb6034839a96570bac5934b29888e10a42294b2781b204aa592c3e507512c8e4ed853913b12c8622383ef16392c7e22383e5163b10c42274b1b807e05ca58cc14f0556070258bc0bb04a9) (ReplayFast.packedGroup 6 0x27140a780b304be262c03d81c30c5e17b43138b45132205cc4e68097064a117a04bc173139a00ac0c580b302fa27144df80b7035a275c25a825f0ac217ac31b82410a76276c4c580a3048e025a0b9c0b3016e09b40b98263113509b6015818b016605f44e289bf016e06b44eb84b504be15842f586b1040a27644c5853f090e2e7426489d506fa0daa0b9c173016e116c1368b4e88b702dc0be80b304be27140a7802b13a2089422d84ff0d75116e17688ab0a4e0e8e11f88a684bf05f44e284e309ce13a44ec89db094e097c4ef836d8a8e1422131c33913bd097e0be89c509d2276c27389d9137e00ac05b81ad13ae12d40c58205139a262c03d824713a208844c884b11689091e0be89c5029e0aac1928b7082e726fc01580b7035a275c25a817d138a053c0c589c702e618bc2f6862702f22d14132899113a2097c4e389bf0056062c0be89c5029e02dc0d689d7096a05cc31785ed0c4e05e413289d1168a26440bd80450d7a01dc11089db0a7614641d78247013d05ce4df802b016e06b44eb84b502fa27140a780b3031605cc15889d10bde05f44e284e90ae9097e11084a882e7053c0e081bf08c2000c004817b16c2092a05bc17d137e27140a7802b031627240dc84a108b605cc4e3825f02f2189c2f6862f0c7a098c0be89c5029e02cc05a8995016e092423085ee84c705f44e284ff06d905ce015818b139226fc13189d104c20c9c0be89c5029e116c0bc81730c490ade05985171135098e13189c901660adc1d1889a8ac3053c312862d02f6146e00181c28a2f0c0c17e8b4c856f0c8c19489cd056e0b82131c45b139205f44df89c5029e02cc015818b0ac2276c27485f702f205ec5a2825b04c6000c0228991038618b431785eb0bda18dc35e851b06460ca44e689a7040a0adc09a8b230642171c28b451b932205f44e289db09d200ac1718077029e02cc0c58241164608144ef89cd1316269c09a8335013e212c1d7851b165e2dc22fbc17d138a276c274814f0166189c2f6862f0bdf13fc0e14593865209022bac9db0ac308845a444ff80f6262a22fc22113a1116e4df84b913b6117401589c902fa27140a780b30316262c5a4807b0442070c4e8862d064e09840b9c5eb0c8e0a2a04bcb9513a101de22f807708b6271c04b801f002205f44df89c5029e00ac0c58153035a275c0b984b508d605e412d825488bf025c008802b02a606e4250817280ef025c03b801102fa27140a780b302a6117a22dc09700ee00440be89c5029e02cc0a9845b08bf189c2f6862f0386139c5b1445b80ee116c04b801102fa26fc4e2814f016600ac0c5815302f205ec5a2825b04be099400289911392274404a81ad0442275c4ed853b09d2070c316862f0c6217ac2f685ef0c6e1af431f82410a2e0c8c2e38321054e092c2b181730956277222dc17d137e27140a780b30056062c22e845f096a070c4eb862f0c6206b42f685ef1392189c31f84fe812f01dc0be89bf138a053c015818b012e271c1b6862f0c6217b42f786270c7e116c22f84b513ae06b44e484ff84be2d7c0bb445b82fa01dc04b89c706da18c42f7863f0c5e17b435e86270c5a17ac3588637137e27140a780b30056062c0bc817b168a096c12f8265000a26444e489d1012a06b411089d713b614ec27485170482171c1918321054e092c22d84c686db05f44e2814f01662dec0e182af09ce273410289d8812f025c27f89cd005605a403b8023003e00440be89bf138a053c059818b02a6262c258817902f62d1412d80071322094412a82a70586157c2b381bf0442277431889db0bde13a43548465092a0db2258c17d138a053c05986270bda18bc5bd81c3055613a44e889db04422d1a04bc4ff139a01dc0be89bf138a053c059802b0316117425884b9096a070c4ed89d70c5a18bc0d685eb0bda272431b865d06520904299856113b213ac4c580a31322025c110853113a2171c155826105f115860be84ff09e2082227fc02b00ee007c0be89bf138a053c059818b040a276427381c30c5a18bc2f585ed0c8e189c27f825b0d7605e40bb89c90972012c4ed899104422744193828a89ff08144ec802b02fa26fc4e280b30316054c1288255054e0b6415b855f0ace27444ee848f09fe12d44eb81ad13920c9c13088e489ff053c0bd80070c6912a627489da8677269c19d89de874712a44d3433d8bd200320bec3a309fe12845a48219042a27440be8533164613b4284417d805613fc0d189bf02fa2724059818b064e0cf227fc3a302fa2724059802b13ae06e4107821313a2276c193853b1136229c2f2855a89530cd44ef43a382fa27240ff89cd06520804059802b03162d2410c8211042a2c8c4df89d1067b09045c1816c84e705b402589d104e605ea0bec3a3005606b44eb89db0a7605f415380b302a60cf44538557094e13b40b9801103a50cf601581ad13b605f40ff8201139a27642ab898b174600ac0d689d70a761e2c2728487054e06844df814d0166054c19e82cb064a13fc4e8855f04da094a19ec02b035a275c24380b30316054c48986b9052616f4129856713b905f601583a3169206b44eb89db0a7608544e8817d0402071c2ab890282fb00ac0d689d70746276c29d817d138e02cc0a98899114e0aec2ab855b139a129c1928173113600fc19e8124874708645a44361894e)) (q (ReplayFast.packedGroup 6 0x91203ec05713a2002c4e382b1138a0b4c02b89d10016271c15889c5005626dc0a589bf04ca063403e89910432276c25c81790c4a1b5430d898b005626dc0c681ed04bd01f601589b7137e063400589c700ae2744132814b009605dc31286d50c360af412f405780ae00ac4db81950332098c4e44057805626dc0a58057137e083c10e821b138a276c4c881d700fa18c4368861f04bd015e02b80c7138a00ac4db825f0166186c4c886d50442058a02bc0c7138a00ac02b89b6818f002c4e3802b136e085c4ed84b905ae189436a861b056e097a005c02b136e052c00589c9032a0af422b861b0daa189419d89bf02da274406389c5042a09cc4c840c782da274419d89bf057a115c30d86d50016272401589b7032a031c0598b9682db0cec4df82bd08ae186c36a862d0c4a002c4e4802b136e06540a5826102da05e40bb89c508ba146a19dc2bd08ae186c36a862d005626dc0a5898b0146264410f821113b62714274833a88af002c4e4802b136e065412f435f8cc21afc319433b80f6070a157c4390b0616b20afc159173501f6274807c8167012c0a582af02f6115c22e815f016601f2157c14b0c4a189c36a86d70c3618bc0af845900f9091e35f865a80fb01f40e141a78b0e05ce21a84df0b5904762cd89dc81672d9430d40b18d2a19ca04bc14b02c901764ca811d134d016e25a84ca80af07844c54033869a0ff41af400b805626dc005818d137e062c13781590332275c25e818900b6017400d82550ad21694213400b82b200ac4db814b016609bc04b82a7067627140eb8057016206240d382af13ae00cc2af82470c361b5431686a5026a002c03e817313b5091e01589b70296057a019c02b136e075c0ac814b162e116c4ca89db0066087c0b089910c3601f436a862d037d02c601589b708e2130425e89db13ae123422d4057854e015c12389910ace02c44ee445b82b200ac4db814b03ae13a40e086310da2187c0b08033162e2652123c26f02b2006c12a40b1805626dc24b814b03ae01f40df86310da2187c0af4097816609bc0ac8247012e02c2123c0b304de05642388252816302cc1378159005626dc0a58189034e275c246833b138a075c12389cd04a609442af80b1017a02ec4ca803302ba186c36a85e90c5a1a9400589db043a087c4e8813f132201f40e1813508c60034136808d13be0ce4425426d85ce0b94423400b89d212cc0054247805626dc0eb826d0c361b54316824700fa264410f821b13b627442748b18867702cc169c2111691091e01589b703d6052c0e1813509d20aac5d089da816700ac4db814b01661b5430d82bd055e091c0b042af805626dc24b82af13b90af601589b7056f07b44c542af805626dc246859b13ad09b601589b703d6097e01589b70296057401589b7048f00bc4c540b78296125c0af40b3937e02cc05b416393b6031e25c84e90ac102ce3168625005626dc0a5825b016605dc22e84b90006012c4ed899102c6070c0634163805626dc0eb80c78432271205bc9bf02b200ac4db80b704a2095423584770ace277412f802b136e125c153862d0296058c4e282bd057627444e6832502be187430f86d70da218e432c8241018e14cc4ec81c70a11058e3168625038206fc22e800302f5031e153802b136e052c5c389c5057a0aec4e889cd064a16f416940b78c5a056401589b70296004c01380b10176265401980b7048e094c235856713ba125c0b186210d7e18145d680c684c701dc4eb4247805626dc123825f83d6075c5ab4247854e00ac4db89950066052c0e089c5057a0aec4e889cd064a080c0ae40b7805626dc05d8995006618b431289bf0296116422e817902f6000c0258991016e0a9c09a89c5057a0aec4e889cd03d60c940b182038c3e05f6368865905a104d60a581d7037d02de22c84e3005626dc05d8995006602f400f81590296094c235856902c6187436b8639016e27640be81b710ea04d44e284e913b608844e882ab05ca0bc44e68877105e0cdc09c417d805626dc019814b08b2058c30e86d70c72138c09a89c509d2075c4ed81bf0442274415582e505e20bcc4e6817d06720cdc2eb813910b505f648b85a10bad04d610a81d313a2075410189cd064a09042998506816f139c27289c50432276a059c02b136e052c12d826f137e06340bc40978036094203bc5a113bd00ae015818b016605f44e2814f00ee06840d189c913ae025c4e68329016e27441558b7b0c5a17ac31b82410a7604d20b9c21f1321025e015809700ee068c4eb81a1139205f44e2814f0166062c10289d91316139c29f807b038618b42f5863704820c9c051859f13a1025e03b817d138a025c274813593b6087c5a440c98b5210742d84097805601dc0d089c9016e27441938097139a02cc19d889a816f01dc10d8b488017070c0058464812f00ac03b81a113920ca4164817d138a02cc44d8097138e0abc44c82fd057d025e01580770342272419481a313ae05f44e2814f0166062c15b89d1055607040bf862d16fe17ac4ee86370d621224120853b0a7e276c4ec84a709d6032203bc173139a025c4d3832513a200ac0c580b302fa27144df80b7035a275c25a825f00ee053c4c5807b038618bc2f686270d7a05ec5a28045132204d412389db0a7614641d7809e848f26fc01580b7035a275c25a818b02fa) (q (ReplayFast.packedGroup 6 0x1b5e0218b3e8dab2d0c369c69708a11b461cf83b08d8f05fc13a46c38b0e16b235fc379072d1ad6143878a8d5b15b42df405380a6109a355c4a3094a169c21083968d4f039401446a58892261a31ac14f0c6916c622385b089c7111c271460f829e2dc22bac3f10ae91266223860e800b126400246a1832226e2345c14f16f109260a58b58825b11340964177829a05da0a8c151049105ee0a6817a8387053c0e141bf829e06fa0e2c14f03890d761a6835c876711241d9440387f6100a1ffc3fb07fd115622384548b9b112c2e64131889a04c2094c44d025104be226812e8b9f112c2e745cb8896172a2e9c44b0ba50ee622483b8876f11241db43b188920ec21dac449076905760a5815c8bf31a842fc464b8da2192a33ec6d70d15195e36b86568c3b1b5c30e467b8d8619f220cc6d30831159636e85648cf31b7433c46638dba19ea222c6e50889193e372864e8743198c1d046918cc61ad2326c6bf0c991a3e36a868e867b1b5419e45658d8e1592232c6ab08c91a3e35284648d1b1ab4232468b8d4e1192222c68f088919e6348844488331a2c20c45f98d1a10621d0c679074100362fc800c8be317c400646698b760464334444f888e113a4e6c0d90257113409549c98862114622384508013050400445d1889617424e3c44d16551ac621c86b08d3f0fc434f405d853a017228dc1590a35069e14d81a6938b05645ad436586a20d920b7c15302dd06260aa818886cf0d441b3436986a20da21bdc35306f5074e0ab81d284af056412b425982b2096212ac15904a909460ac825084a7056412949bf82b22c5a4dbc0e1166118be188862e860b050c182499581d20c6409f499186ae0e0a4c5c3e309ea2c224c3c12908820eca4c2c01b019d1e2e06a86e38862111c07c85ef16391b6e2188b290bfb17f435146cf86f2109a366c5c70b66179c2e084d90ada16b2365c6510c210e2e1c584268cd719ac37040c78b06177c0634453888e114a360c44d01a604aa34ac3d10d291aee2f680f88cef1b4c33b40f38bde03ca34fc5290d3d1ae6372844b0dc61732354c5270d511ade2dd844b05e615fc2e6445f88be102c20481128d63161c14e85ae8d530c7c2ec469f813a0f0a200c3fb08011a561b883848d27160c2d5468986ae0e022fac00d0d2a17d212fc44d04bd1a1e22682f7164d15d61bc85748cd71a8434345ff8cd617fa341c2890fe519fe372867e8ce712ec29840fb80c201943fc40f381f6102c07940778b4e15ac03b46718d861b02337c41f084a16aa336c3f1078500de226803680570b9c069832b00560592334c2f50227112c089424b8896092a317c0e9027d0e261c4842684ef111c2d9862e84eb09d421282768227044c095466185960caa32ec5350b7d194636e86508cb70fec1ab83fe8c831b9432046498dca1a2420c464388860ada31fc66b0cd118f6375863b8d861a0a319c06301f118be2e6830108a518b617d82db067d113e21783e9089d189618782c105860934139462187d6187e03180008c33105407a461780c603d2307c42f07d61142306c2ff0271138e33286670dca1a84307869f09c604aa12fc25f01a61a8c095860b8cd61862302c587061e09e2301c6d30c8517de07b85ef8d3617b6369860a8bd716142c084828bd30cac2dd81190cca0476372811c806f00dc09545b18cce1a8434f84528b531b9432082668b4b0bb4122c24505a5167e18980088aeb14941de4561861a04e2230c4610c1d14b618b85dc8a57126c2844521865229e228ec6a10d3d146e05d82508a2f034c0b244ff863e01d629385da80e701cc007807480ef134c03b44e38816114a264c2810b5d1306295852d090512c60318382895316e416585c0891b1474290848288c710e4086445f8896117a230c6e50d2d0476225811c860b0c14131445f88a61a5c372811d8c1e1b8c08e405d88720172101c44b0405116e594845986561a7c350866688af10d426c85ae867716cc59482b706031a5c16bc6e50dc50b4e225857f05da173215ec69716510ade225857f05ee1732139c1d109050996188826381d204e212fc43108a5092e2e682458dc61b94332832a84370bbc22682038016058436d84090dba1a6422941c1819a032c014417d86f20e720bcc07d0b8105b636e86da82cb113417381190255058e03e8b2882c3112c2d9800b0b9a04d636d86dd0dcd047609584170b99031e18a85d68167160c2f083010bad01f659c86da80ef160c26684830a3a175202ec0e10219015e3508616806f0cac015c60f0dca1992005c5b30b81002606e8138800b00dc0b04001805626dc15b807d0016271c01589b7029600144df800113ae066412f861b0daa18b431d80570496002409a805c80af00ac4db800113ae066412f861b0daa18b400289bf00fa052c23081c100b900060598077139201f402b800080bb0b4c4e240018016271c01589b7029601741258001018d017600589c70ac6047202bc05713a201744e6832500fa05f431f40c782ca125c08e40b380ae274402e89cd064a01f4101407780ae274402e89cd064a002c4e3802b136e09740ca825f0c3a1b5c324828a80bb01f402b89d10016271c01589b7029601dc4e4825d032a097c30d86d50c762dcc02e4005805626dc0c6800b138e015c4e8826500fa052c12f861b0daa189431d8177000a) (ReplayFast.packedGroup 6 0x179445343559136050c4198373172e0d54326c8d711aa22d446c857f05ee09da1aac373172e229403c889b07420d541e384d90bca10d42ad855d09d61aac285435589b2226c2f280d3086a1ad4228845701921a5c34c86a3084215b4342816d0bfe0ffc1aa839b072e017c1f8864d08ca192644d82db0c91193645d88bd116622c42d9808f0b7e0e9405746499136190e17e83408743237c46e833b11710dce44d8bb51136050c5cb807906e620cc44d80b30742235446688b5118615945a843a1912e226c2f080b30b060e8445283eb11390e861d08b5116861a5c22888a4874322fc4628b290d2e2d0c33f83a08acb2d0c230c69709310dce2f0858302862e5c1b9883f1082115c35a833307b2176c292883a86e7225c06984350bc202cc2c1837308ae16bc46384df16a221c43098061050e1aea1b9c0d305020a7c438806101f218245a18b5111310d762308b2880f301e4452435987fa19721a7c2c90b8101e63f9889b00f20d3c14b841f083a0c0c13e817f16910d3e44d8143069e20f445a8b210d2e2d0c16b88b716a202cc461434f9136050c1ae8079083a111c5cb83fb16521a5c34c869b05ae05b433b85ed069e0fbc27980630aca210c38787111742211406a86b70b6615fc36d864904ee172c1b9825d0a1e0d642b78571070e1a3c29a865505a2170a2b2cb290d2e2d0c16b889b06ba01e420e834f0aca2e8c45d456591360d7403c841d069e225c19d88aa89e720e445788cf067623421a7cb290d2e19fc5a181430bc202cc1f7834f10660e860698b3909e622b445981190d820b8c1d044f396a22304262c30b074314bc2ed434f907222bc5a888be8187109409f407986ba2e5c03c87f2818317842c180b30fee2d443fa83070bad01e65d6834f1146226c0a1883316521a6434d85ed01a60fbc33b816d0cc61a5c5a1825b088e226c14b8587098a01e42fc88bf1772232203cc0d30cfe2d0c1fd88d111c21d7c3ae88cb00c62ce408c85b901ea275409484450b7e030c06080790116023427983a0898b161c44d829716521a6434d85ed07de19dc0b686630d2e2d0c469889b054e161c14b80d307de2ca434d85ed0cee1a640b6825b113a018c36d89d5176e0b4400588a8869f226c0a18b210d2e2d0c16b88b7069e20ca1acc3fb02da1a141ff85c10aca0d645c382d0869f2c8434b8b4301a60d3c44f846585ae2d0c32188cb0232275a1a7c0d311362c8434b83ef0d6a0fec34d85ed0cee1a640b6866305ae2d0c2238bbb0af219241a78bbd11761d3c45e88af0b66018c1b985cb0db603d428780c30182119403c88b088cb15bc2b8838708ca1314326828a977b190c4554bbb854e034c590869b0bda19dc34c816d0cc61a5c16b8b4307de234c32188bb115e2ee62d980630db627542e082d1176f19643258bb691a7034c46888e10ebe1d7403180f5018603044ea807911a527562b689d5070d2ede11e828a976b0c1c2c68bb38bc2175a5d6c89b02862c8434b8b431066160c2f080d3175a046409582e30bad2eb6059889897572ca41788ba782321a5c5a189cc86bb10d41ae4ba38c862382322c0b31155015e322860300ae1ba43214b9d82320bd42dd845e972305fc0da4b4b8bf2226245bc8d9116a190c41e489f917a17e445646b585021ad414f887086bb0d74451468d8bc21a4a1aec8a911362e5c45b87f3114a226c59483ef0d2e1a645a1814310660d7444b8b4b01a61a143a3874b07fe100c01a80c11746227a1aecb91067621c445584df173902c634680b106b92e8e331816d00f12d360478b4d07692d2e2c3856d169616b2123c4df0b5d01e627a85c50b7e110c21f85b902520eac1688079011a091a35ac0610dc61ad40698ba1828620d2422c143108907460e882c2973f023c09445f9823217e25cec5830bc216ba5cdc30306812e5e5cb87fd086223525cbc42d08521ffa5cac4f5113d22de45b83ef114922de14f8871052e0a040a18b910fea20d445b806101a61b8a5c8c7f3114a2e3603086b49717136c064437b86f6109a089c0d902252e260478b1a96b72d6c0944b8796a619625c1c51d08a52e061bc83bc96ff10fc1d54b7d8a3a11525bdc39f08892de621c84db054616ba200c42907ba0d5c2004095812a02640144b3986e22ce25b9c68f17192dc62ef85830b5d2db62c185d48ad709342b54b69813a04fa5b1c57f13b10e861d0800c89af135c2414b61895a2ea25afc42502212d7631d869c96b710541d94b5987961b425abc35507352d46178811913992d3e1db83b5082a2d3622081289697137c5a4c23d10e117e617a86c08897112c06a857f0bf21bb42e54b47876218f42e54b45884a04e259fc0e9063204e230cc67707050e1e1c3838507fa18622f8c3ab087e16fa123c2470be12cee044813e822704640894b39811e1a92598c63b0c292cbe2d985ca96570c643724b27887e172a591c4430b991a1e5a182d70c87190c3434b1d807201b215bc2f7162e0ada58dc37107652c6626386b38cfa1aca353c03d06cd03ae07586a6962f1bb402b812e94f32cec1ff49df8d2e2d0c09449dd8602114a200c4010d0a276e34c845093b316cc2e649d785e204aa4eac4c30b59044e2dd82f1022527461cf83b2937311041d945f58bea1a324c3c49f06d11e2e0bf822a8dcb05fc13e418183022e0236ec17f0371)))) (q (q (ReplayFast.packedGroup 6 0xd5c4844be5873e2ed23c5c30f0f152f8e03486b49663023c1cf8b30869f05b41a74803861e2e52167c2cf10052cc60978b3117690cf6046833c976b0f3c1d94b8987c20e7c5c440c1862a030257dc2cf176917c6331816d0be111362c6831b0bb901d62c6831b00e91036226839f011e0f3c57d8129081a19e43084b6181b200da5a2c39f168916a612185a88a970f142a583be8087010c5b04be186ce01040924bdf80c626c25eec0bb04ad25765ee82f505e225725eec96d05ee25424c3c41d083e09ea1c6c38d130d2f6e14f833e97b313b42834bd7807e033a53ec5bd161d293e5278a7c911716e42d9888a949f293c07889aa97ab08f444040e582fe09d413e80e504ad2e7e0698b9e97a711ac23b85068d43178c3504bd1879611425e7c4a716dd2f362558bae9797071c1124bc9810208aa5e3c06312952f1604488d987e22362246c48d00e9140e281848297870c2c03a4bc187e2155a5dfc303067d2ef61858342875713f404383aa95a70fc456945f781aa17da5ddc30511e129e61ee835714f211425dcc3c1078a0de41fc4bb791ae17725dac4fd0b892eb620e841f09ad2e8e165802a974308e41198870960f19f435e4afb873e023c0948b31076529465838a5107fa2bea5cdc527063608aa5cbc315172b0b743874b8783a611a45b74b8186a6109a5bac15902aa09ea5a5c2ef05d221225a2c3fb0cf12b4e2948b808e3f0c6c2c680e105321b9238ec71d0e3e00a246cc52907850ade06c82b6917f0a7c569486585da21921f4c3e911b1052e2d982d2800b052c002458981ba1622306c511117e173a2ecc5b305de117a2c4c1450c1912362c4848d0bb111161e883710761103e5a1844d0b72059408c840f0889236e1cf88da96730d4c21c8583084d1bae2dd86ea8a430c94290442d886210b43ea475b8bca0d2227cc9c10eb61f4427c87e0872315fc1c849c1938213d427e875893831f3c27b87548d430c2c1a3468d854210e4346419f833e1a84551819713812cb617a85cd15b7105c0954ad389b606e20fcc0610dc5056e0ad81e503f2077a568c1d703de2b4a562c43706a20d4c26e8b2c95571634555464d86a20d4c3264ab388720d4c2c38aab81c2109a553c2a108c5276e3dc83570f75275e3e987cb06ae1f624eac5df16d91afe1f886be89af05fc187827c89a3134426b430186021ada360c44304bd148e0a380788a3f148c28f848280af15fc02b44bd82ae074c23c802889430464360416f894206bc01d816e835306a425e49bf873e16cc375494985ea252225ec4bd00a301440c444e789ce070a089c57f022526ce29d8240931f16cc22f489385ea224a432c2f705e621924bec04912f926161308606930313a40e1497f85de222a4bec4b902f525ee29988d68097012c470c4b502f5237e34b862b88521142135c6910c5500be017815c80af036417b805704d5237621c85ae80e310d421c807091b70dc41e883b291b323644be83d113010fa61f183d707d225ea46cc3cb07ba25fa46bc4eb0a0d235621783d108a1234e21784508dd70f5c288849f0b961024209845116ba0ec224fc6eb0dda18ec28e83b1080e11421c8c42f07d219521b4c03d093e0e441b4419f8332064c0cf89b283cb07944698a1303c6281a469c1e911a5079650d8abb03c22b520efc1df03ca07dc55741df942e077c50648d383f62aaa468ca0f03ea2b12158c2b114e5233e56d81db1441233646681dd03ae2aca466cad103de2a9a464c4a7171d20ae1f283ef10551ad626e86b4918b0f8c228435586aa114a461c8c309ee2e52461c92709f222a23a7c74f0d3122fe21f83b08b8316e42e0475787d61d5a45ec43108a522ee33189da917316ec32a435d86ba273245bc57f04ed038e0718138916b0e7c1da48af838e0afa44fc1670051211620f856090870c345a28841861a175a09ec30902791c4616c8710907f13d42dc85c2907b027409d43a1874204c241dc50d10730c2c2ed480584321772401c4fd0b851d7e401875f11e9200e401890705e2216a401c2f305ee21223afc75f11c51ffe3ff81d703da07ac50947ff8ffe28140f88aaa8fff076c0ec8a068ffb003c4c247f989562dba3f3c011003e033a3afc2f5108d1d761f8855a8eaf018c371474f8cc60eaa335c57f0cab195422845f78bee2c7a07bc0d501ed002e335800a8ad315a44df471185fa1c3e0e382c28d772dd431c46b993d202a44c746b586f20fc41ce46b385d61aae2d8832a8cbb0a5c2c384d48cab1ae434b464d886a13641cb4649802201b22bac081005113ce04e83c489971acc265436189da0d821d0cb31076d0dce59483558d0e1a5a060c5270bb101e644d8143172e01e41aa87fd0ffe200c40087e70bca0304402833b0fea2e7414b84cf0fed03060608b430d2e114424c83d90ff215d43fd43559136050c419889b00f22e5c1b98355074213cc45246258bca0a5c5cd44f3914e119445584f309321a5c5a18b4a89e72e7445f44658bca0a5c26743a19136050c419864d114a034c44d8143074213cc2f283eb09321ad434b864908ca22f45ce88ac899f0b6c321435586e6226c0a1807906aa0a5c2c384d511b6133c42044d58bca115a267c587052e133c312845709a918962f284d591be2e7446344cf8b0e0a5c21a82db0caa16bc22b84d5099e1d5c3ac86248cab) (ReplayFast.packedGroup 6 0xeda231cc5108c6116406580cd0282037409b87990f2a02523c0c39f07551df6591862a88c71df41ec8459019603340a080dd026e1e0422c80cb019a050406e8137001218ac34b82d705c62cfc1898c4f08c61adc3b844638852171c23180950b761db23bec45901960334635814101ba04dc3bf877d01291e063c18781012901de2c1807688c72cfc04a8c4f0cd61e5222cca8108b2050406e84630546314448b8c738472221a22cc0dd0282118c1518c6b08b22434638c23910f91166004831318e2116447b83d9028201744728c710d6e1bb428e862b121d11660a08c71024a050406e800908c60a0417182c907b2116422a4c7181ba050423182a318df2444636c239110131ae0a080dd013a04da634c5830bad31960448c6498cf01b40004c6189be3182146c0d705193196189813e96b70f3c5ad4c638076042a5d9c30b17652e6e1ab8b9a985b046412f43bf985a0efa25dc467097615dc2d346cf886a1b3a630c4350739317e0ac815504e9070e25c84e90385131e0a0813684d705ec13584c69883126c2834b3d8b0e0a7421c8c4080d301a459e480596721f0a260c17f0982149c40240f381e6114a62ec859059621221c0c3a70a6a0e0262dc5390b89037e06f805296d7029407c4a7d94fa2c4a1d0c37107aa023c1d0428d851a2dac0a846d18cfe0b5c36884130b95316614b858704f1315e218827698ab0bfc0a1834297072e0c37049c586120d120afc30902860cfa087c07d08a1004e2c380e1087230ac5bc827d04f227140af8183002601bc0874c2382fe2e4461181b88c0310245c145738c0215ca629c29b17dd198621885b10cc1314618f8008974b08842ad4b2398961a5a332c6650b62138c16b840916452c9e18c8c5095030c24004406781be019c59e45a5850a1692061c0c30bb9186621783710c3129de24d80c88ac70f2c2288b270d2d02c61a680b08a432a04290832714ed079e17e81d283cb160c2ed403387fa2e9401941df83ca077c0fe81e7140905462b18150838705ec00181c28cc30a1433040f7850a03da319c4330c6520f6184883c98a303a45b44a7582ea08aa158ca8f056229d2616c43507f12c5629d853f16292dde0088b7696f70bf45bd4b77810230b23a7c39f079613d43a78454837f06fc5bb860697632ec4104816a8ac3051406e8560989f1da43b28094989b0c241a3453d8a7a14ec582413d81ba051409e413182320364178813097930f941f5891895772aec10a8206957700fc5d882150411281e55d8a0696672f240e9452d966614b24c2c18f1309303634b86a30c9e18fc159832b0486303226bc5870536135a625c67f05ae0ed2615c4390b552df601d8170956b2ad40c98aa0957707bc0f581ed1435281e55d81f3140d2aee50681f1157509a62bf826896f70b6419f4b4f87ca1152362cb7d0d892c9e2248b7a8c7b16342ee43b5876e0ed42098b2687730f645a78c2a825b04bc0968415082e110422183b90c7a174a36ac3d9186e1b54623c697188d0d2614f83488cc30b943304c498b06177c5bc41618812058261cc2ef18712dd6070858716e913162f0858309892dd614e8b7498730b5c5a18c38988f04bc205845098831ac42d5849d18812d3e33f8b43169d1b5630a86d50c76101c1db4c4585de30d22c5c429080515ae2c5856a870f10cc1c34bc38b0617845e14c4380e60002620c5670aed0cf6045833c965b046416b8b430b762cb246fc3d9186e237a61fc52f18612d3604783d9186a115417186970bba2d0c33f850d169930f634388e498771a1c615411d85de047261cc12d025e110c2084c3787b2304261ac3d908aa304434b4c3387b21152352c3d9011e10bc24c83710d2e1b5433f86a498630c542ee4adb96860b5c2e785d108862b6a617c567095712ac2bb4c1585363052616c2091762081a503c1f5140d30ae34b8454985302ec5eb41bb89a206ea2f7c5ef01e9309e2518576984b16cc2e14c2380761fe2610c5df0b061a4c2d38c1f89b60a9260ec52713a91b7626d86dc8d6710c414286b2850f01841434c1b87de2e3260cc51d1179305e21883548d9b115c21a86cc982b161c26d8bad0b59304e5be86ec850f0a1c07c46438bca0a5c3214c118cfe2d0c04789b9825e04b420a89b8981f034c0974091812214542fa4c0d850209e2605cb95113525a61f7896898130fbc22842998532135a603c2cd09ee30162dc845300fa170a365c5b909ee1b2a577caef0b7a2c22601c18504552d3660183d91699195e32b8626969f023c5a74c03882a0eda402c805044930061ec84510d2e2d0c33f8b5a96bf163418385da96b70e7c0478b5a8c330f4430c88d4883b10745af4bff898615125d4c17f03652a2e2528ba894ff2a2c53f4bfd80be06e2545c329151525fe173897e96b30dc446986970cfe2d6259bc30f166d2fee17382ef120d2fe601f816a97ef0364175812e97eb05640aa827e97e706444be4a818a422a0215fc15902ae0afa5f8c03f17992e6e1b883c907052066178825e8d970b342e146c98d960ad2347c0d301b22062300c68f0d9113060bf8b9a818b1804062444d898211325f7c17f0b1a0c6c13e4b1d8ffa2c720d8c1b11525186630c869a97db149c2264beb8a5e11325bfc4fd010e2dfc1674b5786de2d5a4e8c3cb13a12fa617382eb11c5252617b894897cf)) (q (ReplayFast.packedGroup 6 0x10342f0858308e611b420f830d0b5e03b4270424780c6018439e40ed80d210341d081010b061784076830d083e16bc1ea866f0ada005c00e806d0efe0f6426d83f7048e00041858b21085a0d0434c85b9069d0f562868017003a01b43bf83d90dfe159426d83f70002234c05286970cfe0f522b2c47308da13865e184e0861b03440348017003a0404036877f07420f642068281053e0c3437f86f500ca1582186c1f90eae1cf2123c3f70c3e1f1a080c40d0bc2160c21a8b810202091c3c6823d0e6d03b6013801d16be176c18680ec848f10d412343a1881a160c03480f10efe1ef42f088410741091e14f8246820310d41a8801706a6135426c829f02020e6a2b0cbc318fd0e862f0858310761ca438280d30232023c09486150c760e841ea87c50cba2c8c3ed823d0e810e86382872901a604643d18c7505e210d41d087c48a0710a453c442d8e12018c3e444178efe11e423985330a2214c41fa8b0a881b1dfc07887990f0e0f645ce81450e361de41828768880b04645cf43db86160d020efc5830bc220e20adc15b03bd04b62818aad03b62822034c12d08fa01a43bf846d0aee1a3454083db0f0e30d438d43db85e20bcc397412d80d203c43bf87bd07b204b439180dd100a16ec2bf82f30f7610a432a414598261ada096c7bd05e230d2034c0f100d22acc3ce406980d20c0c171877f002e009c011801d082e1e8a034c12d05421dfc00b8027004600741ed87a307b201a42f28c49158a10343d3879f0e3a0bd42b240698efe04b41ed87a307b20a8400b8479004e008c239801d11e2193438e8561028a03743d3853100d214441fb8a9687b70a8407086e484af17945bc412d85420a9c23e8027025a17941ed840d04ae11cc00e873903121012206c145189910163bf8017004e008c00e809f0e3a101417a8bc30f4d10160478a3b031e28da1edc12d0bca0a843bf8017004e008c00e82e306061e8c1ec83db084a037422b871d0aca1e7a1edc3030f460b8c3bf8017004e008c00e8b390f4e16ec3d0840d073e0f642248119011e1a0460084050cf104b621c82a70efe0d4c21687db0f460f6c5558c810c021f7c39482e3025910b6153842d0c0223c411e87388c9b30d41dc82f50a1a1e9c2f081e48c030a8423e802704af03842c38256885b0b8c3bf8017004e008c00e8303082f30d4206c3090e390fa62f282a113790f46069840c81e31e1c078871b05ce30d43bf434b91aa0f4422a40f181e20d2c12f86f887a31bfc1e383d70c9a1c1a1a5c0f10efe0d2c2dc84630e160ba4381870108520f2c1cf8bd10cd6195434b86fb08260c6433f86dc869703c43f2870915661e9435b86ed0a3a30cc3bf425f81ba2ce2078c3e90efe1f5c078879905d2097c2168289050216e41658c8505d20d2c37887290e1a10c4229827704061a5c34d84170afa15ec2b682d70cee17b40d385cf19121c94289872b07a205fc26d8bfc885b0ba416585b917460cac12587290767180433340f187d21f5c165877f07661f7c3ec87d30cc21e9c6408435191a1f2c4eb845b080203c430c43b38efe1f5c16585b906a20ba41d987d50f9a16943d18c81086a1f141ab8319167e048457143b385d210b416585b906460d2c229866104ee1a5c34c869b0d4615e420b84130afa15ec33f82d702da19dc2f6863f0b9e3224195851305021a9c3798c910f421b341e5839f0f3e0ecc05283d08d4f1a8c31f832b051203a4351863f06560a0434b867f06322cac606813f0e7e110435347d78efe321c64785bb05d21cb421687dd0fae1f4459483cb073e1a5c33586550cfe1e9420983190dbb0ecc0748b3a89170a6c36e43d186e20f4434a80f90706122c1448b1899231adc64488f0991f0fa43f24c8d85ca1e9c11c874519170a6c5954c898b7614442e74c878a2e2d0c34b878716521f5a1f4c3e905ce097e08c825f0f0d0fa61f4871a990b005c0138023003a321438e86610e51321616582e7023200ac12f82850f45320e08c835c98ff0fdc00043e98f0e320c2c180ef002e007427f8c8518fe10d403683f707d2000411f80630f8d321611f88f089ff160c27f4c8399061e4227fc5df09fd320e330878696fb06bc5be4c818b0e31fe0748b808d2b10bc34a450383da075c50a435f8a0a140a0e2c2f906be071263ec1ab179931ee051898898f3114c20489d8829b053425c86ae8efb144436844b587ae14443be41bf896a06fa15ec9b9057912c61ab84b0898f0a5c1a343b581ba131a096c511076a023c0964c47861204ea595c0e90b0e2caa30bc4330c2d1a9e0448bb480830104353810a80271ac426c8012937b0c0c1a34565811e159461b8c46936b26f40c689b498ef02fc092427384e608a212bc25704f131d600e802701da2e02563c199158d2ece2c18bb286cf00e4067404180820d9a627c431050f03541434adb87ca2e3236bc1d50dad29c62788a7084d700ec0b54101809e04040354049896a0124135497f92fe20ba527ca4f0216203252aca5513e6075c4f74a5583da076c52a4a6b95b607c40ed8a6a95b727dc0ec89f294e32b6c0fa81db14e12b6e4ff81dd13e51b962c386e48533038414c49b985de2b6a1dac60b0dde185431d808f0a220ed2340c6810c2226e2591c4350b0e0a6c12344598282037409b8459019a032c23187870f0a02521eac37107aa) (q (ReplayFast.packedGroup 6 0xb6c62a430d8bca0d22167c20106c1097e01d8c7c8123144c048424989aa1b320c3cc5f030d091e21885f683730bbc4a44185828e0a5419f40dd830a09f2061c2490322063c4da409981320b7c0c5801105be06e419680c303a613bc27683390132091c5298acf03de0372123c339031a29720dcc1b90132091c124ca53032a297a123c18d031e295a0dcc09903160b7c0084033892a00ca0ccc199031a063c55a419983320654563419995420674551413d905620b41f388288187020409d4011971e05ac234801103a50266061830901c6311c04082df013212f414f813d036a00ec0dc413d85be0c2462380c3013a02040718099097a074c23484ed053e0d1c26d8b2b09be16542f083f706ca2d040cc813d0076091c46188a709fa250a123ca51149d066649388e912462464492892911f616e41798390827b0fdc09e88a9114a22ac45389bf114104f6043813c81870b7c4388c470102074c27682190186179411b8882818702740cc83f50186220a115c3cf0f01066604e85590aaa13641f9413d941607bc51340dd864629a452589f114a6299c12484e50a72124c311861d0bf618e42808241074a06640cb8a6114ca0da44cc40c3953e2a6c29b8a9c81670c7c297809d018501a63c380690efe008c00e80dd013e02cc09e822b0a1a1dfc1ec82470b06177c2eb82e30daa1c9c45a8b5d1865091e286877f07b20ee4393872d0e5e16cc12c422b848e1cb43d989d50fca0c341158c450f81091e123825f13aa1cba12fc2cf07b230d422a86990cc6097a186c2e318690b3e3d680c70fa5097e171878104be0b3c175830d0f362fb43da430d818e1d8459b87a6859f1ea444d8b970f85097e5e182290f6a071c3b04247827a0f642d98247186a115415b82e305de1a5c34c867f0cc6097c5c482cf0452071c3d5879b0cba1ea212fc25f0f590b3e5c487810ea61d4432e889a84bf30d417787a108ca1ee2123c47908da1c9c39082470e26142c27e808713d504f61ec808f0e4e1c8439680c70e5e16cc09e82590a1a091c389878109fa021c33d8a2d0dbe1794167872284b30e7c24f86d10b961a5c2048450827b023c39683d908f211b4285813d048f071c00b80270046007459b82290e3a0b8c5b186ed0a3a30ca09ec5490a8e028c51440b381660fd400e8023013e1dfc1ec847908da141c09e8583048e290412c8b4d0e5509665a6872709ea1cb2123c08f0e5608fc391413d88da11e428383f5003a008c04f877f07b20d2c12f85e713162914047872a81670fd400e8023013e1dfc1ec806908f211cc09e80b30a62091c04787270e561cbc4df872c848f11b423c850707b2290452184f90a721cac3f187e10b660adc59b88f0827b11b423c85070f5a1ecc39087b1011e13d452040dd81ba04f418682470fc208dc38888a8848f03743e8813d0b12037438485e505fe1dfc1ec89c90d2e19fc12387a515b609643a1430d81ba1f0409e80dd062608cc5ca88a884bf1f942f384170fc104f606e80690f650376034877f06a2005c1a9801d01ba0fd418687ad0f6204f44df87ab0f6a10d41cc839704be137c035430d88da11e406e850707ea1dfc1ec830d04ca2a544e0842d069e179c54d442d85b22a142de8b7b1536165c54c430d82860c3406e877f0f721efc4df874f0f86021c18f8c0a861b11e406e83f50efe0f64239832318661a64331816d085a2dfc23085310bce0c345854461972e08fc3ac442d8f9e0d2c5cb82370ea90d2e3e785e7082e1f4a06ec42d0ef21dfc034842d08c20f6427f84550d2e19fc123869b0bda1a6433182d706a20d4c270878101ba0d2c21884c10f4e03541428adb0c6603e43a287cb00be136c267c435073513061ec84550d32198c3c0839f0d2e0b5c33f835106a611cc00e85b302961b443a8850d038e0c4c11482250112062446d8bb509b61e7c20a8413086a315c1cd805f064e1b8a06ec4ff0efe0f64239801d01ba319446d88b50a1a0c4c267814b0ea213043cf44e18fa6052c3d044cf88e600743b087cb0983071c56281890449091e3bf83d9002e11f4236801d190218bc55984350aee02241f9806d182a0004123870111b61bfa230c7ad0f5230cc34b869b05ae19dc3d7842908c21e6c6408ab3086a1bf43d58063173511860a584ff0f6910b6034842d0f5a1794034830515022f0c3cd86fd0f6a15fc56d8c570e760b8c12cc29f04b110b616d840d82860f52115c22b0bca11cc00e82db099e190c14f818887ab17944e243b7885e22da1d0c5110afe172a09ec0690f621dfc1be83f709821bf4230837107b219fc09e83b70a220f543da87a9085a103209ec2d70cfe10e4044808f0e42097c640813d0f6a1e6c1d087a889830df41ec8017003a03bc0318c66885b30cc34b808f0d4a30e40688b390f69103612f872087ab143428881df0f690e86176860c869f071c18a847d004e0d3a1a5c70906961bec385869707030b5c0a5434f84aa0b1a09ac1350b850c363c685110f3109660a1834682030b9464140f187ae18ac34d86770d32198c2178371073e0d5c1c08b5881db0c6c2c684c080d303c43bc80ed00d21be2076c0ed00d2005c00e810100da10342f0877f07420f64153847d004e0c3414f8bc306162fbc2b083f704b2018c3cf8af715c2097456e430d802e0074036877f07b2091c2b040ed8202) (ReplayFast.packedGroup 6 0x124c22886e50d2e0b5c35b8886879b07ec1d4c711053e220414b82a1053e1fbc43a8873076620ba0fdc1fb127e0a5c37e82a103f6204c56d892684d7254c1d4882083f707ec11e893c83f70a5c37e826b079a16442188c1b0e0207ec28f459185420f340a1829f0dca0c240a1813901ce04ec07182df16ee1be437b881500520bcc2c880390d110f3614f82970e220f340a182a10e22207c40d8701104626fc41e881c8e03050c372c5e1108509ae15082970e220a0411e88f1102224f413586f310cd09ae1d98856832f0f94372418d831a065c13546ff93a602a4510418d937606344e146fd847a23c237dc061015d1bd651685bd146107e61f281f88de701842fec43101a617f445e45ef8862034c2f788bc8de32cb434388e28dcf212442384ef10b51b961f7886e8dbf251434388f08dbb225c1aa88aa897f15b42de8bff0b590b6617e82d886232fc425f810a857f0c4415f46d58d3e24320cfc5a1033d13364d880a914050f3648188751836238a16cc2d9068107360e682c287532b6c4b24191879a1df2029c19100a5024e240809284e70f3c1d44223844609ca00dc4cd0035127e14b849e81cb0c0c07246cd89a216b204ac09d00d2025228fcadb130513be4ee86b680a3063c028851e89c313bc27041e38db2078c37044c78bca131a365c5c50d9315b4337428d84720a32260c2f10981058e0b186ca8c2f2e0c2e043fd80c60ff430b407d969e01f45a783e50d32198c5bf40998422026232ac65513191ae611c88848d4b18440de86510d490f86219806307c22642357c58701c20a7413d46ab81462922353c5cf0ba216cc2dd857f12a51a962dd82b48d1b12f41cb41d982320762344c9f90152268a340c8311126222233dc99f015227d20dcc1b910ca217218ac4f518490b1e18a82c68cf3075417040bd817a0942324c03b175d166600c864880df136c26c806e8b23050c09244a3894629da084c37d07f1014e29c8108809f013c02944bf80762f321c5c5910b320e2c06f44bb807e0492238c471097e12ea335c0eb04f5199e2c382a480b3020404f805500b101c63fe807081bf01bc039843901bd015602a809e83872d940e14109970a2fca081c10902060492332c80f050a23ba32ec23f1221019641280650fe10d0e1818297068507662dd81db0dce07622c7c1ed14b109ae0c88aa482d709ac0b5803f021503762c780dc8acb2f9c48543d3822624121b8c06300c222321b6c3d3086615fc288837106d913ce2f28340880714442b2425987960962019c0350065066e0a9819a872307d41c8409386a613ca048c0930121004e14e80128377100c0dd465b8d72029463d43998a5224ca139c399180609ca32ac0a313250a3614682b287930e7c1e444f388da11f4279457386a615ca302c113120116161f28c3a84e70e6413943c987922c6a2c0c52513a9088e0aa815704450f7621b8be285770a74070860485730f74344427985720aec13c435f8b0a16041af461990e61adc43a44f3873213cc03443fd87fa1862326c4d9086a1afa200c401123d190e28985150d5d18ee4a086b711dd151e1428546870f130c1c342998b0e0a62317c2391105187e189870e86030c04594440382aa054c0d9400b8016100a1bdc58701c20a7459e827881b7293454183fd151101de18b82c680370a7403484390bbe160c26c859b00ee094400d80db06f5185606a875682f305e4229460d8a7e2a4a1edc5e107b5180606485810aed17ee59686971812102c20486688bef0ba416584488bb70a742c38c2a8b2b0a5418385e3068d06661f78144831f063c0cc4573878a01a22b2c3d7189515862c185dc8ab30f14211813e84530274114454785da10c4355452d88620b4c14280d50dd21bb42f6851d01f202b4228444b856e015c0448175044511262d984310406114c13b86970d3215ec2be82d702da173c612848f09ca15ca21dcbe50752101c45d43a997ca2d5c1d4436d968e10ec22541d985ea32220d4c47b08de0db20cdc1570ffe081c3a440f3886203ca0cac1d915ae07c450c418f831e11240d48195031a2b220c7cab90336063c4dd81a91549147e2248ab9033626ea224c197032a272a1dec353077a01a21ccc52900d2147a0edc449168907660ed81d9143907760ee852d03b60e62296c1dd15aa07c450b41dd83e607d40ee8a12898f0c0c2634501982e221a27cc03b02de1fe4064449f8a02127c13a8b5509f114062c380c90b5e2d5420f8c5889f3161c337827c89df075c0f68a1889c72b4455481dd156d138650781db1561130608c86c916a1127e0d18b6683df23440f781ed1459125e5f88b7d0191124e1f783e5112911ce01f8bdd08d62eba232c48f16e507ee17988b683d32c7c06989de83c70b5c28e8c7883c307840f18aad03d228220f1c1fb03c628520f0ca1f157a078456c446182320b9c271832a8527269c05489fa840b16cc15b40b5894e081405a410f87c6043c41f40e5852603921d9c119103109b603e85be849709b45f48848832716ec174832b0766092a025c1930095025e24b8096885b12e4303442b833a26ca20bc1ad02e100f601e8a8a87ef0df4039439983b2286a1cbc39703da07d40ed8aae872f0e4450681d7142d0e460ee81ef14090da6215865a86c330e434b434f85de19921a5c3170a5907fe0ff80108693))))) (q (q (q (ReplayFast.packedGroup 6 0x22e4548067028215b441988a50852114c34c868507fe16cc0b685bf09220d342c580350082226c34b82ef057a30e42ec827709ca022c04681150afa15ec3a385f4833f019c0a085c7114a10a436e883280cf1fcc033810d914a010444d889701f710a4229869b0bda1a5c16b864105da15fc0c085d080cf019c020889b19162e82033c14900830c8c2918041113a075c07d8295086e03840868067033e22943a4874d03822e7444c82db05f6073c16141d783ae1fca0f5c42904d9075e452819f173a03ec44c82db05f62f6c438806118ee17ba0cfc0fb060a20ca07dc897114a10a41aa8833115203ec2c4819f0d2e0b5c44b857f05b62cbc0eb883d0ff614441ea880083af225c0cf80fb05fe1a6c2f682db114a2f6c6278870833f2ca445240fb81f6229444b819f118e0dcc41b81d7107a23020ebc8a507b222941b9883715021fdc5c6807310e1067e44b8301114903ee45280fb115a17ec41a8309033d03ee45485b301f6229421483ef06e6114441b869705ae20f41d088c081f715fc452842905e60fbc45c4041914a0104227869705ae03ec0eb88990d6e225a0ebc2db00820bf45ed8b48833f04ec41e8089096a22ca07dc0fb052e18b207dc305106622945ce889880e7179414f8c4c80830df445380410bca2294039830d053e2e2c16483470ada22a4171820280e721c403980fb13610106453819f114a0fac61d837d0bca0a840208a9106ae131c458419f950220ca0c6c19f0319065e17d829703a213445c84185859611820c0c431116e0354142854704d21adc07c82d50cae2fca0afc3d90862312c369413d8a7a2c442a18b0a825f29740eb8a7281eb27dc0f589ee81cb04f418280e501ea2162072c13d01ca0b7c097830309e5039609e830501ea215409e80f5060a1c6c09e80f5060a215c09e858701ca04bc0af83d101ea0c140cb818503f620bc1fc826a81cb04bc16f83030e1e317c36380e50302093c5e98209041a072444f426b81de062c0308c4283f716cc21884530d3205b42c3884f09ea16fc2b68173047a20ba0c2c30510b5057e09e80f5060a0b7c18181850fd103d607a81fb127d03d616f813d060609ac0af81fb12820ab4387812f05be0c0c27980f4855b04bc16f813d03f60c0c279870f0606161c1568bd512790ab636380e50ace05ca07ac93d01ea018c48e40f58b66034c48085f905ea2cb4334860b0cea182436c840908261bbc07a85cf123a24d41f6838306b20e120afc15f03f707ec1568711173a2412156c1fb07a2251a145c57d06222cba0fdc13d07a20b7c0978303030a13cc15681fb173a1c444818b9d0b6622f434c816d01a6161c12d812f03aa0c8c47d84f5062a16fc168856d0cb2192c11e8875051605cc3ab88f883f704bc16f813d07a20c0c0c284f3055a1c3c4a288bd0d3a19c434c816d0d2e2d0c2c383ef125213d448385b90232101441f85bf03d224cc04481fa855b20545ce870f101107ee5dc850d097e106c1df4199855a158a0afc333027a0b7c0fd413d82be04f4479813d11de04f416f812f03320cec21884530d321a6c34286770766179427982d905c609dc2bc841308ae0f3442f83eb00c60e1426180c90ada21841b48862879b10c45ce8bc712960fac4a6838306ae253a1d9c84711e217ec38888e286770b7c097833b11e217943ad82d9028e1fac5ce88168677211c2fd88e3025e2dec0a38806833304f41e888f4827b04f449f815f027a066442a85b305be181417e81c7115e090c2254333828e203a0ccc13d07a2250209ec15f033204f442c4199827a0f44388819902be10c43734199827a0b7c09781990eb6051c0a187e88333057c1998711027a0cec0a387ed0332204219dc2df025e0cfc1718b630dda147442b83ef0c56214a199c13d07a2216c2318814827b04f41e88711182e0ecc483413d866604f41e883cc866704f41e882df025e0cec3ad814706650cee09e83d106660b7c0978147067e0b8c1e98b9d067625a461d43d39276320c483413d87a204bc5bd82d9028e179409e8c3b10290f361e9894686670ccc1e643d185be09aa1e7c655014a02a44f6415f85be04bc0af43a9928e23cc60b885884db13d413688c4868b18042d74311896e106216cc12f05b109ae09783da83f704bc5df41f988720c4406485ab16fa1072097c2df03f610341d4871105020a5c150812f03f209ac42c893f0d1e204c030843101f218245a185f916a2257a135c26b12d507e65e181fa825f07ec1a28bc3025e215414b82a107a21fa2097c5e505420a5c3888281025e16e4199806101a607e44ae84a10c26182c49188ef128217b437783cf0afe18cc2e9892d123a143420341f981a607e424982f512510cce407881505ea117a097c3330bca0a8414b871105020f3403080d30de625b44ae896312a20f3c4b38529025e18243198961080f13643ae412f968619040978269011229d21e7c0d3079e30445988609080e03e21e6c3cd101d0d160fd82a1052e0b7c38883450fd221541e8c84715b6213a1a2c5e5068a0b8c150829705022f0c249880f01a624042dc81190942184c305892311de25042f686ef07a215fc31985d3125a247428684d90cda0fc45d244938de6117e1e685b90232117c40a43cd9046205c2c2881a83f71c4414b82a1053e07ec1e688750fde21cc0a188810862) (ReplayFast.packedGroup 6 0x8601084590eca1bdc330878e80ef01dc058879480ef1e143c780770e2e055c0a982ef0336078c16482dd184a0e4401a40778f1e1e140ab815900ee11643ca86f70b6610c4229869705ae0b4c3b2806f057d042e11f808c81ef0b7411a80348163055c0ac82c6811708fc04540af85ce30b43c240258f2a02bc0128764815f116437b85bb0a5a1e12012c0e90b0e0c645fa40218b1a05540ac831d01d209fa00ac0af01620cc4072815702aa00540d48224802b005c23d8025015e02c419c8015004211bc23f8331030e039401a815702a6056427188cd03c209743b240b182a6039401a815709c102be072803502ae054c3ff4093972a00d2046c93d0117022c4a2808d10ae024c48980af102202c448185bb0a5a042a058c0931226022c4a2808d10ae02bc4088431062602c447882ed0a8e03542bf82850592114c16085a90d2d02c60458945011a215c04980f71225022e04989130116215c058810b91e203de645862e8163250c0498913015e20443308903046603ea045c093122602bc408808b12060b9c61640af8126244c22c8857011a251405880af11e102c638f862e8127024c4a180b110ae2eec0a188110862114c34b869b05ae17b4627888301ee17844a28b630d6e0b8c48182db17b503de40880b110ae2eec21884530d3617b46278883053e050c07280350692240c2778023128a15b44228692816320440458903086202344a284530d2e2d0c20284c5125d02be22c88570116240c08c82f106ba24da049c45910ae02345d98944811b022c5ce8902811702bc191808d128a024c04588f08127305c04940af926e10a448984530d2e023436f8233100600d2045c0170f12244c16d829705f6161c0e880af11061b1c045824d185e065a057c91301ca08bc01a40939022024c4a2845910ae0dcc49b40939022116442b893d011b160c61f8b4d125d01be16e8233006901b600b81570ae901a616e8034804f034c1428b6b17ed008e1668616803b1aac51840178f0e009c049802701ee008c03487b7011a018c0378017003a01b41a8814913b62692034c10b004601bc00b801d004e03dc036808d016201a4049814917be1c92034c08d0862042c22980b10d4617fc01380f7004601bc049806906a6152c0448017003a01b41a881490e4a018c1f58621015e26943938551074a26aa085c023021a009c07b808d00d20d4c3e587c300c60fac46986971686042c2a5808901261cbc2fe8327181d042e011810d004e03dc3e5808d00de005c00e806d02162f7a086c0270b0201a2085c093029103de03483510c9902c621882ef18321b0437685cf0a1a0ef42b983c701120d84228408d80de1be2013c0230ef208fc3c6402381ca005c013802308da007404680b1097a0b6c5b780f68163039401a801708da2dbc1cb408d81ca11e4236850a80df11b404680e5002e04345b782a1087211e423e801d0aee042c08883450cde01bc29580b1154d04460728035002e11e4013802308da00742f2850901ee0b6c346410b88da11f42bb80e5002e2dbc150843908f2042c088841d0cde16b42f2852b0163048c07b408d95660234058410d8282051c55980b18f0e1e443b487830ef61c6c3bc837300fa02c43cc80fb972e00d207bca07006903b60ee8209006902c63b487830e361e1c0808770811b005c0138481012a0ed2023c20b02b600d6023803511562ecc44d82e1018e0e8a045c29b0119019e14d8ba8808f011c03384590fe501e60a3859480cf20cc04580790162226445280670b062d3461f88a08163228c17388a51906225a045c06711361784045814705422ef2045c0470fe501e6033807911360c1c14b85e1068101e60338ba1008e1c7c3f94047808e022c44d806701de01e42f083428117019c02383a301da2e82023c8a5008e03bc04581491136225c21884530d3617b463b80f68117225c06a88a50862011c44d828508a61a6c2f680f900be022c033831f0166160c27f834b027e108c1fa80b118c22e82058c8a50eae2272045c0471136225c45288a90cc22262023c067008e022c3728832808f011c44b88a3114a2ca434b8b4316a200d446588a5098a077c46080918a1a0ee2045c0ef064601e2033c0351155011e01a864480830d3c177832a806b228c0338047006a099404580411136229421484530d2e0b5c04887f5029622a2048c067008e00d4132810c8117116401ac0351065011e02380351066229421484530d2e0b5c35b8067167e225a023c8a5006a019c020889b106e011c3fb80fb167e22b2023c03508b220da01ac8a5173a226401a85b3115100d6452842906aa225c01a804111360bbc452842908a61a5c16b85cd0af615f42bc8c3901121a640b682bd0a1a2e74033874b008e022c164845b115215c42e18635061e1e2c536887104f20384341408b8082011c045408d8ad62eb4366408b9136019c1878520808f010444d829b174100d6020889b05de229421484530d2e0b5c2e6857b0afa104c08e8115022e1a6c33b869902da1a1461c82bd0b160ffc01a88a90b7e1d1c2728491069a10a42fa80910cfa011c35e85190a6e14d40f583850161019e4528041113622a40cf80670852114c34b85c70116023417782bd173a30e413b850d011215e42b98899053a10e42ed856b061e16b42f384d30445023603381411065)) (q (ReplayFast.packedGroup 6 0xc8c16482a7023219e401b898f00fe24ec05ecc1d021500de039801b006e2e744a3403780e6006c08c8091059202f447980d90d6600dc4098283110a312408540bd80e6006c08c809105920c6c5f6808d047622140bf871f053609d4409824318321b0432982b2812301cc00d80bd17f6092c17180910a5e18f2048c073017a092c00d8bfb05c618f405e807300360b9c04888fc817b01cc00d82ef05d601a406b80bd11e9035e034807300360bbc191858701ae040440a8299053a038413c81370d3205b408d856d185602c40e985e70a9a0e5a09bcb291275046e4a3806915f624a2080c94700d20c8c45e869902da08b444384d705360404046810f982a136c0e44101859214cc27b85e70d95035e03480bd818e082a03fc5b902320b9c2148b290202301430b86971686193c207816505660ad403f80d702a217cc2734073824e0032012c4ff122d003600d819308b2088c101800d1016202407281431026301c0468073045e1fba006c203001a00940748305122e2fb4046823d18a621da012c00d0406009448b831f0406116411188f70592245430b856d0242245422c8223059204e420f8c21011a020e087890a804b1164111800d004a1c0448340258612050c07282c9004a04e453880bd180a0ac42f08946801b080c00688ff121e0c140b188ec801b080c22c82230592081c09b80e9060a23dc3bb87730b762ca434b86990d4619fc16b85ff046e245460286170ade15c412685cd0b960b8c272813f164e322c044890d10ee0f6425a86430a2a1bec2328083010a076c4e8811b06ee0032126c0e9049a0b8c2e4813f01122c9c0af890c849b15f42098b290d2e0b5c33f85bb0ee61ddc07485cf09ca2c9c18c890d027e32240448be508c908de1828c8b0115081e101845904460b240b188f701ca050c59489050d3222dc0b682e3184a0094538416388b2088c27741378592239447180e5028623cc602861702c629c42b6808d004a08542f2832d0cde04da101c4590446111c1648203046e09342a3876711c61d8c47685bb05d20fec594823908b608cc11f86970d321a6c4398281011a0b5c0b68677040e1a9c2e68411180a185c145850d0af2104c2bd84f109ca07ec1248465078e12c4473424d846e080c126825d049e23d212ec2c9050a116c1728907049f13fc085424d846e080c47688ff0cc224e211bc20308b2201c4048223047e13bc04684ff1029080e22c82031916089611c87ee840711641018223044a08fc1198239011a2ca434b82d70cfe03a41648b2719160c645f6887d0e621cd4442813f110e301430b808905d2057c4ec856f0a26145420989d108c90896645823910fd088e21484311019080e645823910e9064e00d819300d2080c11982db0446245c18b85830bae177c104422385b624541648b29041b1a640b68c2509fa242a103c2c91026151c4794203859223b416d845900d2243c406854712760c5c103419380d2006c074823305b6135c045c22f10ed008e44282891025006e011884b0466008c42580690326216c5a5808b10aa216400d82c908720a74101823f0ada08e404686c309b620ba0c9c01b03262fb40464193804608fc425408b8046212c00d808b10b62fb4085408b8046212c10688550326022a106c0230466212a0c9c8550fd210c442c802310960b2403488490c2e301424785b90a6622f434d86770d3205b434b82d70036161c38c8715169617dc0c98c570b9e15bc1408289082615f427282491632119415c884c8047006c42a820d052e161c3f4843105b621240728859180e114c011808d0d3615b426a85e50cee17b442680c900c60fac1c38852841b216400d885505b62124072814710a610a460383e90119082e11a808c840f08d463485df0119006e103884b0466006a104c2370119081e5d9885510a610a416d86e68403031c33c401b909e03944258859108e081c00d86970702216a00dc855109e211c00a82c904020394425806910b2212433087e9040e1a640b685c1107e15b404685830bbe10e42d389d51856149400d4207969e2152100cbb3183a023411a884a82bb08cc48a402d805a05720fdc4db0aad07ce332891083ab0ea4409401983aa0062010c1d5004100d64578034839b073401a416b83aa05aa072c0e50069079e59b803482a7054c01a41e18c3e00d20efc1d5093d07760ea84f88023075400841d783aa2fe20e9c1d516cd073e0ea8b98839707540f341c983aa308a0e3cb770069070e5e5803483832aec01a41bb83aa2e1a0b7c1d502dd06a60ea88c882cf059c01a419f840200d20cdc1cb0069065e0e48034831f07542854189841a00d20b4c1690069061e2828034819b081c01a4095819a032c04a415b83e627fa0abcb930385005e00b844c82ab005c3354153802e0d7a091c0170bd5047600b81ba81d7005c0754117802e0702088c017090500a600b8028821b083c0c74019802e123423384690a4e2ccc0e98019031102d60e38034816310e42d640af85b624044a082f505e6215418288ee813311dc2bb4077811a014607282370069009616d813b02460262010c0b518c62f3a00ac0150eea1e1403b876d00421e540128b9d0e2d009603b876d004a008603b876d0f0a0144010871680a301dc3b6810b0f0a054c23a878f015e061437b82810bbe31245ba80510e65) (q (ReplayFast.packedGroup 6 0x11c04788f30b6602bc17182ef05d2211c47180b50aaa157400888e90a1a0f1c36888ea815f173c2868554811f15fc17688b70ba206044094047806a307402b822308a61a6c2f684d3001623d449d8815050a035414386db110e017c0b481b70aaa084c023405789a600d460e845900ae216c47a893b0aaa0bac46f839880af116426980350aaa157428683c708aa1a5c16b89b9015d00d6119803510aa30744a0800b127e16cc05e88ef02260adc4808089011e02d44968529044e05d402b8243058902f663684db001624fc01a83230536122c5c880bd003230540d3814912020dac58e89350596036a05ecc6d09b60a6c5c8848b007600540058035064612ac0bf829b0b0e159c357815502921f9c092403598da08cc22c880f183a25040058c8b11de199406a857f05da24fc2d9814b0b4a1ba416586031202099c1898243006902c609281d7003502be423814b10b102162208115015e02141ad8b24815f0cf406240a789ea139427d8b070a3102662298c7908162c5a048c42f0571020e234809880ff2ec403b40798396039203bc7ff019901ce138856880df05642b3811080d30f2c21d4065847220ba02eca070311014605a8046809b0dc40324037939e279c2de89e280570134036400d801a029c05589e8803703d40f8858e8033161c0584013950a27ec0fb8a5a802314a4114400d93f6028c519400b801a00dc14080130056203c21c80110036215400588ef122200640468b71128208cc034860480170034015880f0016048402e400b801a00dc14080130056203c21c8019011a2dc44a080510d8624fc2b682c9017e24d40b0800a8027004c26d800d002231ba01bc00d003621540088911059200dc48082e7023201bc5b088ee80df003400889110216003401b890100362154008891105922fb44a082e70bd100de039800d0022244449f801b10aa23bc175806f011a031c01b406f801a004407b8910805701bc046800d00362154008891100ee03bc0f982c9005603dc480406f801a006c42a8011122201dc47782eb01de07cc49f806f006f25042d9803680df0044100800d002203bc03b81f31222006c42a82c900d201ba03bc587001a006c42a801112220b2403989010a2e00ac17381190c22182c14082890ca205b43778881127e16e4159824302fe1b1c13d8987063625042e78077011a179c3648c5a80ef00340088911127e161c26d85ad0ada12a2039c00d002224440348235045a0234440829b021d01be015890080a3003400d8855002224441778bed1281006e00680111222042c27f800d0022244422c805111de07cc4a082ed003624042dd803680a300340088911191631b201bc00d0022244416482451281006e006801100de244200cc00d00221972009c00d0022042c488401180ee179403b800d00260a7c16d801101ca00645e180ae8033233c0ff80d080270044090834680230034184885505c6004440782db12021284305830b06061bbc31d401180ee17940a382a1068e00340098941015e116442a82db0021004e006845910aa0b6c480814701ca005403c85e311de0bc418586a1119e0a7c00c401180220034480832f065a0034477893f0b720b24260801301ca06f452a401381ca07e40ee841d04ad0046006890102320394164830303be004c0968051101d0036008801b001a00865a7890a801b003400d801100d22454010891705920832010c00d018e023400d80110b060034034891509ee1dcc3bb82c9186230fc286890d07ae115436286970d32151433f816d0462170c2e2843f0b6e16d4244844507620dd4265401185b6003600d80110042245c0068b9d006d0086008803700360b2401085df011a2454487842901050086008800d0b06006c2ea852f169a2432008c077178601dc2f280e5006e0034008832f066e00840f784e1094613b40c7402181ca077c0ee80730dfd004603b85e501ca003401b84c700e6008403f8011053e136c1a381dd0aaa087445f401181ca00440e781d3119e0cb4064407f804201dc2f281ef01c9008601b800d00ee131c03985e501ca13c401081a9012201fc05e80d1957e07b451040bd865a043203fc5e509c20392010c4f1098e039409382c9053e01fc01081d504463012048c2c9110e221444581350c3101fe2f280e5053e136c0da8347041e04ba039c2f105ea23d2028c6a50941010622c880b0932272448483d90da900de00d88f701ca24141648037120e0034020808d0bca014440488bd182e1a64471816d0606077c61284f103dd014600d88f7008202340068905006e241c2d9814707d2238c15b80a71875010600d805111ed00de00d8bb311ed006e05e80370646006c482815d00d1006e01b801b0d2e2ca4119806911fd006e1198b4300fe110c039801b0592010421881790122306437085c3091e034c2d8832b051222f434d86770ada1acc21e82d7006e111c034876b0ede241c4718875089226e44ec828b034e15bc2728539082623e42328b19057101065a1807f08860b5c01b809100e6006c19182c9046601a43b5876f1012241c21c80410436078c4dc86f118f22764140856d0b8613942ed86c30d361024209857d0af614e42f384c309b219dc23288ff057223e203fc037012201cc00d898f0256273448380d111ea01a426b822d110d00de04880730036) (ReplayFast.packedGroup 6 0xf3a00fc0e5067e085417e865b007606ec00f80cf02490066010801101ca006460e822f004500962f2801080472204439882f0a021fba010c02300210066008800b0c490046008890b002224440088b4f0d2e1a6416b86630032212c01088e5006a23dc35b8024806b0c4c01a8529013a156201ac00b0022243448a822b03c100860088019109626540448b27121a2d3c34b867f13a20dbc1e4890901d210d42c384268033004401088e5003223dc5ce8bed122d0066008802111ca010400c80890a52079c3c5808a8043004400c8089008200845a7869716860f9461d8b51122e23dc61f84210a9500665a786971686004400c88f7173a04c401a4019802224545a786990cc61a5c1f280190756011c07d830f007900660088041169e1a6c33b8697168611040f4812915a6202c20a80d912122394487850301220a742b684c30031011e5a786990cc60f941d580928083049c5a786990cc61a5c33f8b430022002c48683b916b6143408c88f7122a08ac07d8051007b30f448b402180222444008803d1096010448b80c100ea23dc4728b5116861a5c01040418022245401e884b00162e7447b8041121a0f641dc84551876143434c88e50cc60144115890a8083004401e884b122a16cc020804705ee23945698011009a002c4878be10aca2a42026c37b0291011e008884b151e052448583e518760dec472404180222e7447b82e3061e30d4472890d18760adc29483c707d602241e18908807b004448a8057008e010434c816d0cc6116401e84f10a9e16fc2b680c90502013448683f30a9e004400a84351216169c1158152809b00444058b270d3e239430a8908807b004448a80410d3617b433b869705ae1164405843109fe245c01e85550986136c26c887712120134143869511ca2c9c486403d802200f202bc0110b661aa448b404780222454020869705ae1164405801109fe245c023855b007b14342948b2f121a15fc0af803d11c9011e00884db09b221dc48483eb04d500d648b8bed11c9008e0a1800b07a900460118047109e008c60e804710b6216401a8b4f00fa1a5c34c82d702da015c1d78069002214a418781c302fe0192034c8590b661c5438c8c5d169630944ec85cf0af615f40534057806a2d3c351863f0d3205b434b8023008e216403e83e5183a216c2d980110b0e002c42886d10a1a014462e8b4b06563094140823909e2092441783f303f5014618781e7038605fc0c181c7013d011e01a8c1d008e251c09b8697125201f402b893300a230da02bc035183a24a403e81370d3205b434b864f1686004412d8057011e01a4483408f985a06140b28119059612a42dc828c80d3004460e8529061e070c0bf8c7280af3074028c2e301262fea023c035008e01445a7892680a3011c0088697165a30e44dc8905011214343c581e7045e2212023c035173a0bbc1198c450022011c5a78099011223ec0f385291241011e01a85d908822e7417780110d2e1a6416b8c391372198c4ec80890a1a15ec2be81e711fa1dbc3b588d911f62f2447c80a7074e0d5c47f403d81122652013c931059623f2011c0270502004422c8035183a002c11c832706522c9c18c85871916008c639887d03c60f6412483f315c9009e0088b2708b200d41118011191631c40088c8b08b2089401a83d908a21a6c2f686970cfe00444ca8089191608e4013806310f210d426c805f006a02a4034887a804f08e407c841513a221ea008c035183a002c008802711ea1d8c3b388ed11e616cc2148b290d3205b447483e5008e0ebc294803d184a05e4278856f00a20d94473835715ce2bb45758553014e12cc574405189b22f0201ec047183a00d401388f3046623a44768b290d32198c47a852900a2239c21a84d90d7e0fc40be803d0aad014616588e307ca002c28183570b7a0e9c22081e10bb2211a023c035183a009c479823311da23d400588eb188a211c02382cb03c2238a023c8eb008e0b8c174809311c5011e2d9842902f215b4622884708b2201c594869b0bda1a5c16b89d9082208e422d857907fa21cc140817311cd009e60e8035004e088c02389470466023a023c035183a009c11184530d3617b434b82d7029624ec40a80bd12520a1406a8287086a136436d888700be1ad4499805f0d32198c34b867f014a02a41394027983a00d422c8047127624a442d805108522ca434b86990d3608e45a186630bda221c01383dd0801011e22c8035008e02bc02b40bd91ea247c40a82850c2902be3438697169e126448c4057908e216442682ed076d014647a885b12660bac61a4047806a116402389270b0a2162023c03502961bb428e8c33169e08e449083dd10f5004601a8c1d002210bc2148223123624ec476893908b20bb42d98853186a0adc5e2892a802300d4008846b08d2307422986970d321a6c5a186630d0a05b42f68047015e015c2b68597095608cc028808f1276162c013885b08b224a440a8adb050a035444380f900be0472028c00b11e612a402888e2815f011c256808580160172013c7970f26009c4e38bf7010a24a2047c4530d3617b434b82d70c82023c1aa814b08b2216202bc03508a6011c34b82d709a612bc11981690d72307402b814b18e5015e11c887280230044023c233030d0046119805709a600d411184530d2e1a6c32082d70bda)))) (q (q (ReplayFast.packedGroup 6 0x15c054823f003627cc4f881ad0136055c33d80630c8e0a4201cc0a90a7227fa01ac03913f900be2a884cc805b001c047802d0a92129c46b402d8116196a014c65b043e133400c80070346000c0478091027a1544046801b815214ec4fe40078cb6007c108865b003e048c10c80910036000c05489ef13e200b44be400382460064001801f000e266432d8219012212e44c480a503e2265c017861b172605ec0228066800f196c00c80eb000702944c481f10cb6059c028819f133601ec00189a90052266410f81a1012219ec29d89810d7600d2001c989014a07c4028819f133601ec0a78167011e048c0d681a30cf626641948003012212e427489810c6218a40bd8607000e096c59a838d134a02042af856716a612544d74081814a094c153860e8007153c32d83bb044213ac33986890b8e0aac130800280a326c44d5807d011e196c04082190aa601440484081935601e44d44029935202944c481f1011e048c0cf899b136207c432d80150aa2023429d80910776088434482ab020a1a2c3188629019a2384022802901c6027a033c65b010202944c481f1002a085405a8689020a0aa44ce80af0032045c05d8c2900ce0942047c00d015a054202ec3ef1245004e00680ab140500360068013003d003601180190246004c537808f00ba27ec006829300f6088410f81af03562a345318a9314f60aac13081be80bb2a5c0118019002629bc04789fb052601ec0d781ab13022a4c53d8b65065218dc21540138026057c02740138026296c4fd808f024600341498165003201741088a8d005e2a5c53183250c36187425c8b930c7226141208a7b0a7606c20afc023033e0a4c54a8019035e15043064151931202ac4d3413d82c201f2091c18b0031046611e804e820f0544027410580d2046207fc4f5009d03f604d80a702aa0362013c0270261013637a804c804300840cf40e586fa0d9206cc39d01c903461f880e4818b0e3c07240c386c6039205fc39501c902c61c980e4814f10d4072409b89be039204ac36f17c902464d680a9140101fe587807393c60dfc580407181b2105c2aa406b86ce02ba032c4cf01c90166035804e80a314e40464049827a023201ec39b01c900e624380488057013c11e823f02390066028807f015e00f401c8019019603f4082802b00b20194006405980aa014200cc0af007201c400c80558b06056a028c07f00a202bc01e8039002a125c04284ed0946048c0af8497010a128c00a84ed024600e407e8c2b07162372028c03d01ae02bc01c80510b0e057a01ec015015e196c01e80bf00aa0254028405580fe00f432d821504c500f605f865b0186015432d8015015e01fc040809b02c2045c344805117d6161c05880b50122016401e80d103190166239818c80ab01540b180a7016202d202ac65b015e01540b281d7018901560398059017e196c03f8051010208442c3805504fd01ce05f865b015e146c239807f04de08642b08011021e06340488a8e80b302fc32d80af020e03fc03f821504320584344816900b201ca0b4c9b70b061d7a039c5dd04fe1d7a02cc07300b1059610a801e817f02fc0b1c65b0187085403f40bf8cb602bc008807f017e02140688bf102e2032410c80c2817f01fc00882cf02c202fa061c561021d01fe03f80d1003d02fe05f80c302390586108865a82bf01c400c400385f2197c314860702ee117400181c482bb02145ec801e82b7004408741598b6a15bc0f5415586f203920a9c6cf01c905461eb84030d2e272202ec219003d0096012805c8297009460f4149804a06e2048c0250121051e0128890828700940a4413f804a256a09bc025121504d6012896e82630094486412f804a25ca096c025111d04ae0128954825300944b84127804a255a092c02512e904860128976823b009443b411b804a20c208cc02511ed04560128914822700944874111804a202a087c0250bcd0436012886a821700944344103804a21b2080c025109503de012832081eb009448b40ed804a2562060c0c1161903ae108801e81cb00440858025121100ee012803a81bf009448840db804a2392028c0250549002e005805081b3002c53f40138016004a06bc00b020500de005803681a3002c25d40b1801602c2067c00b03c1033600581cc818f002c0e8407f801601fa062c00b038103060058aee817f002c29040bd80160b12057c00b0249029e00582c2814b002c4d0409980162bc2048c97f0d01023e0058a848117086403e402d8c4e1874016407d801603b2037c49d00dd01e629f804e80ef150c0274071807201c203ac1ab0c9101ae58a8b110a722c3a034c23f009d01961c480de80bb209c436895b12ee305c4bc4057801629aa028c051150e07c44ff405180a207f40ad405183ea27da027c011011901360058a1c808f085410c81e48083165c634821716d900f6075827e8077169c33380c8806b06742c9402581ca008e0088208803f002c03b4019809e01aa008c00b0032004407280250329006600c80110542007a00dc00b0035007e00880e5003e00640058147061a05aa00fc01900220394005814700350066008800b00320a7c00f805d09da13cc1078079036606d426e8598803f0044072801f004313b4253818e803f002c0088019053e13cc005801100320a7c00f80e5066a085410b855502de) (ReplayFast.packedGroup 6 0x47434c809b0049002e2c180708013008c00d8000800f029c00e4001800203d2001c01f05e22e9c5a740018042171c000800b0282003a000c021000203842c38153003204c400f80210016050400380d100260432000c01f004200c414e858701c2002c01780390282001c00c800306ae000413e8af305ea05fc0044001803e008400c83570072000401780030062288c14e8adf00660464010800b0282001c0a38b9d023500ce12d818b02fe0a3c565864701462e4c51e842d04422bf2018c5c70042002c01780390282001c02b808d02b62bda005c0010222006406f801f0156001c5ce80130c561a5c16b81010b8e001c1da8b3f013a002a00cc007024a2e74009810b18d604d2009c01f073e031a003c0130042022c00381030042171c0ad8031003e001c09080ad0065001e00f80ff0042004c2e3815b0062008c54e8007015e004406582550031008600081108027004c2e3815b005e008401885c700a100ce61d813e80630384033829d0126176c358808f01ba01ba009c0210285003e00f80df015a0142001c04301ca1294042400181de000c0a18013001e018c00f80390156000464583f68027003c01c843301de000c0a180130b7600cc018809d006a14341e04035803e003c21980130b76037c27780ab08a21a6c33b869705ae172c20983e1024d00ce00f80b904b2033c0764031825213bc0954013804603bc00180910285003e00f80ef0006050c055800f0026037c08c8873028a008602e802300d9004e00780ef0006050c4ca8b270112004c08c814680270464083812c801f045400f80ef0006050c05585c701fe16cc002815b014e026c00e85af0ada10942bc85bf0db21b8416b80e30a3a173422a82e316d204a2004c1190235000e0018b3f0006002406f843109de036a004c05d001202ba001c003005a171c0ad80128007040400f85c701a600340aa815b00260f1c053800300be02fc01080ff0b662a7401880050b8e056c00785af0112161c10280ec8063007c07f843108a21b8c34c8281004b05b4356801c8043056c0778121004a1b8c2c384c8801b007c05a80390019007e0348136803b16b402a80c8801f00d4251803e800b01a400285a10b460a0409b80df0156044c07384290c561a5c34c869b0cfe17b400f81010042044400e800f0bf90086151802a803f037c14084590222007400780f901aa036c14d81190239003e09b80ab00be018c030800f023a021c050804f014a036404a8130803b04dc14080f3048e018406d829b0239003e33180ff0be200cc1d64005804600dc0428037003e0164007801d008a008403b8ac1000a08645224021805e2c1200ec03d00b200dc0078021023201a400f803b069a0264242801d16262b0c515802b016e028c0d281130c46291c56680470ade010407a80bd0299007601b801f017600745078a2f009608644f6401d807a016401b800f004202ec08c8069003e00ec04c84850062028c020801d146a00ac04b81a50c4604dc0898a390d220d5c02d4041806e0084034801f043200ac10a81a505362be40f2807b01b60bcc07a403b95fe289405d80a31606086451f402180b200dc010400f894a003c06280448043007c02080bb079e0864010403780b200f401b8053094e01d40204037807a01640328037094e031403a80bb004300845174037808601dc060803700e606ac04f4037809a00ec0d580368077013401d8037815200da01dc0d7016200ea032c059007a13c403c805280b3019402c808480cb0204276801f00b306b4015403d807a0044613403d810a165c2cd825f007a01e4020c9e1015228aa01ec5970b362c3c03b8b09007a1b5c007403d8b2e166c12f80590b3a020c03f8471007a0554035804100f9013e01c804e8097008c0078005804604640518a25000a186c5c9804b04262842027c02d001e055403240298052013a073c159009d026604c804e81c7064402740d183b2013a067c36d009d0336078804e81030204027407180e2013a063c6eb009d03164bd804e818720fc02740bd8a1e013a05dc53b009d02e6288804e816b0f7c02740ad87c6013a055c3e7009d01ae035804e814b017c03180fc805f00bc027409f81ae0fda014c53300510266299815c81270aec0824027854e009a048c0cf0209023e0638104811b0a9c0a4408b8b3e0412040c533188101ee0e1810480e314cc5db406d81260412035c5330a61019e187810480bb0c4c0824057854e03da029ca7d0131014606d80df01ea30ec0804049854e317408040458ab60122008c01117a500fe0088506806b13ac1e2400f807200fc0cd8197008a00d42528a8b001e014404f80d10a0d014604e802c808b00e4021804515160212022c0c5018602141e7855102b900fe021801e80730044084403580860212017c3e700b900a606482af021d006605e81048013006401480b900122f5c00f40198052039c07480b9001200bc099806d00d600fc0b08085003213b40db81b302963102017c11f027500b600883f48053047c09c40218152279200dc0fb0209002e09786b70255001e05a8104800700840478003000e00a401680910036048c00c800b02ce14cc05489ff13e2014c03885530069008600d802f011d006e003808d0072008400d4039800600b404880390119006e01680910052001c09180190006)) (q (ReplayFast.packedGroup 2 0x9c0cc8af4800b00340078143003e045407f80090b72037c5a7869902da16fc2b680c300020014059831f004e002c066849b000d003e00f80010022045407f80090b72037c5a7869902da16fc2b680c3000a0054628802900922eac24d801701b5003606f801f001a029c08a8005001216e407f8123169e) (q (ReplayFast.packedGroup 1 0x2d3c34c816d018600046288049000600ac38f80da800b007c00280df08520fec08a8009001a2d3c34c816d018602b42dc80ff0002050c059831f005a) (ReplayFast.packedGroup 0 0xd2000400281128003007c08a800901be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20094 : (runProg 6 (evenMask 217) (s20094,get4 s20094 0) p20094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h110 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4962,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R Z6929 u16 16) u70 70),Z1128,Z1128⟩,(R Z2177 u46 46),Z3412⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5347 u26 26) u90 90) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R Z7362 u16 16),Z1413,Z1413⟩,(R u113 Z2520 113),Z3682⟩,⟨⟨Z599,(R (R (R Z5603 u26 26) u90 90) u112 112),Z599,Z599⟩,⟨Z1602,(R Z7829 u64 64),Z1602,Z1602⟩,Z2757,(R Z4092 u102 102)⟩,⟨⟨Z970,(R Z5819 u102 102),Z970,Z970⟩,Z1858,(R u124 (R u107 Z3028 107) 124),(R (R (R Z4446 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5010 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1194 87),(R (R Z7015 u64 64) u70 70),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2238 107),Z3493⟩,⟨⟨(R u8 Z354 8),(R (R Z5436 u26 26) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u124 Z1458 124),Z7401,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2552 113),Z3763⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,Z1621,Z2818,Z4212⟩,⟨⟨Z1017,(R Z6770 u16 16),Z1017,Z1017⟩,Z1913,(R u124 Z3096 124),(R Z4484 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z7159,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,(R u45 Z2310 45),Z3572⟩,⟨⟨Z463,Z5457,Z463,Z463⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z7478 u64 64),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,(R u113 Z2614 113),Z3829⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5646 u26 26) u90 90) u112 112),(R u78 Z804 78),(R u78 Z804 78)⟩,(R Z1673 u88 88),(R u24 Z2856 24),(R Z4296 u112 112)⟩,⟨⟨(R Z1064 u23 23),Z6801,(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R (R Z2046 u101 101) u111 111),(R (R Z3181 u46 46) u64 64),(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5250 u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1365,(R Z7313 u16 16),Z1365,Z1365⟩,(R u49 Z2499 49),Z3610⟩,⟨⟨(R u107 Z548 107),(R Z5508 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z7758 u64 64),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,Z2677,Z3878⟩,⟨⟨Z906,(R Z5720 u112 112),Z906,Z906⟩,Z1756,(R u49 Z2898 49),Z4368⟩,⟨⟨Z1101,(R Z6877 u64 64),Z1101,Z1101⟩,(R u8 Z2062 8),(R u124 Z3297 124),(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4980 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z6938 u70 70),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u43 Z2213 43),Z3432⟩,⟨⟨Z300,Z5363,Z300,Z300⟩,⟨Z1430,(R Z7368 u16 16),Z1430,Z1430⟩,(R u49 Z2524 49),Z3716⟩,⟨⟨Z608,(R (R Z5608 u26 26) u90 90),Z608,Z608⟩,⟨(R u87 Z1606 87),(R Z7839 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2782 u126 126),(R Z4116 u126 126)⟩,⟨⟨Z986,(R (R Z6715 u16 16) u70 70),Z986,Z986⟩,Z1870,(R u107 Z3037 107),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5031 u102 102) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z7026 u64 64) u70 70),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u43 Z2243 43),Z3501⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1467,Z7413,Z1467,Z1467⟩,(R u113 Z2556 113),Z3769⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5631 u26 26) u90 90) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u24 Z1636 24),(R u87 Z2823 87),(R Z4236 u112 112)⟩,⟨⟨Z1025,(R Z6774 u16 16),Z1025,Z1025⟩,(R Z1965 u46 46),(R u124 Z3100 124),Z4516⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5236 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),(R Z7172 u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3582⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5462 u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1519,(R Z7530 u64 64),Z1519,Z1519⟩,Z2651,Z3842⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z5653,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,(R Z1677 u88 88),Z2869,(R (R Z4318 u26 26) u90 90)⟩,⟨⟨(R u87 Z1071 87),Z6842,(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2050,Z3229,(R Z4616 u126 126)⟩⟩,⟨⟨⟨Z187,(R Z5271 u106 106),Z187,Z187⟩,⟨Z1385,(R Z7317 u16 16),Z1385,Z1385⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z7777,Z1576,Z1576⟩,(R u49 Z2694 49),Z3883⟩,⟨⟨Z922,(R Z5739 u106 106),Z922,Z922⟩,(R Z1780 u102 102),(R u113 Z2934 113),(R (R Z4424 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R Z6885 u16 16) u70 70),Z1105,Z1105⟩,Z2066,Z3317,(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4987 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1186 87),(R (R Z6958 u64 64) u70 70),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2221 43),Z3462⟩,⟨⟨Z315,(R Z5377 u112 112),Z315,Z315⟩,⟨(R (R Z1439 u26 26) u60 60),(R (R Z7382 u16 16) u64 64),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,(R u49 Z2528 49),Z3735⟩,⟨⟨Z616,(R (R (R Z5612 u26 26) u90 90) u112 112),Z616,Z616⟩,⟨Z1610,(R Z7847 u64 64),Z1610,Z1610⟩,Z2795,Z4195⟩,⟨⟨(R u24 Z995 24),Z6742,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1879,(R u124 Z3080 124),(R (R (R Z4464 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5198,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1214 24),(R (R Z7036 u64 64) u70 70),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u43 Z2249 43),Z3521⟩,⟨⟨Z406,(R Z5446 u102 102),Z406,Z406⟩,⟨Z1477,(R Z7422 u64 64),Z1477,Z1477⟩,Z2575,Z3793⟩,⟨⟨Z750,(R (R (R Z5636 u26 26) u90 90) u126 126),Z750,Z750⟩,Z1655,Z2834,(R (R Z4261 u26 26) u90 90)⟩,⟨⟨Z1035,(R (R Z6778 u16 16) u64 64),Z1035,Z1035⟩,Z2017,(R u124 Z3104 124),Z4540⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5240 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1301 u90 90),Z7279,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R (R Z2457 u16 16) u46 46),Z3591⟩,⟨⟨Z512,Z5480,Z512,Z512⟩,⟨(R (R Z1540 u14 14) u26 26),Z7584,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u124 Z2663 124),Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5658 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u113 (R u65 Z1714 65) 113),Z2880,Z4324⟩,⟨⟨(R u87 Z1083 87),Z6857,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2054,(R Z3236 u64 64),(R (R Z4644 u102 102) u126 126)⟩⟩,⟨⟨⟨Z191,(R (R Z5314 u26 26) u90 90),Z191,Z191⟩,⟨Z1390,(R Z7328 u16 16),Z1390,Z1390⟩,(R u113 Z2512 113),Z3637⟩,⟨⟨Z579,(R (R Z5594 u26 26) u90 90),Z579,Z579⟩,⟨Z1584,(R Z7790 u64 64),Z1584,Z1584⟩,Z2734,Z3906⟩,⟨⟨(R Z933 u90 90),(R Z5769 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u43 Z1789 43),Z2963,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨(R u24 Z1109 24),(R (R Z6918 u16 16) u70 70),(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2081,Z3323,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5000 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1190 87),(R (R Z6970 u64 64) u70 70),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2225 43),Z3467⟩,⟨⟨(R u87 Z343 87),(R (R Z5432 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1447,(R Z7386 u16 16),Z1447,Z1447⟩,(R u49 Z2532 49),Z3759⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u87 Z1615 87),(R Z2810 u23 23),(R (R Z4203 u26 26) u90 90)⟩,⟨⟨(R u24 Z1002 24),(R Z6765 u16 16),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z1885,(R u124 Z3092 124),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5213,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z7094 u64 64),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R u124 (R u107 Z2278 107) 124),Z3546⟩,⟨⟨(R u65 Z434 65),Z5450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,(R Z7452 u64 64),Z1494,Z1494⟩,(R u49 Z2588 49),Z3811⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (R (R (R Z5641 u26 26) u90 90) u106 106) u126 126),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,Z1664,(R u24 Z2844 24),Z4268⟩,⟨⟨(R Z1040 u88 88),Z6788,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2022,(R u45 Z3115 45),(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1306,(R Z7298 u16 16),Z1306,Z1306⟩,(R u49 Z2491 49),Z3601⟩,⟨⟨(R u43 Z531 43),(R Z5498 u106 106),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1547,Z7608,Z1547,Z1547⟩,(R u124 Z2671 124),Z3873⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5667 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1745,(R Z2890 u88 88),Z4356⟩,⟨⟨(R u24 Z1097 24),Z6870,(R u24 Z1097 24),(R u24 Z1097 24)⟩,(R u8 Z2058 8),(R (R Z3261 u111 111) u125 125),(R Z4692 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5343 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R Z7354 u16 16),Z1409,Z1409⟩,(R u113 Z2516 113),Z3670⟩,⟨⟨(R Z590 u16 16),(R (R Z5599 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1594 u23 23),(R Z7816 u64 64),(R Z1594 u23 23),(R Z1594 u23 23)⟩,Z2750,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R Z958 u23 23),(R Z5788 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u107 Z1815 107),Z2999,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨Z1113,(R (R Z6924 u16 16) u70 70),Z1113,Z1113⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3327,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4964 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1130,Z1130⟩,(R Z2178 u46 46),Z3415⟩,⟨⟨(R u8 Z251 8),(R (R Z5348 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1418,(R Z7363 u16 16),Z1418,Z1418⟩,(R u113 Z2521 113),Z3684⟩,⟨⟨Z605,(R (R Z5604 u26 26) u90 90),Z605,Z605⟩,⟨(R u87 Z1603 87),(R Z7831 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2764,(R Z4100 u106 106)⟩,⟨⟨(R u87 Z979 87),(R Z5834 u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,Z1859,(R u124 (R u107 Z3031 107) 124),(R (R (R Z4448 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5011,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7016 u70 70),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u107 Z2239 107),Z3496⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R (R Z5437 u26 26) u90 90) u106 106),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u124 Z1459 124),Z7406,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2553 113),Z3764⟩,⟨⟨(R u110 (R u78 Z716 78) 110),(R (R (R (R Z5627 u26 26) u90 90) u102 102) u112 112),(R u110 (R u78 Z716 78) 110),(R u110 (R u78 Z716 78) 110)⟩,Z1625,(R u87 Z2820 87),Z4216⟩,⟨⟨Z1019,(R Z6771 u16 16),Z1019,Z1019⟩,Z1950,(R u124 Z3097 124),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5220 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z7160,Z1254,Z1254⟩,(R u45 Z2311 45),Z3575⟩,⟨⟨Z474,(R Z5458 u106 106),Z474,Z474⟩,⟨(R (R Z1516 u77 77) u125 125),(R Z7482 u64 64),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,Z2628,Z3830⟩,⟨⟨(R u78 Z806 78),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,Z1674,(R u24 Z2859 24),(R Z4308 u126 126)⟩,⟨⟨(R Z1065 u23 23),(R Z6805 u64 64),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R Z2047 u111 111),(R (R Z3182 u46 46) u64 64),Z4588⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5252 u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1369,(R Z7314 u16 16),Z1369,Z1369⟩,(R u49 Z2500 49),Z3613⟩,⟨⟨(R u107 Z551 107),(R (R Z5587 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z7769,Z1572,Z1572⟩,Z2681,Z3880⟩,⟨⟨(R Z907 u26 26),(R (R Z5727 u102 102) u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,Z1773,(R u49 Z2902 49),(R (R Z4421 u26 26) u90 90)⟩,⟨⟨Z1102,(R Z6880 u64 64),Z1102,Z1102⟩,Z2063,Z3299,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4981 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1146 u70 70),(R Z6940 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u43 Z2214 43),Z3434⟩,⟨⟨(R u8 Z302 8),Z5372,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1435 u26 26) u60 60),(R (R Z7369 u16 16) u64 64),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u49 Z2525 49),Z3719⟩,⟨⟨Z612,(R (R (R Z5609 u26 26) u90 90) u102 102),Z612,Z612⟩,⟨(R u87 Z1607 87),(R Z7841 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R (R Z2785 u102 102) u126 126),Z4120⟩,⟨⟨Z989,(R Z6725 u70 70),Z989,Z989⟩,Z1873,(R u107 Z3041 107),(R (R Z4455 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5032 u102 102),Z35,Z35⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z7030 u64 64) u70 70),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u43 Z2244 43),Z3506⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5442 u26 26) u90 90),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1468,Z7414,Z1468,Z1468⟩,(R u113 Z2557 113),Z3771⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5632 u26 26) u90 90) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1648 u16 16) u64 64),(R u87 Z2828 87),Z4240⟩,⟨⟨Z1029,(R Z6775 u16 16),Z1029,Z1029⟩,(R Z1967 u46 46),(R u124 Z3101 124),Z4520⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5237 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1279 u26 26),(R Z7174 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 (R u43 Z2394 43) 45),Z3583⟩,⟨⟨(R u78 Z486 78),Z5463,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1523,Z7546,Z1523,Z1523⟩,(R Z2652 u60 60),Z3845⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1678,Z2874,(R (R Z4319 u26 26) u90 90)⟩,⟨⟨(R u87 Z1072 87),(R Z6847 u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2051,(R Z3232 u64 64),Z4620⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5272 u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1386,(R Z7323 u16 16),Z1386,Z1386⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R u107 Z558 107),(R (R Z5591 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z7779,Z1578,Z1578⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨(R Z930 u90 90),(R (R Z5745 u112 112) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,(R Z1781 u106 106),(R (R Z2942 u105 105) u125 125),(R (R Z4425 u26 26) u90 90)⟩,⟨⟨(R u24 Z1106 24),(R Z6897 u70 70),(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u8 Z2067 8),Z3318,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1187 87),(R Z6962 u70 70),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2222 43),Z3463⟩,⟨⟨Z318,Z5381,Z318,Z318⟩,⟨Z1444,(R Z7383 u16 16),Z1444,Z1444⟩,(R u49 Z2529 49),Z3741⟩,⟨⟨Z617,(R (R Z5613 u26 26) u90 90),Z617,Z617⟩,⟨(R u87 Z1612 87),(R Z7848 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2801,Z4196⟩,⟨⟨(R u24 Z996 24),(R Z6747 u64 64),(R u24 Z996 24),(R u24 Z996 24)⟩,Z1881,(R u124 Z3083 124),(R (R Z4465 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5209 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z7062 u16 16),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u43 Z2251 43),Z3522⟩,⟨⟨(R u1 Z408 1),Z5447,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1489,Z7440,Z1489,Z1489⟩,(R u49 Z2576 49),Z3794⟩,⟨⟨Z755,(R (R Z5637 u26 26) u90 90),Z755,Z755⟩,Z1657,Z2840,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R Z1036 u88 88),Z6779,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2018,(R u45 Z3108 45),(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5241 u26 26) u90 90) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1302 u90 90),(R Z7293 u16 16),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3595⟩,⟨⟨(R u43 Z519 43),(R Z5487 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1541 u26 26),Z7593,(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R u124 Z2665 124),Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5661 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u113 (R u65 Z1720 65) 113),Z2883,Z4336⟩,⟨⟨Z1093,(R Z6862 u64 64),Z1093,Z1093⟩,Z2055,Z3237,(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5340 u26 26) u90 90),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1397,(R (R Z7331 u16 16) u64 64),Z1397,Z1397⟩,(R u113 Z2513 113),Z3639⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5596 u26 26) u90 90) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1585,Z7797,Z1585,Z1585⟩,Z2736,Z3926⟩,⟨⟨(R Z934 u90 90),Z5773,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u43 Z1792 43),(R (R Z2970 u26 26) u60 60),(R (R Z4429 u26 26) u90 90)⟩,⟨⟨(R u24 Z1110 24),(R (R Z6919 u16 16) u70 70),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),Z3324,(R (R Z4953 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5004 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1191 87),(R Z7005 u70 70),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2228 107),Z3488⟩,⟨⟨(R u87 Z345 87),(R (R Z5433 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u124 Z1448 124),(R (R Z7387 u16 16) u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2549 113),Z3760⟩,⟨⟨(R u45 Z637 45),(R (R (R Z5619 u26 26) u90 90) u106 106),(R u45 Z637 45),(R u45 Z637 45)⟩,(R u87 Z1616 87),(R Z2813 u23 23),(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u24 Z1006 24),(R Z6766 u16 16),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1887,(R u124 Z3093 124),Z4472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1219 24),Z7129,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u45 Z2306 45),Z3553⟩,⟨⟨(R u65 Z440 65),(R Z5452 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,Z7457,Z1497,Z1497⟩,(R u113 Z2602 113),Z3817⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R (R Z5642 u26 26) u90 90) u106 106),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,Z1667,(R u24 Z2847 24),Z4272⟩,⟨⟨(R Z1041 u88 88),(R Z6792 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2032,(R u45 Z3121 45),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5246 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z7301 u16 16),Z1360,Z1360⟩,(R u49 Z2492 49),Z3602⟩,⟨⟨(R u107 Z542 107),(R Z5499 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u78 Z1548 78),(R Z7611 u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u124 Z2672 124),Z3874⟩,⟨⟨Z883,(R Z5670 u126 126),Z883,Z883⟩,Z1749,(R Z2891 u88 88),(R Z4364 u126 126)⟩,⟨⟨(R u24 Z1098 24),Z6871,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u8 Z2059 8),(R Z3262 u111 111),(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,(R Z7356 u16 16),Z1410,Z1410⟩,(R u113 Z2517 113),Z3672⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5600 u26 26) u90 90) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1599,Z7819,Z1599,Z1599⟩,Z2751,Z4076⟩,⟨⟨(R Z959 u23 23),(R Z5789 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,Z1833,(R u43 Z3011 43),(R (R (R Z4440 u26 26) u90 90) u102 102)⟩,⟨⟨Z1114,(R (R Z6926 u16 16) u70 70),Z1114,Z1114⟩,(R u45 (R u43 Z2103 43) 45),Z3328,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4965,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,(R Z6933 u70 70),Z1139,Z1139⟩,(R u43 Z2210 43),Z3417⟩,⟨⟨(R u8 Z260 8),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1419,(R Z7364 u16 16),Z1419,Z1419⟩,Z2522,Z3708⟩,⟨⟨Z606,(R (R (R Z5606 u26 26) u90 90) u126 126),Z606,Z606⟩,⟨Z1604,(R Z7836 u64 64),Z1604,Z1604⟩,Z2773,(R Z4104 u112 112)⟩,⟨⟨(R u87 Z980 87),Z6005,(R u87 Z980 87),(R u87 Z980 87)⟩,Z1862,(R u124 (R u107 Z3033 107) 124),(R (R (R Z4450 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5012,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z7021 u64 64) u70 70),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u107 Z2240 107),Z3498⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (R Z5438 u26 26) u90 90) u112 112),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1460 u90 90),(R Z7410 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2554 113),Z3765⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,(R u24 Z1627 24),Z2821,Z4220⟩,⟨⟨Z1023,(R Z6772 u16 16),Z1023,Z1023⟩,Z1962,(R u124 Z3098 124),(R Z4508 u126 126)⟩⟩,⟨⟨⟨Z88,Z5221,Z88,Z88⟩,⟨(R Z1275 u26 26),(R Z7162 u64 64),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R (R u45 Z2312 45) u46 46),Z3578⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5459 u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z7485 u64 64),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,Z2647,Z3831⟩,⟨⟨Z809,(R (R Z5649 u26 26) u90 90),Z809,Z809⟩,(R Z1675 u88 88),(R Z2861 u64 64),Z4312⟩,⟨⟨(R Z1068 u23 23),Z6812,(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R (R Z2048 u101 101) u111 111),(R (R Z3184 u46 46) u64 64),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5258,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1371,(R Z7315 u16 16),Z1371,Z1371⟩,(R u49 Z2505 49),Z3614⟩,⟨⟨(R u107 Z554 107),(R (R Z5588 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z7770,Z1573,Z1573⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨(R Z908 u26 26),(R (R Z5730 u102 102) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,(R (R Z1778 u102 102) u106 106),Z2916,(R (R Z4422 u26 26) u90 90)⟩,⟨⟨Z1103,(R Z6882 u64 64),Z1103,Z1103⟩,(R u8 Z2064 8),(R u124 Z3308 124),(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4985 u26 26) u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z6942 u70 70),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u43 Z2216 43),Z3439⟩,⟨⟨(R u8 Z305 8),Z5373,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z7371 u16 16),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u49 Z2526 49),Z3722⟩,⟨⟨Z614,(R (R Z5610 u26 26) u90 90),Z614,Z614⟩,⟨Z1608,(R Z7842 u64 64),Z1608,Z1608⟩,Z2787,Z4192⟩,⟨⟨(R u24 Z990 24),(R (R Z6730 u64 64) u70 70),(R u24 Z990 24),(R u24 Z990 24)⟩,Z1875,(R u107 Z3044 107),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5047 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1212 24),(R (R Z7033 u64 64) u70 70),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u43 Z2246 43),Z3517⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5443,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1469,Z7415,Z1469,Z1469⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5633 u26 26) u90 90) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1652,(R u87 Z2831 87),(R Z4248 u126 126)⟩,⟨⟨Z1030,(R Z6776 u16 16),Z1030,Z1030⟩,(R Z1969 u46 46),(R u124 Z3102 124),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5238 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,(R Z7179 u16 16),Z1293,Z1293⟩,(R u45 (R u43 Z2395 43) 45),Z3585⟩,⟨⟨(R u78 Z496 78),(R Z5475 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1528,(R Z7560 u64 64),Z1528,Z1528⟩,(R u124 Z2659 124),Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5655 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u49 (R u1 Z1688 1) 49),Z2877,(R (R Z4320 u26 26) u90 90)⟩,⟨⟨Z1076,Z6850,Z1076,Z1076⟩,Z2052,(R Z3234 u64 64),(R (R Z4632 u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5275 u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1387,(R Z7324 u16 16),Z1387,Z1387⟩,(R u113 Z2509 113),Z3632⟩,⟨⟨Z559,(R (R (R Z5592 u26 26) u90 90) u106 106),Z559,Z559⟩,⟨Z1579,(R Z7781 u64 64),Z1579,Z1579⟩,(R u113 Z2714 113),Z3885⟩,⟨⟨(R Z931 u90 90),(R Z5746 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,(R (R Z1782 u102 102) u106 106),Z2946,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨(R u24 Z1107 24),(R (R Z6900 u64 64) u70 70),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u8 Z2068 8),Z3320,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1188 87),(R Z6963 u70 70),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2223 43),Z3464⟩,⟨⟨(R u87 Z340 87),(R Z5393 u102 102),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1445,(R Z7384 u16 16),Z1445,Z1445⟩,(R u49 Z2530 49),Z3756⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1613 87),(R Z7850 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2804,(R (R Z4201 u26 26) u90 90)⟩,⟨⟨(R u24 Z1000 24),Z6758,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1882,(R u124 Z3089 124),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1216 24),(R Z7081 u64 64),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u124 (R u107 Z2276 107) 124),Z3525⟩,⟨⟨(R u1 Z411 1),(R Z5448 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1490,Z7448,Z1490,Z1490⟩,(R u49 Z2579 49),Z3800⟩,⟨⟨Z758,(R (R (R (R Z5638 u26 26) u90 90) u106 106) u112 112),Z758,Z758⟩,Z1661,Z2841,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R Z1037 u88 88),Z6783,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2020,(R u45 Z3111 45),Z4552⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5242 u26 26) u90 90) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1304 u90 90),(R Z7294 u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3598⟩,⟨⟨(R u43 Z522 43),(R (R Z5494 u106 106) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1544 u14 14) u26 26),Z7601,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u124 Z2668 124),Z3866⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5665,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1731,(R Z2888 u88 88),(R Z4340 u102 102)⟩,⟨⟨Z1095,Z6863,Z1095,Z1095⟩,(R u8 Z2056 8),(R (R Z3258 u111 111) u125 125),(R (R Z4676 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5341 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1407,(R (R Z7352 u16 16) u64 64),Z1407,Z1407⟩,(R u113 Z2514 113),Z3652⟩,⟨⟨(R Z587 u16 16),(R (R Z5597 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,Z7804,Z1588,Z1588⟩,Z2748,Z4060⟩,⟨⟨Z936,(R (R Z5774 u106 106) u112 112),Z936,Z936⟩,(R u43 Z1801 43),(R Z2971 u26 26),(R (R Z4430 u26 26) u90 90)⟩,⟨⟨(R u24 Z1111 24),(R (R Z6922 u16 16) u70 70),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3325,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5005,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1192 87),(R (R Z7008 u64 64) u70 70),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2229 107),Z3489⟩,⟨⟨(R u87 Z346 87),(R (R Z5434 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u124 Z1449 124),(R (R Z7394 u16 16) u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2550 113),Z3761⟩,⟨⟨(R u78 Z709 78),(R (R (R Z5620 u26 26) u90 90) u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,Z1617,Z2815,Z4206⟩,⟨⟨(R u24 Z1007 24),(R Z6768 u16 16),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1888,(R u124 Z3094 124),Z4476⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5216 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z7152,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R u45 Z2308 45),Z3555⟩,⟨⟨(R u65 Z446 65),Z5453,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z7464,Z1503,Z1503⟩,(R u113 Z2605 113),Z3820⟩,⟨⟨(R Z775 u111 111),(R (R (R Z5643 u26 26) u90 90) u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1670,(R u24 Z2850 24),Z4280⟩,⟨⟨Z1042,Z6796,Z1042,Z1042⟩,(R (R Z2043 u101 101) u111 111),Z3176,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1361,(R (R Z7306 u16 16) u64 64),Z1361,Z1361⟩,(R u49 Z2495 49),Z3608⟩,⟨⟨(R u107 Z545 107),(R Z5504 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u78 Z1553 78),(R Z7722 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z2673,Z3875⟩,⟨⟨(R Z904 u26 26),(R Z5701 u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,Z1754,(R Z2892 u88 88),Z4365⟩,⟨⟨(R u24 Z1099 24),Z6872,(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2060,(R (R Z3263 u111 111) u125 125),(R (R Z4704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5345 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1411,(R Z7358 u16 16),Z1411,Z1411⟩,(R u113 Z2518 113),Z3675⟩,⟨⟨Z593,(R (R Z5601 u26 26) u90 90),Z593,Z593⟩,⟨(R u87 Z1600 87),Z7820,(R u87 Z1600 87),(R u87 Z1600 87)⟩,Z2754,Z4080⟩,⟨⟨Z960,(R Z5792 u102 102),Z960,Z960⟩,Z1837,(R u43 Z3016 43),(R (R Z4442 u26 26) u90 90)⟩,⟨⟨Z1115,(R (R Z6927 u16 16) u70 70),Z1115,Z1115⟩,Z2175,Z3339,(R Z4960 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4979 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z6937 u70 70),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u43 Z2212 43),Z3418⟩,⟨⟨(R u8 Z263 8),(R (R Z5351 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1421,(R Z7366 u16 16),Z1421,Z1421⟩,(R u49 Z2523 49),Z3713⟩,⟨⟨Z607,(R (R Z5607 u26 26) u90 90),Z607,Z607⟩,⟨Z1605,Z7838,Z1605,Z1605⟩,(R (R Z2781 u102 102) u126 126),Z4108⟩,⟨⟨Z982,Z6007,Z982,Z982⟩,Z1863,(R u124 (R u107 Z3035 107) 124),(R (R (R Z4452 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5019 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7023 u70 70),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3500⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5439 u26 26) u90 90),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1466,Z7412,Z1466,Z1466⟩,(R u113 Z2555 113),Z3767⟩,⟨⟨Z724,(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),Z724,Z724⟩,(R u24 Z1630 24),(R u87 Z2822 87),(R Z4224 u102 102)⟩,⟨⟨Z1024,(R Z6773 u16 16),Z1024,Z1024⟩,(R Z1964 u46 46),(R u124 Z3099 124),Z4512⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5235 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1276 u26 26),(R Z7166 u64 64),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3581⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5460,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1518 u77 77) u125 125),Z7526,(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,(R Z2650 u60 60),Z3835⟩,⟨⟨(R u78 Z815 78),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,(R Z1676 u88 88),Z2868,(R (R Z4317 u26 26) u90 90)⟩,⟨⟨(R u87 Z1070 87),Z6833,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2049,Z3211,Z4608⟩⟩,⟨⟨⟨Z176,Z5264,Z176,Z176⟩,⟨Z1383,(R Z7316 u16 16),Z1383,Z1383⟩,(R u113 Z2506 113),Z3618⟩,⟨⟨(R u107 Z556 107),(R (R Z5589 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z7776,Z1575,Z1575⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨Z921,(R Z5733 u112 112),Z921,Z921⟩,(R (R Z1779 u102 102) u106 106),(R u113 Z2928 113),(R (R Z4423 u26 26) u90 90)⟩,⟨⟨Z1104,(R Z6883 u64 64),Z1104,Z1104⟩,(R u8 Z2065 8),(R (R Z3314 u112 112) u126 126),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4986 u26 26) u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1185 87),(R (R Z6945 u64 64) u70 70),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2218 43),Z3460⟩,⟨⟨(R u8 Z309 8),Z5375,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1438 u60 60),(R (R Z7376 u16 16) u64 64),(R Z1438 u60 60),(R Z1438 u60 60)⟩,(R u49 Z2527 49),Z3733⟩,⟨⟨Z615,(R (R (R Z5611 u26 26) u90 90) u106 106),Z615,Z615⟩,⟨(R u87 Z1609 87),(R Z7845 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2789,Z4193⟩,⟨⟨(R u24 Z994 24),(R Z6732 u16 16),(R u24 Z994 24),(R u24 Z994 24)⟩,Z1876,(R u107 Z3045 107),(R (R (R Z4462 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5195 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z7035 u64 64) u70 70),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u43 Z2247 43),Z3519⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5445,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1471,Z7419,Z1471,Z1471⟩,Z2574,Z3774⟩,⟨⟨(R Z749 u16 16),(R (R Z5634 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1654,(R u87 Z2833 87),Z4252⟩,⟨⟨Z1031,(R Z6777 u16 16),Z1031,Z1031⟩,Z1996,(R u124 Z3103 124),(R Z4532 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1296,(R Z7184 u16 16),Z1296,Z1296⟩,(R (R Z2456 u46 46) u64 64),Z3589⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5479 u126 126),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1534,(R Z7563 u64 64),Z1534,Z1534⟩,(R u124 Z2662 124),Z3848⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5657 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u49 (R u1 Z1694 1) 49),Z2878,Z4321⟩,⟨⟨(R u87 Z1082 87),(R Z6855 u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u8 Z2053 8),(R Z3235 u64 64),(R Z4636 u102 102)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5288 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1388,(R Z7326 u16 16),Z1388,Z1388⟩,(R u113 Z2510 113),Z3635⟩,⟨⟨Z565,(R (R (R Z5593 u26 26) u90 90) u112 112),Z565,Z565⟩,⟨Z1582,(R Z7786 u64 64),Z1582,Z1582⟩,(R u113 Z2720 113),Z3886⟩,⟨⟨Z932,(R Z5768 u106 106),Z932,Z932⟩,Z1784,Z2952,(R (R Z4427 u26 26) u90 90)⟩,⟨⟨(R u24 Z1108 24),(R (R Z6917 u16 16) u70 70),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u8 Z2069 8),Z3322,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4991,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1189 87),(R Z6967 u70 70),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2224 43),Z3465⟩,⟨⟨(R u87 Z342 87),(R (R Z5431 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u124 Z1446 124),(R Z7385 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2531 49),Z3758⟩,⟨⟨(R u45 Z633 45),(R (R Z5616 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1614,(R Z2809 u23 23),(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u24 Z1001 24),(R Z6764 u16 16),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z1884,(R u124 Z3091 124),(R (R Z4467 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z7087,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u107 Z2277 107),Z3545⟩,⟨⟨(R u1 Z414 1),(R Z5449 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,Z7449,Z1493,Z1493⟩,(R u49 Z2587 49),Z3810⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R (R Z5639 u26 26) u90 90) u106 106),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,Z1663,Z2843,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R Z1038 u88 88),Z6787,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2021,(R u45 Z3113 45),Z4556⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5243 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1305 u90 90),(R Z7297 u16 16),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2490 49),Z3599⟩,⟨⟨(R u43 Z525 43),(R (R Z5497 u106 106) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z7604 u64 64),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R u124 Z2669 124),Z3868⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5666 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1742,(R Z2889 u88 88),Z4354⟩,⟨⟨(R u24 Z1096 24),Z6869,(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2057,(R (R Z3260 u111 111) u125 125),(R (R Z4688 u106 106) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5342 u26 26) u90 90),Z194,Z194⟩,⟨Z1408,(R Z7353 u16 16),Z1408,Z1408⟩,(R u113 Z2515 113),Z3654⟩,⟨⟨(R Z588 u16 16),(R (R Z5598 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,(R Z7807 u64 64),Z1591,Z1591⟩,Z2749,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R Z957 u23 23),(R (R Z5781 u112 112) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u43 Z1802 43),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z4431 u26 26) u90 90)⟩,⟨⟨Z1112,(R (R Z6923 u16 16) u70 70),Z1112,Z1112⟩,(R (R Z2100 u72 72) u112 112),Z3326,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5008,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1193 87),(R Z7012 u70 70),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2230 107),Z3491⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5435 u26 26) u90 90) u102 102),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u124 Z1457 124),(R (R Z7396 u16 16) u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2551 113),Z3762⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z5624 u26 26) u90 90),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,(R u87 Z1618 87),(R u87 Z2817 87),Z4208⟩,⟨⟨(R u24 Z1008 24),(R Z6769 u16 16),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u45 Z1892 45),(R u124 Z3095 124),Z4480⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5217 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z7157 u64 64),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R u45 Z2309 45),Z3557⟩,⟨⟨Z459,Z5455,Z459,Z459⟩,⟨(R Z1514 u125 125),(R Z7467 u64 64),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2612 113),Z3823⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R (R Z5645 u26 26) u90 90) u112 112) u126 126),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,(R Z1672 u88 88),(R u24 Z2853 24),(R Z4284 u102 102)⟩,⟨⟨(R Z1063 u23 23),Z6800,(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R (R Z2044 u101 101) u111 111),(R (R Z3179 u46 46) u64 64),Z4576⟩⟩,⟨⟨⟨Z141,Z5249,Z141,Z141⟩,⟨Z1362,(R Z7310 u16 16),Z1362,Z1362⟩,(R u49 Z2496 49),Z3609⟩,⟨⟨(R u107 Z547 107),Z5505,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1559 78),Z7748,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u124 Z2674 124),Z3877⟩,⟨⟨(R Z905 u26 26),(R Z5707 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1755,Z2893,Z4367⟩,⟨⟨Z1100,(R Z6873 u64 64),Z1100,Z1100⟩,Z2061,(R u124 Z3295 124),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5346 u26 26) u90 90) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1412,(R (R Z7361 u16 16) u64 64),Z1412,Z1412⟩,(R u113 Z2519 113),Z3680⟩,⟨⟨Z594,(R (R (R Z5602 u26 26) u90 90) u106 106),Z594,Z594⟩,⟨Z1601,(R Z7826 u64 64),Z1601,Z1601⟩,Z2756,Z4088⟩,⟨⟨(R u87 Z967 87),Z5798,(R u87 Z967 87),(R u87 Z967 87)⟩,Z1853,(R u43 Z3018 43),(R (R Z4444 u26 26) u90 90)⟩,⟨⟨Z1126,(R (R Z6928 u16 16) u70 70),Z1126,Z1126⟩,(R Z2176 u46 46),Z3399,(R Z4961 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20094 ok20094)
