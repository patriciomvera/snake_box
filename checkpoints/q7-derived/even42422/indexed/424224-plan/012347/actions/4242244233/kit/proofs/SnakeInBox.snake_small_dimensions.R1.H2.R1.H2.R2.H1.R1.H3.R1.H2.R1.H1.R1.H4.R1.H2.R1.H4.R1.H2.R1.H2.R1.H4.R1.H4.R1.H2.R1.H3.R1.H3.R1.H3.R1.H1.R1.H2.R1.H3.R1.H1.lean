import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27937 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217441) (lf 3589) (lf 3589)) (node (lf 44388005) (lf 23385365528) (lf 44388005) (lf 44388005)) (node (lf 8318658068976836) (lf 7262023603230772) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31871310509) (lf 34411153468) (lf 31871310509) (lf 31871310509))) (node (node (lf 27022140041) (lf 27423184920) (lf 27022140041) (lf 27022140041)) (node (lf 63792787) (lf 17488603052056) (lf 63792787) (lf 63792787)) (node (lf 29718055573) (lf 34418266120) (lf 29718055573) (lf 29718055573)) (lf 17624595028200)) (node (node (lf 27955371144) (lf 26222837824) (lf 27955371144) (lf 27955371144)) (node (lf 16794286645) (lf 14180660309020) (lf 16794286645) (lf 16794286645)) (node (lf 128715) (lf 22050523156) (lf 128715) (lf 128715)) (lf 129787)) (node (node (lf 25443869) (lf 13763247902736) (lf 25443869) (lf 25443869)) (node (lf 28642216581) (lf 6767927609027614) (lf 28642216581) (lf 28642216581)) (node (lf 64342725) (lf 67193894) (lf 64342725) (lf 64342725)) (lf 218393))) (node (node (node (lf 83595) (lf 215409) (lf 83595) (lf 83595)) (node (lf 61692587) (lf 14180660309016) (lf 61692587) (lf 61692587)) (node (lf 8389164117101710) (lf 17341768319030) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 122479) (lf 17623922301032) (lf 122479) (lf 122479))) (node (node (lf 45425291) (lf 26213891100) (lf 45425291) (lf 45425291)) (node (lf 64318131) (lf 11842310131740) (lf 64318131) (lf 64318131)) (node (lf 6165082517612825622) (lf 55412804) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 15733664309)) (node (node (lf 4974933053049678340) (lf 33874049120) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8740691487) (lf 14045636759580) (lf 8740691487) (lf 8740691487)) (node (lf 66435797) (lf 12251946837012) (lf 66435797) (lf 66435797)) (lf 34560404205)) (node (node (lf 25461265) (lf 27669313560) (lf 25461265) (lf 25461265)) (node (lf 10890808901) (lf 14589760677918) (lf 10890808901) (lf 10890808901)) (node (lf 60657319) (lf 67195946) (lf 60657319) (lf 60657319)) (lf 216367))) (node (node (node (lf 84613) (lf 213919) (lf 84613) (lf 84613)) (node (lf 6319525391) (lf 14183076237336) (lf 6319525391) (lf 6319525391)) (node (lf 15192072777) (lf 17480549974080) (lf 15192072777) (lf 15192072777)) (lf 32409231023)) (node (node (lf 4866635143709728266) (lf 51167260) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 50163367) (lf 14179318126620) (lf 50163367) (lf 50163367)) (node (lf 111193) (lf 31733897276) (lf 111193) (lf 111193)) (lf 17350255036628)) (node (node (lf 48053911) (lf 14587878453264) (lf 48053911) (lf 48053911)) (node (lf 34276212383) (lf 27680349212) (lf 34276212383) (lf 34276212383)) (node (lf 118501) (lf 22860026916) (lf 118501) (lf 118501)) (lf 34560931567)) (node (node (lf 24338846373) (lf 14589757504536) (lf 24338846373) (lf 24338846373)) (node (lf 31329718921) (lf 11980299590700) (lf 31329718921) (lf 31329718921)) (node (lf 32407655081) (lf 31725246526) (lf 32407655081) (lf 32407655081)) (lf 198981))) (node (node (node (lf 43851399) (lf 42743832) (lf 43851399) (lf 43851399)) (node (lf 32128196263) (lf 17344989535256) (lf 32128196263) (lf 32128196263)) (node (lf 16520780028048) (lf 8954175232211020) (lf 16520780028048) (lf 16520780028048)) (lf 15195755089)) (node (node (lf 27829018247) (lf 13770113454126) (lf 27829018247) (lf 27829018247)) (node (lf 47802536) (lf 17340694551580) (lf 47802536) (lf 47802536)) (node (lf 42571) (lf 32784836616) (lf 42571) (lf 42571)) (lf 64868023)) (node (node (lf 16005653) (lf 16512031143952) (lf 16005653) (lf 16005653)) (node (lf 67207870) (lf 34124394524) (lf 67207870) (lf 67207870)) (node (lf 117349) (lf 34402760740) (lf 117349) (lf 117349)) (lf 197891)) (node (node (lf 31050257063) (lf 17339889242136) (lf 31050257063) (lf 31050257063)) (node (lf 5984586550283113540) (lf 8457466824130606) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 32005741676) (lf 62772907) (lf 62772907)) (lf 218447)))) (node (node (node (node (lf 9739) (lf 200035) (lf 9739) (lf 9739)) (node (lf 44386953) (lf 13218315528216) (lf 44386953) (lf 44386953)) (node (lf 6020685853485732934) (lf 8881054487193652) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34020383405) (lf 16798721298492) (lf 34020383405) (lf 34020383405))) (node (node (lf 13766479907972) (lf 28496930840) (lf 13766479907972) (lf 13766479907972)) (node (lf 8201201173) (lf 12390725860380) (lf 8201201173) (lf 8201201173)) (node (lf 7755433910044820) (lf 14525349788692) (lf 7755433910044820) (lf 7755433910044820)) (lf 17624594501840)) (node (node (lf 40708755) (lf 14183643782220) (lf 40708755) (lf 40708755)) (node (lf 8201198109) (lf 24459111452) (lf 8201198109) (lf 8201198109)) (node (lf 113245) (lf 8596276678510612) (lf 113245) (lf 113245)) (lf 128755)) (node (node (lf 17055249) (lf 19358859280) (lf 17055249) (lf 17055249)) (node (lf 8036632260609156) (lf 7190827272011806) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 34403285030) (lf 29151847) (lf 29151847)) (lf 217375))) (node (node (node (lf 6836920372497540) (lf 205173) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8199099941) (lf 24459111448) (lf 8199099941) (lf 8199099941)) (node (lf 15187877453) (lf 7261750335934528) (lf 15187877453) (lf 15187877453)) (lf 17075330607)) (node (node (lf 53813893) (lf 26218093596) (lf 53813893) (lf 53813893)) (node (lf 64318101) (lf 14041341775900) (lf 64318101) (lf 64318101)) (node (lf 126681) (lf 60925544) (lf 126681) (lf 126681)) (lf 16271067701)) (node (node (lf 28493292676) (lf 17488621141116) (lf 28493292676) (lf 28493292676)) (node (lf 17062194735) (lf 16519547359260) (lf 17062194735) (lf 17062194735)) (node (lf 48719) (lf 15962810120212) (lf 48719) (lf 48719)) (lf 9024618900871388)) (node (node (lf 26147) (lf 31471640) (lf 26147) (lf 26147)) (node (lf 14114132549) (lf 17475986571294) (lf 14114132549) (lf 14114132549)) (node (lf 16267922985) (lf 31185227826) (lf 16267922985) (lf 16267922985)) (lf 210231))) (node (node (node (lf 51726981) (lf 210303) (lf 51726981) (lf 51726981)) (node (lf 8468057615) (lf 17344184225816) (lf 8468057615) (lf 8468057615)) (node (lf 28105874121) (lf 14183080959048) (lf 28105874121) (lf 28105874121)) (lf 34288291503)) (node (node (lf 27821153931) (lf 33855391260) (lf 27821153931) (lf 27821153931)) (node (lf 64843431) (lf 23116929052) (lf 64843431) (lf 64843431)) (node (lf 23374361) (lf 6907425195051016) (lf 23374361) (lf 23374361)) (lf 8883330578753716)) (node (node (lf 6564361) (lf 17336668008464) (lf 6564361) (lf 6564361)) (node (lf 50159263) (lf 16521157978140) (lf 50159263) (lf 50159263)) (node (lf 117411) (lf 27960320036) (lf 117411) (lf 117411)) (lf 9024756340341950)) (node (node (lf 24338844293) (lf 17338547059736) (lf 24338844293) (lf 24338844293)) (node (lf 8177644761352328) (lf 14041883908140) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16042568028328) (lf 31189946436) (lf 16042568028328) (lf 16042568028328)) (lf 209221))) (node (node (node (lf 6977933276680327) (lf 26213891096) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16380782793894) (lf 28485658648) (lf 16380782793894) (lf 16380782793894)) (node (lf 109267) (lf 17344989544526) (lf 109267) (lf 109267)) (lf 25303962931280)) (node (node (lf 7259957204161670) (lf 17480965225518) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50161307) (lf 13768073439260) (lf 50161307) (lf 50161307)) (node (lf 6237280849675981850) (lf 15961199507464) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 25854794590296)) (node (node (lf 5155429569463331854) (lf 5921851526102032) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 102083) (lf 6766965536346142) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 17623367602212) (lf 27576869) (lf 27576869)) (lf 209815)) (node (node (lf 31050256007) (lf 12530044393496) (lf 31050256007) (lf 31050256007)) (node (lf 11688645606021700) (lf 16516057710638) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 121453) (lf 67230830) (lf 121453) (lf 121453)) (lf 214357)))) (node (node (node (node (lf 75397) (lf 201065) (lf 75397) (lf 75397)) (node (lf 15965644998792) (lf 14592710305816) (lf 15965644998792) (lf 15965644998792)) (node (lf 6020685853350202382) (lf 17478939361332) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 31869737645) (lf 34422185020) (lf 31869737645) (lf 31869737645))) (node (node (lf 9364133860875275) (lf 32263430168) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 15717393941) (lf 14039999593500) (lf 15717393941) (lf 15717393941)) (node (lf 45651) (lf 34418280484) (lf 45651) (lf 45651)) (lf 64349875)) (node (node (lf 7400970914441363) (lf 28496937044) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 11122667827517468) (lf 14044563013660) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 25475613) (lf 17614505004052) (lf 25475613) (lf 25475613)) (lf 13378667733375068)) (node (node (lf 17054233) (lf 22559078424) (lf 17054233) (lf 17054233)) (node (lf 5876288089845695494) (lf 8950045889560606) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27037223) (lf 17624978745382) (lf 27037223) (lf 27037223)) (lf 207141))) (node (node (node (lf 9710085) (lf 215971) (lf 9710085) (lf 9710085)) (node (lf 10562741395018788) (lf 14044563013656) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 10892382737) (lf 14044568262720) (lf 10892382737) (lf 10892382737)) (lf 34288819947)) (node (node (lf 27418236036) (lf 26220194844) (lf 27418236036) (lf 27418236036)) (node (lf 8470160935) (lf 22580056092) (lf 8470160935) (lf 8470160935)) (node (lf 108183) (lf 62498414) (lf 108183) (lf 108183)) (lf 6705727163172169780)) (node (node (lf 77335) (lf 11839088898064) (lf 77335) (lf 77335)) (node (lf 50691767) (lf 27405621276) (lf 50691767) (lf 50691767)) (node (lf 130783) (lf 8386957150813204) (lf 130783) (lf 130783)) (lf 17419646130396)) (node (node (lf 91811) (lf 11840967949336) (lf 91811) (lf 91811)) (node (lf 5912387942937561096) (lf 11979762719784) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16267907625) (lf 54566972) (lf 16267907625) (lf 16267907625)) (lf 220471))) (node (node (node (lf 10231303) (lf 217471) (lf 10231303) (lf 10231303)) (node (lf 10633247847109646) (lf 16520084232216) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 28105872017) (lf 17481623715912) (lf 28105872017) (lf 28105872017)) (lf 8953355324476590)) (node (node (lf 23529857679) (lf 11979107884062) (lf 23529857679) (lf 23529857679)) (node (lf 8668436843023510) (lf 12530312829980) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765065) (lf 6907837511914504) (lf 31765065) (lf 31765065)) (lf 33354359)) (node (node (lf 7616019) (lf 11839088900112) (lf 7616019) (lf 7616019)) (node (lf 34275684015) (lf 32241664028) (lf 34275684015) (lf 34275684015)) (node (lf 118435) (lf 32792176676) (lf 118435) (lf 118435)) (lf 34560932593)) (node (node (lf 8034428933981316) (lf 13216704909336) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 20747787) (lf 17340426141740) (lf 20747787) (lf 20747787)) (node (lf 29153899) (lf 31193092176) (lf 29153899) (lf 29153899)) (lf 216393))) (node (node (node (lf 4758337233296296964) (lf 23396637720) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10770135703634962) (lf 31506456) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 109141) (lf 17483234328660) (lf 109141) (lf 109141)) (lf 32409246417)) (node (node (lf 74257) (lf 14594748753972) (lf 74257) (lf 74257)) (node (lf 65889963) (lf 24184383516) (lf 65889963) (lf 65889963)) (node (lf 128733) (lf 17623897135112) (lf 128733) (lf 128733)) (lf 128635)) (node (node (lf 15277104901262) (lf 11564224630800) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840188786643076100) (lf 6415534129699870) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 22860551206) (lf 26511909) (lf 26511909)) (lf 206089)) (node (node (lf 8104935117636742) (lf 17477865592856) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 62233291) (lf 7190143030029364) (lf 62233291) (lf 62233291)) (node (lf 15195216429) (lf 17623371272242) (lf 15195216429) (lf 15195216429)) (lf 213335)))) (node (node (node (node (lf 75399) (lf 205711) (lf 75399) (lf 75399)) (node (lf 10492233063875594) (lf 17341499861016) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164252632262) (lf 14592981903414) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8460567284127916) (lf 17623912863812) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 104075) (lf 51179544) (lf 104075) (lf 104075)) (node (lf 15717386773) (lf 16513910193180) (lf 15717386773) (lf 15717386773)) (node (lf 45591) (lf 58549298) (lf 45591) (lf 45591)) (lf 8813030826419378)) (node (node (lf 11415071237) (lf 32255041632) (lf 11415071237) (lf 11415071237)) (node (lf 97855) (lf 16518473613340) (lf 97855) (lf 97855)) (node (lf 32815693) (lf 31177363476) (lf 32815693) (lf 32815693)) (lf 13378666925963324)) (node (node (lf 25461277) (lf 24441796632) (lf 25461277) (lf 25461277)) (node (lf 60661447) (lf 14040011151390) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 31183130666) (lf 61197991) (lf 61197991)) (lf 216361))) (node (node (node (lf 39129733) (lf 199555) (lf 39129733) (lf 39129733)) (node (lf 62216869) (lf 16518473613336) (lf 62216869) (lf 62216869)) (node (lf 15187876425) (lf 14594324080704) (lf 15187876425) (lf 15187876425)) (lf 32409243343)) (node (node (lf 27425579140) (lf 27700010012) (lf 27425579140) (lf 27425579140)) (node (lf 50163379) (lf 12530044393500) (lf 50163379) (lf 50163379)) (node (lf 126663) (lf 131283) (lf 126663) (lf 126663)) (lf 34021427925)) (node (node (lf 14429703) (lf 13213483675664) (lf 14429703) (lf 14429703)) (node (lf 25954184863) (lf 17482160576540) (lf 25954184863) (lf 25954184863)) (node (lf 54885) (lf 17624168717332) (lf 54885) (lf 54885)) (lf 13449173917023294)) (node (node (lf 5263726381306497570) (lf 13215362726936) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 29180138181) (lf 16515252404264) (lf 29180138181) (lf 29180138181)) (node (lf 31333388969) (lf 64022588) (lf 31333388969) (lf 31333388969)) (lf 201023))) (node (node (node (lf 39654023) (lf 26210220048) (lf 39654023) (lf 39654023)) (node (lf 25681548943) (lf 14596199980056) (lf 25681548943) (lf 25681548943)) (node (lf 32401365649) (lf 16520084242508) (lf 32401365649) (lf 32401365649)) (lf 8953285932850350)) (node (node (lf 27824823947) (lf 21918969886) (lf 27824823947) (lf 27824823947)) (node (lf 50686633) (lf 14591904996380) (lf 50686633) (lf 50686633)) (node (lf 48733) (lf 26342361096) (lf 48733) (lf 48733)) (lf 66973427)) (node (node (lf 81563) (lf 13213483677712) (lf 81563) (lf 81563)) (node (lf 98881) (lf 32243769372) (lf 98881) (lf 98881)) (node (lf 124611) (lf 17616119817252) (lf 124611) (lf 124611)) (lf 34560669936)) (node (node (lf 7394315783) (lf 14591099686936) (lf 7394315783) (lf 7394315783)) (node (lf 61710027) (lf 8949360842271790) (lf 61710027) (lf 61710027)) (node (lf 62248651) (lf 31736256616) (lf 62248651) (lf 62248651)) (lf 218445))) (node (node (node (lf 27015844487) (lf 24470383640) (lf 27015844487) (lf 27015844487)) (node (lf 47539859) (lf 17349552955416) (lf 47539859) (lf 47539859)) (node (lf 6128983214411523092) (lf 33855434848) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34557254377)) (node (node (lf 38084233) (lf 26220216374) (lf 38084233) (lf 38084233)) (node (lf 33604326554) (lf 17478939338780) (lf 33604326554) (lf 33604326554)) (node (lf 114331) (lf 37255182) (lf 114331) (lf 114331)) (lf 33355371)) (node (node (lf 7824008685366414) (lf 7190000759236624) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 27567426181) (lf 6767790170073118) (lf 27567426181) (lf 27567426181)) (node (lf 61196965) (lf 27960844326) (lf 61196965) (lf 61196965)) (lf 198933)) (node (node (lf 14103629349) (lf 14179586563096) (lf 14103629349) (lf 14103629349)) (node (lf 62235341) (lf 13218323922996) (lf 62235341) (lf 62235341)) (node (lf 34020383467) (lf 16793084132412) (lf 34020383467) (lf 34020383467)) (lf 207763))))) (node (node (node (node (node (lf 34309) (lf 218465) (lf 34309) (lf 34309)) (node (lf 44387977) (lf 17340694551576) (lf 44387977) (lf 44387977)) (node (lf 14919441995) (lf 14042957649972) (lf 14919441995) (lf 14919441995)) (node (lf 34020383461) (lf 15970863194172) (lf 34020383461) (lf 34020383461))) (node (node (lf 11564235426948) (lf 27431573528) (lf 11564235426948) (lf 11564235426948)) (node (lf 8527149196461202) (lf 11566088993820) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32941386389) (lf 58530830) (lf 32941386389) (lf 32941386389)) (lf 16593399697616)) (node (node (lf 13380115) (lf 14045667956808) (lf 13380115) (lf 13380115)) (node (lf 8740166173) (lf 14592978742300) (lf 8740166173) (lf 8740166173)) (node (lf 104091) (lf 6274108103346196) (lf 104091) (lf 104091)) (lf 66975475)) (node (node (lf 8139281) (lf 14038125811728) (lf 8139281) (lf 8139281)) (node (lf 30791797381) (lf 12528176360478) (lf 30791797381) (lf 30791797381)) (node (lf 64342693) (lf 13078997006374) (lf 64342693) (lf 64342693)) (lf 220441))) (node (node (node (lf 99979) (lf 216433) (lf 99979) (lf 99979)) (node (lf 61693611) (lf 14592978742296) (lf 61693611) (lf 61693611)) (node (lf 107089) (lf 17479207796790) (lf 107089) (lf 107089)) (node (lf 17075330667) (lf 17624996046952) (lf 17075330667) (lf 17075330667))) (node (node (lf 53813899) (lf 26216517660) (lf 53813899) (lf 53813899)) (node (lf 32930883237) (lf 11979749609500) (lf 32930883237) (lf 32930883237)) (node (lf 111315) (lf 58558532) (lf 111315) (lf 111315)) (lf 16808995429)) (node (node (lf 28635900563) (lf 34134096992) (lf 28635900563) (lf 28635900563)) (node (lf 17062723119) (lf 14183076237340) (lf 17062723119) (lf 17062723119)) (node (lf 66435789) (lf 8597238751192084) (lf 66435789) (lf 66435789)) (lf 34560404189)) (node (node (lf 18979) (lf 28476192792) (lf 18979) (lf 18979)) (node (lf 14112034373) (lf 16513910226974) (lf 14112034373) (lf 14112034373)) (node (lf 8671741968485542) (lf 16790399776810) (lf 8671741968485542) (lf 8671741968485542)) (lf 197939))) (node (node (node (lf 100997) (lf 215421) (lf 100997) (lf 100997)) (node (lf 14910510631) (lf 26868748312) (lf 14910510631) (lf 14910510631)) (node (lf 13040390673) (lf 7262026287585352) (lf 13040390673) (lf 13040390673)) (lf 34288293583)) (node (node (lf 4866635143709728262) (lf 32255041564) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 50163351) (lf 14591636559900) (lf 50163351) (lf 50163351)) (node (lf 25473621) (lf 34420670056) (lf 25473621) (lf 25473621)) (lf 17350255036596)) (node (node (lf 48049799) (lf 19352530960) (lf 48049799) (lf 48049799)) (node (lf 50163375) (lf 17344989535260) (lf 50163375) (lf 50163375)) (node (lf 120549) (lf 43022372) (lf 120549) (lf 120549)) (lf 34560929471)) (node (node (lf 23264053893) (lf 21231582232) (lf 23264053893) (lf 23264053893)) (node (lf 8177645701663940) (lf 12392616454188) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524007557320) (lf 31993683006) (lf 16524007557320) (lf 16524007557320)) (lf 200005))) (node (node (node (lf 52240007) (lf 17578008) (lf 52240007) (lf 52240007)) (node (lf 32123997839) (lf 17482429013016) (lf 32123997839) (lf 32123997839)) (node (lf 16520780026000) (lf 14596203128910) (lf 16520780026000) (lf 16520780026000)) (lf 15195230801)) (node (node (lf 27829026447) (lf 23396663342) (lf 27829026447) (lf 27829026447)) (node (lf 50425000) (lf 17478134029340) (lf 50425000) (lf 50425000)) (node (lf 63059) (lf 67178504) (lf 63059) (lf 63059)) (lf 17487962426550)) (node (node (lf 9998691925767188) (lf 19358824464) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 35395) (lf 17488603052060) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 8316590553594916) (lf 28627557) (lf 28627557)) (lf 199939)) (node (node (lf 24606232199) (lf 17477328719896) (lf 24606232199) (lf 24606232199)) (node (lf 11687544482993220) (lf 8950048037044270) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65918635) (lf 32811051116) (lf 65918635) (lf 65918635)) (lf 201041)))) (node (node (node (node (lf 4650039322884967428) (lf 202083) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61166245) (lf 13768073439256) (lf 61166245) (lf 61166245)) (node (lf 6020121941324106766) (lf 16516863017012) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408705709) (lf 34420609084) (lf 32408705709) (lf 32408705709))) (node (node (lf 13766481744518) (lf 28505319448) (lf 13766481744518) (lf 13766481744518)) (node (lf 15719492147) (lf 12528165338140) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530516) (lf 15349983509524) (lf 8600134121530516) (lf 8600134121530516)) (lf 30729779)) (node (node (lf 47000211) (lf 14595960645708) (lf 47000211) (lf 47000211)) (node (lf 16793233965) (lf 17341768297500) (lf 16793233965) (lf 16793233965)) (node (lf 25475669) (lf 17614236567572) (lf 25475669) (lf 25475669)) (lf 128747)) (node (node (lf 25443857) (lf 17336668045328) (lf 25443857) (lf 25443857)) (node (lf 8036632797480068) (lf 7472302250819614) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577927) (lf 8386959566732326) (lf 27577927) (lf 27577927)) (lf 218399))) (node (node (node (lf 68101) (lf 211321) (lf 68101) (lf 68101)) (node (lf 14641550885) (lf 17341768297496) (lf 14641550885) (lf 14641550885)) (node (lf 10892384785) (lf 13769690353728) (lf 10892384785) (lf 10892384785)) (lf 15195741743)) (node (node (lf 53828241) (lf 24201947164) (lf 53828241) (lf 53828241)) (node (lf 32930876053) (lf 14591099686940) (lf 32930876053) (lf 32930876053)) (node (lf 111255) (lf 60931688) (lf 111255) (lf 111255)) (lf 16271059509)) (node (node (lf 28501420690) (lf 19334705168) (lf 28501420690) (lf 28501420690)) (node (lf 17062194719) (lf 17344184225820) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 16237689075732) (lf 65119) (lf 65119)) (lf 17626208790764)) (node (node (lf 84643) (lf 33855387672) (lf 84643) (lf 84643)) (node (lf 10890807817) (lf 8882975679766558) (lf 10890807817) (lf 10890807817)) (node (lf 16270021193) (lf 31722100786) (lf 16270021193) (lf 16270021193)) (lf 214327))) (node (node (node (lf 69127) (lf 211867) (lf 69127) (lf 69127)) (node (lf 14914706983) (lf 14183613110296) (lf 14914706983) (lf 14914706983)) (node (lf 32401366733) (lf 8458432386473032) (lf 32401366733) (lf 32401366733)) (lf 32138698415)) (node (node (lf 21378702983) (lf 33855407644) (lf 21378702983) (lf 21378702983)) (node (lf 25683650199) (lf 17340426115100) (lf 25683650199) (lf 25683650199)) (node (lf 25473609) (lf 8596275067897864) (lf 25473609) (lf 25473609)) (lf 17350251358388)) (node (node (lf 9857674860046344) (lf 17474107486224) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 66944687) (lf 28485658652) (lf 66944687) (lf 66944687)) (node (lf 120551) (lf 31181557796) (lf 120551) (lf 120551)) (lf 9024756338244798)) (node (node (lf 6345029317903492) (lf 17475986537496) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8177645701663880) (lf 14591639726124) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16524007542952) (lf 31726819396) (lf 16524007542952) (lf 16524007542952)) (lf 201031))) (node (node (node (lf 70153) (lf 22591328280) (lf 70153) (lf 70153)) (node (lf 16380782793870) (lf 17345794844696) (lf 16380782793870) (lf 16380782793870)) (node (lf 108227) (lf 16521157984340) (lf 108227) (lf 108227)) (lf 25303962406992)) (node (node (lf 7259959083474570) (lf 12531118139427) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 50157211) (lf 14042952394780) (lf 50157211) (lf 50157211)) (node (lf 114397) (lf 16236078462984) (lf 114397) (lf 114397)) (lf 13237654830239832)) (node (node (lf 21381328527) (lf 6766276462525456) (lf 21381328527) (lf 21381328527)) (node (lf 104131) (lf 11566103679006) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 17623904475172) (lf 28625445) (lf 28625445)) (lf 220075)) (node (node (lf 6415535501558918) (lf 13217241782296) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 54893259) (lf 23385391150) (lf 54893259) (lf 54893259)) (node (lf 16805844557) (lf 67233908) (lf 16805844557) (lf 16805844557)) (lf 218453)))) (node (node (node (node (lf 83589) (lf 207209) (lf 83589) (lf 83589)) (node (lf 87595) (lf 24184383512) (lf 87595) (lf 87595)) (node (lf 32132931275) (lf 13218592358454) (lf 32132931275) (lf 32132931275)) (node (lf 34019318445) (lf 34423760956) (lf 34019318445) (lf 34019318445))) (node (node (lf 73355) (lf 31475224) (lf 73355) (lf 73355)) (node (lf 8201194005) (lf 14177439071260) (lf 8201194005) (lf 8201194005)) (node (lf 48729) (lf 58543142) (lf 48729) (lf 48729)) (lf 65924851)) (node (node (lf 76309) (lf 28505325652) (lf 76309) (lf 76309)) (node (lf 11126791401138220) (lf 14182002491420) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 24422989) (lf 22855832596) (lf 24422989) (lf 24422989)) (lf 13378667733375036)) (node (node (lf 25442841) (lf 23096997912) (lf 25442841) (lf 25442841)) (node (lf 54366919) (lf 13765126950942) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 44595242) (lf 62771943) (lf 62771943)) (lf 208165))) (node (node (node (lf 18098693) (lf 217465) (lf 18098693) (lf 18098693)) (node (lf 45438629) (lf 14182002491416) (lf 45438629) (lf 45438629)) (node (lf 15192072783) (lf 14182007217216) (lf 15192072783) (lf 15192072783)) (lf 32409245391)) (node (node (lf 14041896522884) (lf 25812566044) (lf 14041896522884) (lf 14041896522884)) (node (lf 10915272581735446) (lf 17339889242140) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114375) (lf 62504558) (lf 114375) (lf 114375)) (lf 34021435093)) (node (node (lf 8139287) (lf 11976528375824) (lf 8139287) (lf 8139287)) (node (lf 50691759) (lf 16520084232220) (lf 50691759) (lf 50691759)) (node (lf 114335) (lf 8600949602963476) (lf 114335) (lf 114335)) (lf 17626207213788)) (node (node (lf 7125357093) (lf 11978407427096) (lf 7125357093) (lf 7125357093)) (node (lf 5912387943877872648) (lf 13216713310248) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489131342348980264) (lf 60870716) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 203069))) (node (node (node (lf 18619911) (lf 219519) (lf 18619911) (lf 18619911)) (node (lf 25681548967) (lf 27411912728) (lf 25681548967) (lf 25681548967)) (node (lf 32401366673) (lf 14183617829964) (lf 32401366673) (lf 32401366673)) (lf 8460704723606702)) (node (node (lf 27824824975) (lf 13216058474526) (lf 27824824975) (lf 27824824975)) (node (lf 50687669) (lf 13217510218780) (lf 50687669) (lf 50687669)) (node (lf 23368217) (lf 17615038731272) (lf 23368217) (lf 23368217)) (lf 31780455)) (node (node (lf 7616011) (lf 11976528377872) (lf 7616011) (lf 7616011)) (node (lf 34275683999) (lf 31506460) (lf 34275683999) (lf 34275683999)) (node (lf 124651) (lf 67192868) (lf 124651) (lf 124651)) (lf 34560932545)) (node (node (lf 8034429470852228) (lf 13766462820376) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 54368971) (lf 17477865619500) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 31729965136) (lf 29152811) (lf 29152811)) (lf 211277))) (node (node (node (lf 4758337233298133510) (lf 26218093592) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 10774259140945442) (lf 33855422488) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 15725791765) (lf 32243769440) (lf 15725791765) (lf 15725791765)) (lf 34557255401)) (node (node (lf 4464137) (lf 24201969716) (lf 4464137) (lf 4464137)) (node (lf 25548117146) (lf 16516862994460) (lf 25548117146) (lf 25548117146)) (node (lf 113307) (lf 17624165571592) (lf 113307) (lf 113307)) (lf 33356411)) (node (node (lf 15281266963606) (lf 11839102539792) (lf 15281266963606) (lf 15281266963606)) (node (lf 5840189336398889988) (lf 6767377853209630) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 23934297126) (lf 62247653) (lf 62247653)) (lf 210187)) (node (node (lf 8104935922943110) (lf 12392873352216) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 31864494789) (lf 12531129150516) (lf 31864494789) (lf 31864494789)) (node (lf 16805841453) (lf 17624981891122) (lf 16805841453) (lf 16805841453)) (lf 214359)))) (node (node (node (node (lf 83591) (lf 207215) (lf 83591) (lf 83591)) (node (lf 45963947) (lf 17478939338776) (lf 45963947) (lf 45963947)) (node (lf 7825252091006094) (lf 8951423500331062) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8882986311850156) (lf 8319482677219408) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 44899979) (lf 33865660440) (lf 44899979) (lf 44899979)) (node (lf 10844766129644564) (lf 21237873692) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 60999) (lf 108092) (lf 60999) (lf 60999)) (lf 125557)) (node (node (lf 11422413333) (lf 42791008) (lf 11422413333) (lf 11422413333)) (node (lf 8740695599) (lf 25801293852) (lf 8740695599) (lf 8740695599)) (node (lf 24418845) (lf 31714236436) (lf 24418845) (lf 24418845)) (lf 34560407285)) (node (node (lf 17052177) (lf 25786595352) (lf 17052177) (lf 17052177)) (node (lf 54365831) (lf 8880501778585630) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 31720003626) (lf 62770887) (lf 62770887)) (lf 197931))) (node (node (node (lf 43324037) (lf 201607) (lf 43324037) (lf 43324037)) (node (lf 31720821924) (lf 25801293848) (lf 31720821924) (lf 31720821924)) (node (lf 15192072781) (lf 16518473629760) (lf 15192072781) (lf 15192072781)) (lf 32409243311)) (node (node (lf 73231) (lf 28496930844) (lf 73231) (lf 73231)) (node (lf 48064167) (lf 13217241782300) (lf 48064167) (lf 48064167)) (node (lf 102039) (lf 131295) (lf 102039) (lf 102039)) (lf 34021427893)) (node (node (lf 41758355) (lf 13763241586704) (lf 41758355) (lf 41758355)) (node (lf 34276212407) (lf 14596199980060) (lf 34276212407) (lf 34276212407)) (node (lf 54887) (lf 17624974026772) (lf 54887) (lf 54887)) (lf 13449173914926142)) (node (node (lf 5263725831013024772) (lf 13765120637976) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 31327621829) (lf 22580084776) (lf 31327621829) (lf 31327621829)) (node (lf 32407669449) (lf 131132) (lf 32407669449) (lf 32407669449)) (lf 209815))) (node (node (node (lf 43848327) (lf 13422884311056) (lf 43848327) (lf 43848327)) (node (lf 32128196267) (lf 27674057752) (lf 32128196267) (lf 32128196267)) (node (lf 32401363601) (lf 27411923020) (lf 32401363601) (lf 32401363601)) (lf 123505)) (node (node (lf 27829018251) (lf 13423695911976) (lf 27829018251) (lf 27829018251)) (node (lf 25817606312) (lf 23379074076) (lf 25817606312) (lf 25817606312)) (node (lf 47699) (lf 27952979976) (lf 47699) (lf 47699)) (lf 64874167)) (node (node (lf 79507) (lf 13763241588752) (lf 79507) (lf 79507)) (node (lf 17071677) (lf 17349552955420) (lf 17071677) (lf 17071677)) (node (lf 124579) (lf 14315683870756) (lf 124579) (lf 124579)) (lf 34560669888)) (node (node (lf 5299825134215644166) (lf 22573764632) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 54367883) (lf 7190829419495470) (lf 54367883) (lf 54367883)) (node (lf 62248619) (lf 32004693096) (lf 62248619) (lf 62248619)) (lf 210255))) (node (node (node (lf 22720877189) (lf 26220194840) (lf 22720877189) (lf 22720877189)) (node (lf 63793843) (lf 17486992433176) (lf 63793843) (lf 63793843)) (node (lf 6128982939130169364) (lf 34124394592) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 32408720081)) (node (node (lf 54862479) (lf 17480967322678) (lf 54862479) (lf 54862479)) (node (lf 33601180826) (lf 13218583964700) (lf 33601180826) (lf 33601180826)) (node (lf 108235) (lf 31712663566) (lf 108235) (lf 108235)) (lf 66976507)) (node (node (lf 8141337) (lf 12388858357776) (lf 8141337) (lf 8141337)) (node (lf 30791799493) (lf 7190002638284830) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 31182082086) (lf 64346853) (lf 64346853)) (lf 199957)) (node (node (lf 14103629321) (lf 14591904996376) (lf 14103629321) (lf 14103629321)) (node (lf 58038981) (lf 8879680097648692) (lf 58038981) (lf 58038981)) (node (lf 32408721101) (lf 14319978842172) (lf 32408721101) (lf 32408721101)) (lf 211297))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 5639) (lf 5639)) (node (lf 61166247) (lf 17478134029336) (lf 61166247) (lf 61166247)) (node (lf 14919441991) (lf 14180396604468) (lf 14919441991) (lf 14919441991)) (node (lf 32408718029) (lf 34414305340) (lf 32408718029) (lf 32408718029))) (node (node (lf 13763258682500) (lf 27691621400) (lf 13763258682500) (lf 13763258682500)) (node (lf 92725) (lf 11840967949340) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 55388180) (lf 32939281045) (lf 32939281045)) (lf 17624595028176)) (node (node (lf 4938833749578622995) (lf 14183106911304) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16794286637) (lf 24452819996) (lf 16794286637) (lf 16794286637)) (node (lf 128667) (lf 11289874155540) (lf 128667) (lf 128667)) (lf 66975467)) (node (node (lf 17055257) (lf 14587881629712) (lf 17055257) (lf 17055257)) (node (lf 7473132551373956) (lf 8949358694788126) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 13491315439654) (lf 60132005) (lf 60132005)) (lf 220445))) (node (node (node (lf 83603) (lf 218023) (lf 83603) (lf 83603)) (node (lf 8245123388097674) (lf 24452819992) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 10892384841) (lf 8954172279420982) (lf 10892384841) (lf 10892384841)) (lf 17075330663)) (node (node (lf 53828235) (lf 23128201244) (lf 53828235) (lf 53828235)) (node (lf 47532693) (lf 13216704909340) (lf 47532693) (lf 47532693)) (node (lf 114393) (lf 55418960) (lf 114393) (lf 114393)) (lf 16808995413)) (node (node (lf 28635900549) (lf 34142485600) (lf 28635900549) (lf 28635900549)) (node (lf 17062723103) (lf 14595394670620) (lf 17062723103) (lf 17062723103)) (node (lf 33880910028) (lf 17616115622932) (lf 33880910028) (lf 33880910028)) (lf 34560400093)) (node (node (lf 20003) (lf 25180184) (lf 20003) (lf 20003)) (node (lf 9816541705) (lf 21237907486) (lf 9816541705) (lf 9816541705)) (node (lf 119401) (lf 17623369175082) (lf 119401) (lf 119401)) (lf 212277))) (node (node (node (lf 43330181) (lf 217469) (lf 43330181) (lf 43330181)) (node (lf 14914706987) (lf 16519547359256) (lf 14914706987) (lf 14914706987)) (node (lf 15192072721) (lf 14045642004552) (lf 15192072721) (lf 15192072721)) (lf 34288293551)) (node (node (lf 21378702987) (lf 42790940) (lf 21378702987) (lf 21378702987)) (node (lf 64847543) (lf 23110637596) (lf 64847543) (lf 64847543)) (node (lf 23374409) (lf 22047377416) (lf 23374409) (lf 23374409)) (lf 17350255028404)) (node (node (lf 6565397) (lf 16512031141904) (lf 6565397) (lf 6565397)) (node (lf 50163359) (lf 17482429013020) (lf 50163359) (lf 50163359)) (node (lf 124645) (lf 25544391716) (lf 124645) (lf 124645)) (lf 34560925375)) (node (node (lf 24337795717) (lf 16513910193176) (lf 24337795717) (lf 24337795717)) (node (lf 7614145052117128) (lf 12530055408684) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16524007557288) (lf 32798992446) (lf 16524007557288) (lf 16524007557288)) (lf 204101))) (node (node (node (lf 43855495) (lf 51132440) (lf 43855495) (lf 43855495)) (node (lf 32128196239) (lf 28479367192) (lf 32128196239) (lf 32128196239)) (node (lf 16520779501712) (lf 16520352677966) (lf 16520779501712) (lf 16520779501712)) (lf 12955629021876304)) (node (node (lf 6132957785691270) (lf 26218119214) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 50423976) (lf 12531118139420) (lf 50423976) (lf 50423976)) (node (lf 63051) (lf 13487288907784) (lf 63051) (lf 63051)) (lf 13237654830239832)) (node (node (lf 81439) (lf 17336668010512) (lf 81439) (lf 81439)) (node (lf 36419) (lf 6133646834028574) (lf 36419) (lf 36419)) (node (lf 30724709) (lf 8386959298296868) (lf 30724709) (lf 30724709)) (lf 203659)) (node (node (lf 31052354215) (lf 11980286482456) (lf 31052354215) (lf 31052354215)) (node (lf 11688645606021706) (lf 14042152343598) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 61707947) (lf 67229804) (lf 61707947) (lf 61707947)) (lf 211285)))) (node (node (node (node (lf 69253) (lf 207203) (lf 69253) (lf 69253)) (node (lf 31317117577) (lf 14042952394776) (lf 31317117577) (lf 31317117577)) (node (lf 6020685853485732878) (lf 24190697524) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34019330765) (lf 16799258171452) (lf 34019330765) (lf 34019330765))) (node (node (lf 13766481744516) (lf 42778648) (lf 13766481744516) (lf 13766481744516)) (node (lf 7126927893) (lf 13215362726940) (lf 7126927893) (lf 7126927893)) (node (lf 8599858840176788) (lf 55396388) (lf 8599858840176788) (lf 8599858840176788)) (lf 64875251)) (node (node (lf 47001235) (lf 17482178690124) (lf 47001235) (lf 47001235)) (node (lf 16793233949) (lf 17479207775260) (lf 16793233949) (lf 16793233949)) (node (lf 25475661) (lf 22318959636) (lf 25475661) (lf 25475661)) (lf 129661)) (node (node (lf 25461279) (lf 17474107523088) (lf 25461279) (lf 25461279)) (node (lf 101959) (lf 13215371132958) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 17623904999462) (lf 27577895) (lf 27577895)) (lf 198949))) (node (node (node (lf 9703941) (lf 213369) (lf 9703941) (lf 9703941)) (node (lf 14645746219) (lf 17479207775256) (lf 14645746219) (lf 14645746219)) (node (lf 13040393801) (lf 8458018995867712) (lf 13040393801) (lf 13040393801)) (lf 17074789935)) (node (node (lf 53828229) (lf 26219669532) (lf 53828229) (lf 53828229)) (node (lf 16791892478100) (lf 22573764636) (lf 16791892478100) (lf 16791892478100)) (node (lf 108231) (lf 61974124) (lf 108231) (lf 108231)) (lf 16807930421)) (node (node (lf 14592727393412) (lf 10877012553744) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062190623) (lf 14183613110300) (lf 17062190623) (lf 17062190623)) (node (lf 48671) (lf 16787446986772) (lf 48671) (lf 48671)) (lf 17626208790748)) (node (node (lf 85667) (lf 34124347416) (lf 85667) (lf 85667)) (node (lf 14112033289) (lf 11842323765288) (lf 14112033289) (lf 14112033289)) (node (lf 16270021161) (lf 49839164) (lf 16270021161) (lf 16270021161)) (lf 217399))) (node (node (node (lf 3936775) (lf 213375) (lf 3936775) (lf 3936775)) (node (lf 14910508559) (lf 14595931543576) (lf 14910508559) (lf 14910508559)) (node (lf 28105874065) (lf 16519547371592) (lf 28105874065) (lf 28105874065)) (lf 34288279215)) (node (node (lf 23526186631) (lf 34134096924) (lf 23526186631) (lf 23526186631)) (node (lf 33201942195) (lf 17477865592860) (lf 33201942195) (lf 33201942195)) (node (lf 31769177) (lf 22315813896) (lf 31769177) (lf 31769177)) (lf 126583)) (node (node (lf 79387) (lf 10877012555792) (lf 79387) (lf 79387)) (node (lf 66944671) (lf 17345794844700) (lf 66944671) (lf 66944671)) (node (lf 124647) (lf 31718430756) (lf 124647) (lf 124647)) (lf 9024755801373886)) (node (node (lf 8034429471640226) (lf 11842310131736) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8177645701662856) (lf 16515789275180) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524007018664) (lf 32800565316) (lf 16524007018664) (lf 16524007018664)) (lf 206151))) (node (node (node (lf 9808654857) (lf 26216517656) (lf 9808654857) (lf 9808654857)) (node (lf 16380782791822) (lf 17483234322456) (lf 16380782791822) (lf 16380782791822)) (node (lf 124627) (lf 28485664852) (lf 124627) (lf 124627)) (lf 32409246441)) (node (node (lf 7259959083474566) (lf 12531121548340) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 65896107) (lf 14180391872540) (lf 65896107) (lf 65896107)) (node (lf 113363) (lf 34395420680) (lf 113363) (lf 113363)) (lf 25854794584152)) (node (node (lf 25677346447) (lf 10877029858320) (lf 25677346447) (lf 25677346447)) (node (lf 100933) (lf 8948396622106654) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 17624172911652) (lf 30722629) (lf 30722629)) (lf 222127)) (node (node (lf 8104935923207842) (lf 23110637592) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 31863445189) (lf 17340694577198) (lf 31863445189) (lf 31863445189)) (node (lf 16806894157) (lf 16791473518642) (lf 16806894157) (lf 16806894157)) (lf 221525)))) (node (node (node (node (lf 99973) (lf 209257) (lf 99973) (lf 99973)) (node (lf 10492233332577826) (lf 16516862994456) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 32132931215) (lf 14043226085430) (lf 32132931215) (lf 32132931215)) (node (lf 8882986311862476) (lf 8601367556971582) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 79499) (lf 42790936) (lf 79499) (lf 79499)) (node (lf 15719492133) (lf 14589757504540) (lf 15719492133) (lf 15719492133)) (node (lf 45639) (lf 55399466) (lf 45639) (lf 45639)) (lf 64874163)) (node (node (lf 7121154581) (lf 17345813477460) (lf 7121154581) (lf 7121154581)) (node (lf 11126791401134108) (lf 14594320924700) (lf 11126791401134108) (lf 11126791401134108)) (node (lf 32815701) (lf 38828052) (lf 32815701) (lf 32815701)) (lf 13378667733366844)) (node (node (lf 17054225) (lf 23365957656) (lf 17054225) (lf 17054225)) (node (lf 60658375) (lf 14040004859934) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 26351274026) (lf 64869095) (lf 64869095)) (lf 197927))) (node (node (node (lf 18106885) (lf 219513) (lf 18106885) (lf 18106885)) (node (lf 31855040165) (lf 14594320924696) (lf 31855040165) (lf 31855040165)) (node (lf 13040393745) (lf 8458431312731200) (lf 13040393745) (lf 13040393745)) (lf 32409245359)) (node (node (lf 27425579146) (lf 26222821404) (lf 27425579146) (lf 27425579146)) (node (lf 10915271640894486) (lf 11980286482460) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 126687) (lf 64071284) (lf 126687) (lf 126687)) (lf 34021435061)) (node (node (lf 14430743) (lf 12388846809104) (lf 14430743) (lf 14430743)) (node (lf 50691743) (lf 27411912732) (lf 50691743) (lf 50691743)) (node (lf 12391577405141072) (lf 17623363407892) (lf 12391577405141072) (lf 12391577405141072)) (lf 130687)) (node (node (lf 6050564613) (lf 12390725860376) (lf 6050564613) (lf 6050564613)) (node (lf 28104298181) (lf 14041347037224) (lf 28104298181) (lf 28104298181)) (node (lf 32407670473) (lf 61921340) (lf 32407670473) (lf 32407670473)) (lf 205117))) (node (node (node (lf 18632199) (lf 221567) (lf 18632199) (lf 18632199)) (node (lf 23533014671) (lf 17344721098776) (lf 23533014671) (lf 23533014671)) (node (lf 32401365705) (lf 8458432923343948) (lf 32401365705) (lf 32401365705)) (lf 8953355324464302)) (node (node (lf 27829019279) (lf 21918957598) (lf 27829019279) (lf 27829019279)) (node (lf 48065193) (lf 14042147085340) (lf 48065193) (lf 48065193)) (node (lf 31765017) (lf 35682312) (lf 31765017) (lf 31765017)) (lf 31780407)) (node (node (lf 41760403) (lf 12388846811152) (lf 41760403) (lf 41760403)) (node (lf 34275679903) (lf 33855422492) (lf 34275679903) (lf 34275679903)) (node (lf 120515) (lf 12254094320676) (lf 120515) (lf 120515)) (lf 34560926401)) (node (node (lf 85543) (lf 14041341775896) (lf 85543) (lf 85543)) (node (lf 61709003) (lf 12392884889646) (lf 61709003) (lf 61709003)) (node (lf 62773995) (lf 31998401616) (lf 62773995) (lf 62773995)) (lf 212301))) (node (node (node (lf 4758337233298133508) (lf 24201947160) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 48065203) (lf 34124382232) (lf 48065203) (lf 48065203)) (node (lf 6128983214411523140) (lf 17349552955488) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32409244369)) (node (node (lf 21242383) (lf 26219692084) (lf 21242383) (lf 21242383)) (node (lf 33604330666) (lf 24190674972) (lf 33604330666) (lf 33604330666)) (node (lf 114379) (lf 17624970881032) (lf 114379) (lf 114379)) (lf 32831083)) (node (node (lf 15281266963598) (lf 11976541494288) (lf 15281266963598) (lf 15281266963598)) (node (lf 5840189336935760900) (lf 11978420542494) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 43546662) (lf 64344805) (lf 64344805)) (lf 206095)) (node (node (lf 86569) (lf 12530312829976) (lf 86569) (lf 86569)) (node (lf 54893253) (lf 8456780434664500) (lf 54893253) (lf 54893253)) (node (lf 16805829165) (lf 16243326221372) (lf 16805829165) (lf 16805829165)) (lf 218455)))) (node (node (node (node (lf 99975) (lf 211313) (lf 99975) (lf 99975)) (node (lf 31587130027) (lf 13218583964696) (lf 31587130027) (lf 31587130027)) (node (lf 8389164252632206) (lf 16517131452470) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8882779749193900) (lf 17624989755472) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 53288587) (lf 34134096920) (lf 53288587) (lf 53288587)) (node (lf 47539877) (lf 17338547059740) (lf 47539877) (lf 47539877)) (node (lf 36375) (lf 114236) (lf 36375) (lf 36375)) (lf 16808995443)) (node (node (lf 11422415381) (lf 51179616) (lf 11422415381) (lf 11422415381)) (node (lf 8740695583) (lf 17343110479900) (lf 8740695583) (lf 8740695583)) (node (lf 32815645) (lf 32787982356) (lf 32815645) (lf 32815645)) (lf 34560407277)) (node (node (lf 25440785) (lf 26862434328) (lf 25440785) (lf 25440785)) (node (lf 60657287) (lf 8950870523287582) (lf 60657287) (lf 60657287)) (node (lf 62770855) (lf 31988440106) (lf 62770855) (lf 62770855)) (lf 199979))) (node (node (node (lf 51712645) (lf 211325) (lf 51712645) (lf 51712645)) (node (lf 89647) (lf 17343110479896) (lf 89647) (lf 89647)) (node (lf 13040392721) (lf 25801310272) (lf 13040392721) (lf 13040392721)) (lf 34288819919)) (node (node (lf 10615529999) (lf 28505319452) (lf 10615529999) (lf 10615529999)) (node (lf 48064151) (lf 13766999693340) (lf 48064151) (lf 48064151)) (node (lf 126615) (lf 25523158076) (lf 126615) (lf 126615)) (lf 34021419701)) (node (node (lf 48049811) (lf 14038120542224) (lf 48049811) (lf 48049811)) (node (lf 25954180767) (lf 27674057756) (lf 25954180767) (lf 25954180767)) (node (lf 58987) (lf 5992772710976548) (lf 58987) (lf 58987)) (lf 13449173378055230)) (node (node (lf 5263726380768838660) (lf 14039999593496) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 28104297097) (lf 17339889270824) (lf 28104297097) (lf 28104297097)) (node (lf 32407669417) (lf 26356516926) (lf 32407669417) (lf 32407669417)) (lf 211265))) (node (node (node (lf 52236935) (lf 26210254864) (lf 52236935) (lf 52236935)) (node (lf 32123999887) (lf 16520352668696) (lf 32123999887) (lf 32123999887)) (node (lf 16520780028104) (lf 17344721109068) (lf 16520780028104) (lf 16520780028104)) (lf 15195757161)) (node (node (lf 23529856647) (lf 26216546344) (lf 23529856647) (lf 23529856647)) (node (lf 25817606312) (lf 16516057685020) (lf 25817606312) (lf 25817606312)) (node (lf 47691) (lf 31174217736) (lf 47691) (lf 47691)) (lf 66973415)) (node (node (lf 79499) (lf 14587878455312) (lf 79499) (lf 79499)) (node (lf 42966744124) (lf 17486992433180) (lf 42966744124) (lf 42966744124)) (node (lf 100003) (lf 15964957603876) (lf 100003) (lf 100003)) (lf 34560663744)) (node (node (lf 24607806119) (lf 16515252375576) (lf 24607806119) (lf 24607806119)) (node (lf 8247326714725514) (lf 7261198164197422) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65920747) (lf 32810002536) (lf 65920747) (lf 65920747)) (lf 215375))) (node (node (node (lf 27015844485) (lf 25812566040) (lf 27015844485) (lf 27015844485)) (node (lf 48064147) (lf 33855434776) (lf 48064147) (lf 48064147)) (node (lf 32940337861) (lf 17488603052128) (lf 32940337861) (lf 32940337861)) (lf 34557254353)) (node (node (lf 28089589385) (lf 14044585826368) (lf 28089589385) (lf 28089589385)) (node (lf 17205417301146) (lf 13768341875740) (lf 17205417301146) (lf 17205417301146)) (node (lf 128723) (lf 32786409486) (lf 128723) (lf 128723)) (lf 66451187)) (node (node (lf 8141329) (lf 12526297312272) (lf 8141329) (lf 8141329)) (node (lf 28641168005) (lf 12390737405982) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 31718955046) (lf 62245573) (lf 62245573)) (lf 211225)) (node (node (lf 14103628297) (lf 23379074072) (lf 14103628297) (lf 14103628297)) (node (lf 62233285) (lf 7191379980619828) (lf 62233285) (lf 62233285)) (node (lf 34019333837) (lf 15969252575292) (lf 34019333837) (lf 34019333837)) (lf 213345))))) (node (node (node (node (node (lf 34311) (lf 197987) (lf 34311) (lf 34311)) (node (lf 31317118601) (lf 12531118139416) (lf 31317118601) (lf 31317118601)) (node (lf 14919441935) (lf 14592713467956) (lf 14919441935) (lf 14919441935)) (node (lf 34020383437) (lf 16248963387452) (lf 34020383437) (lf 34020383437))) (node (node (lf 7048438653193348) (lf 27700010008) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8201201189) (lf 11978407427100) (lf 8201201189) (lf 8201201189)) (node (lf 8600134121530564) (lf 58533908) (lf 8600134121530564) (lf 8600134121530564)) (lf 17624595026128)) (node (node (lf 39660179) (lf 26894712904) (lf 39660179) (lf 39660179)) (node (lf 16794286621) (lf 16517131430940) (lf 16794286621) (lf 16794286621)) (node (lf 8811378329097370) (lf 8174064210298900) (lf 8811378329097370) (lf 8811378329097370)) (lf 130811)) (node (node (lf 25443865) (lf 16512031178768) (lf 25443865) (lf 25443865)) (node (lf 8036082504795268) (lf 7050089782607902) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118375) (lf 16789862905894) (lf 118375) (lf 118375)) (lf 210207))) (node (node (node (lf 99987) (lf 219505) (lf 99987) (lf 99987)) (node (lf 88621) (lf 16517131430936) (lf 88621) (lf 88621)) (node (lf 13040393805) (lf 7191381591232576) (lf 13040393805) (lf 13040393805)) (lf 17075330639)) (node (node (lf 45425285) (lf 23396637724) (lf 45425285) (lf 45425285)) (node (lf 64318117) (lf 13766462820380) (lf 64318117) (lf 64318117)) (node (lf 111303) (lf 58564688) (lf 111303) (lf 111303)) (lf 16808995381)) (node (node (lf 24198325380) (lf 17487010528368) (lf 24198325380) (lf 24198325380)) (node (lf 8470158879) (lf 26868748316) (lf 8470158879) (lf 8470158879)) (node (lf 49759) (lf 13076581087252) (lf 49759) (lf 49759)) (lf 34021432029)) (node (node (lf 22051) (lf 32241629208) (lf 22051) (lf 22051)) (node (lf 14112034313) (lf 17338547093534) (lf 14112034313) (lf 14112034313)) (node (lf 16270021223) (lf 46692402) (lf 16270021223) (lf 16270021223)) (lf 220469))) (node (node (node (lf 51718789) (lf 219517) (lf 51718789) (lf 51718789)) (node (lf 14910510607) (lf 26875039768) (lf 14910510607) (lf 14910510607)) (node (lf 6056784125626454032) (lf 8458294947518536) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 34288291535)) (node (node (lf 23526186635) (lf 51179548) (lf 23526186635) (lf 23526186635)) (node (lf 48058007) (lf 16515789248540) (lf 48058007) (lf 48058007)) (node (lf 31765077) (lf 11288263542792) (lf 31765077) (lf 31765077)) (lf 16868812368052)) (node (node (lf 3361483273) (lf 19358822416) (lf 3361483273) (lf 3361483273)) (node (lf 66944695) (lf 28479367196) (lf 66944695) (lf 66944695)) (node (lf 117443) (lf 26349701156) (lf 117443) (lf 117443)) (lf 9024756340350174)) (node (node (lf 30783394469) (lf 21237873688) (lf 30783394469) (lf 30783394469)) (node (lf 8177095005538440) (lf 13217250181164) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8460291869348008) (lf 27968708676) (lf 8460291869348008) (lf 8460291869348008)) (lf 206149))) (node (node (node (lf 52252295) (lf 21918923800) (lf 52252295) (lf 52252295)) (node (lf 13080233331854) (lf 16521157978136) (lf 13080233331854) (lf 13080233331854)) (node (lf 43603) (lf 27680358478) (lf 43603) (lf 43603)) (lf 25303962933352)) (node (node (lf 7258857692533894) (lf 16518892544046) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50161323) (lf 13218315528220) (lf 50161323) (lf 50161323)) (node (lf 63003) (lf 14311925774344) (lf 63003) (lf 63003)) (lf 25854794590312)) (node (node (lf 16530959) (lf 17474107488272) (lf 16530959) (lf 16530959)) (node (lf 101059) (lf 6415121812836382) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 8600951750447140) (lf 27576901) (lf 27576901)) (lf 206083)) (node (node (lf 31048683143) (lf 12392604915736) (lf 31048683143) (lf 31048683143)) (node (lf 11688645605233732) (lf 14591908161582) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 8812479994762410) (lf 32811575406) (lf 8812479994762410) (lf 8812479994762410)) (lf 212309)))) (node (node (node (node (lf 71301) (lf 199017) (lf 71301) (lf 71301)) (node (lf 61166217) (lf 14180391872536) (lf 61166217) (lf 61166217)) (node (lf 6020685853485730830) (lf 17341499883572) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019330733) (lf 34421659708) (lf 34019330733) (lf 34019330733))) (node (node (lf 11279883) (lf 51167256) (lf 11279883) (lf 11279883)) (node (lf 15717393957) (lf 13765120637980) (lf 15717393957) (lf 15717393957)) (node (lf 8600133718083732) (lf 58542116) (lf 8600133718083732) (lf 8600133718083732)) (lf 65923827)) (node (node (lf 47003283) (lf 27700019278) (lf 47003283) (lf 47003283)) (node (lf 16793229853) (lf 13769684058140) (lf 16793229853) (lf 16793229853)) (node (lf 32817757) (lf 11427313110036) (lf 32817757) (lf 32817757)) (lf 16807942717)) (node (node (lf 7614993) (lf 21214279704) (lf 7614993) (lf 7614993)) (node (lf 20746823) (lf 13215377424414) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 17624173435942) (lf 29150759) (lf 29150759)) (lf 204069))) (node (node (node (lf 18092549) (lf 214393) (lf 18092549) (lf 18092549)) (node (lf 14645746213) (lf 13769684058136) (lf 14645746213) (lf 14645746213)) (node (lf 15187877449) (lf 7262025213843520) (lf 15187877449) (lf 15187877449)) (lf 6597218146260130862)) (node (node (lf 23123268740) (lf 24470383644) (lf 23123268740) (lf 23123268740)) (node (lf 93751) (lf 16515252375580) (lf 93751) (lf 93751)) (node (lf 126675) (lf 61980268) (lf 126675) (lf 126675)) (lf 15729994293)) (node (node (lf 28501420676) (lf 11564209942544) (lf 28501420676) (lf 28501420676)) (node (lf 11193036840655902) (lf 14595931543580) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 114383) (lf 34398566420) (lf 114383) (lf 114383)) (lf 17626208786652)) (node (node (lf 87715) (lf 11566088993816) (lf 87715) (lf 87715)) (node (lf 14114132489) (lf 6415535471877160) (lf 14114132489) (lf 14114132489)) (node (lf 15194165801) (lf 51415100) (lf 15194165801) (lf 15194165801)) (lf 219447))) (node (node (node (lf 10228231) (lf 215423) (lf 10228231) (lf 10228231)) (node (lf 14914706959) (lf 27405621272) (lf 14914706959) (lf 14914706959)) (node (lf 32401366729) (lf 26875052104) (lf 32401366729) (lf 32401366729)) (lf 8953355324476622)) (node (node (lf 27821153927) (lf 34142485532) (lf 27821153927) (lf 27821153927)) (node (lf 33201942183) (lf 12392873352220) (lf 33201942183) (lf 33201942183)) (node (lf 25473561) (lf 22852686856) (lf 25473561) (lf 25473561)) (lf 31780467)) (node (node (lf 8141339) (lf 11564209944592) (lf 8141339) (lf 8141339)) (node (lf 25683648159) (lf 17483234322460) (lf 25683648159) (lf 25683648159)) (node (lf 118467) (lf 31986867236) (lf 118467) (lf 118467)) (lf 8989227831901374)) (node (node (lf 8033879178167428) (lf 11979749609496) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 20748875) (lf 23116955692) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 67209284) (lf 120427) (lf 120427)) (lf 214345))) (node (node (node (lf 4758337232222555140) (lf 23128201240) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 91699) (lf 32241664024) (lf 91699) (lf 91699)) (node (lf 108179) (lf 17345794850900) (lf 108179) (lf 108179)) (lf 34557255405)) (node (node (lf 7259959083209862) (lf 13218341486644) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 47011483) (lf 14592710305820) (lf 47011483) (lf 47011483)) (node (lf 113355) (lf 8316999112361992) (lf 113355) (lf 113355)) (lf 25854794059864)) (node (node (lf 25677344399) (lf 8455126335372304) (lf 25677344399) (lf 25677344399)) (node (lf 11428729413) (lf 11840981587998) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 17624978221092) (lf 30722597) (lf 30722597)) (lf 200969)) (node (node (lf 8104385361822854) (lf 17340426115096) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 53843653) (lf 17478134054958) (lf 53843653) (lf 53843653)) (node (lf 16806894125) (lf 34406430770) (lf 16806894125) (lf 16806894125)) (lf 210263)))) (node (node (node (node (lf 71303) (lf 209261) (lf 71303) (lf 71303)) (node (lf 5372023466279846922) (lf 24190674968) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 32132404879) (lf 14180665039926) (lf 32132404879) (lf 32132404879)) (node (lf 8882986311862444) (lf 8600956045414468) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 87691) (lf 31491608) (lf 87691) (lf 87691)) (node (lf 15719492117) (lf 21231582236) (lf 15719492117) (lf 15719492117)) (node (lf 61017) (lf 58545194) (lf 61017) (lf 61017)) (lf 65922739)) (node (node (lf 11416121877) (lf 17483252431956) (lf 11416121877) (lf 11416121877)) (node (lf 11126790996121628) (lf 25795002396) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 24422941) (lf 25540197396) (lf 24422941) (lf 24422941)) (lf 13378667731269692)) (node (node (lf 25442833) (lf 24172836888) (lf 25442833) (lf 25442833)) (node (lf 52792967) (lf 8458289310373918) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 27961892906) (lf 61198023) (lf 61198023)) (lf 200999))) (node (node (node (lf 70277) (lf 221561) (lf 70277) (lf 70277)) (node (lf 62216875) (lf 25795002392) (lf 62216875) (lf 62216875)) (node (lf 13040392777) (lf 8951012525644864) (lf 13040392777) (lf 13040392777)) (lf 34288819943)) (node (node (lf 27425576068) (lf 27423184924) (lf 27425576068) (lf 27425576068)) (node (lf 10915272581729302) (lf 12392604915740) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 114327) (lf 64077428) (lf 114327) (lf 114327)) (lf 32947153589)) (node (node (lf 14433815) (lf 12526286286864) (lf 14433815) (lf 14433815)) (node (lf 66945727) (lf 17344721098780) (lf 66945727) (lf 66945727)) (node (lf 52837) (lf 17623900280852) (lf 52837) (lf 52837)) (lf 13449173917031518)) (node (node (lf 5262036981152760836) (lf 12528165338136) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 27030030985) (lf 14591102855208) (lf 27030030985) (lf 27030030985)) (node (lf 32407670441) (lf 62446652) (lf 32407670441) (lf 32407670441)) (lf 208189))) (node (node (node (lf 37556871) (lf 26210218000) (lf 37556871) (lf 37556871)) (node (lf 32123999911) (lf 17482160576536) (lf 32123999911) (lf 32123999911)) (node (lf 28105347729) (lf 14595934693452) (lf 28105347729) (lf 28105347729)) (lf 8953355323415726)) (node (node (lf 23529856651) (lf 26213924894) (lf 23529856651) (lf 23529856651)) (node (lf 50687657) (lf 14179586563100) (lf 50687657) (lf 50687657)) (node (lf 56994505) (lf 25537051656) (lf 56994505) (lf 56994505)) (lf 33353271)) (node (node (lf 41760395) (lf 12526286288912) (lf 41760395) (lf 41760395)) (node (lf 8950050333482142) (lf 34124382236) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120483) (lf 8597240898675748) (lf 120483) (lf 120483)) (lf 34560402113)) (node (node (lf 7394316839) (lf 14178781253656) (lf 7394316839) (lf 7394316839)) (node (lf 53843595) (lf 6767929756511278) (lf 53843595) (lf 53843595)) (node (lf 65919723) (lf 67215440) (lf 65919723) (lf 65919723)) (lf 216397))) (node (node (node (lf 22720877191) (lf 26219669528) (lf 22720877191) (lf 22720877191)) (node (lf 24609384083) (lf 32243769368) (lf 24609384083) (lf 24609384083)) (node (lf 6128138514200037396) (lf 17486992433248) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557255377)) (node (node (lf 21242377) (lf 17343527843892) (lf 21242377) (lf 21242377)) (node (lf 33604330650) (lf 17341499861020) (lf 33604330650) (lf 33604330650)) (node (lf 128735) (lf 22854259726) (lf 128735) (lf 128735)) (lf 33355379)) (node (node (lf 15281266961550) (lf 6415944567515152) (lf 15281266961550) (lf 15281266961550)) (node (lf 28642218693) (lf 8948808938970142) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 25544916006) (lf 61196997) (lf 61196997)) (lf 210195)) (node (node (lf 5513169417) (lf 13217510218776) (lf 5513169417) (lf 5513169417)) (node (lf 58041037) (lf 8949361647578164) (lf 58041037) (lf 58041037)) (node (lf 6561611630829422636) (lf 16380765699132) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 210267)))) (node (node (node (node (lf 75403) (lf 213361) (lf 75403) (lf 75403)) (node (lf 45438603) (lf 14043220831256) (lf 45438603) (lf 45438603)) (node (lf 8389164252630158) (lf 24459132982) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882986310277292) (lf 8601235755161704) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 53302923) (lf 21918923804) (lf 53302923) (lf 53302923)) (node (lf 47539861) (lf 17475986537500) (lf 47539861) (lf 47539861)) (node (lf 60951) (lf 58555454) (lf 60951) (lf 60951)) (lf 16271074869)) (node (node (lf 4974933053048890372) (lf 33865660512) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 17062723127) (lf 17480549957660) (lf 17062723127) (lf 17062723127)) (node (lf 58043085) (lf 67184660) (lf 58043085) (lf 58043085)) (lf 34023009005)) (node (node (lf 25461273) (lf 27400353816) (lf 25461273) (lf 25461273)) (node (lf 102985) (lf 14177443814430) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 32793749546) (lf 64868007) (lf 64868007)) (lf 216365))) (node (node (node (lf 76421) (lf 212349) (lf 76421) (lf 76421)) (node (lf 8468059687) (lf 17480549957656) (lf 8468059687) (lf 8468059687)) (node (lf 15187876369) (lf 17343110496320) (lf 15187876369) (lf 15187876369)) (lf 34288819887)) (node (node (lf 10615537167) (lf 42778652) (lf 10615537167) (lf 10615537167)) (node (lf 64843443) (lf 14041878648860) (lf 64843443) (lf 64843443)) (node (lf 8670640303869078) (lf 31703737916) (lf 8670640303869078) (lf 8670640303869078)) (lf 32943483573)) (node (node (lf 41758343) (lf 14175560019984) (lf 41758343) (lf 41758343)) (node (lf 34276212399) (lf 16520352668700) (lf 34276212399) (lf 34276212399)) (node (lf 6381115388755739682) (lf 22323153956) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 6885977045520137278)) (node (node (lf 5263726381305709572) (lf 14177439071256) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 31325522569) (lf 17477328748584) (lf 31325522569) (lf 31325522569)) (node (lf 31332864681) (lf 31188373566) (lf 31332864681) (lf 31332864681)) (lf 222127))) (node (node (node (lf 39657095) (lf 9189400) (lf 39657095) (lf 39657095)) (node (lf 25681546895) (lf 27680349208) (lf 25681546895) (lf 25681546895)) (node (lf 14390073069712) (lf 17482160586828) (lf 14390073069712) (lf 14390073069712)) (lf 15195757137)) (node (node (lf 27824823943) (lf 23128227884) (lf 27824823943) (lf 27824823943)) (node (lf 50425012) (lf 23385365532) (lf 50425012) (lf 50425012)) (node (lf 63069) (lf 31711090696) (lf 63069) (lf 63069)) (lf 66973367)) (node (node (lf 16005659) (lf 19352533008) (lf 16005659) (lf 16005659)) (node (lf 67470015) (lf 33855434780) (lf 67470015) (lf 67470015)) (node (lf 8530729332999330) (lf 16789594470436) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560139456)) (node (node (lf 23532490375) (lf 22580056088) (lf 23532490375) (lf 23532490375)) (node (lf 105037) (lf 13217518616622) (lf 105037) (lf 105037)) (node (lf 62772939) (lf 67227752) (lf 62772939) (lf 62772939)) (lf 216399))) (node (node (node (lf 27022135941) (lf 26222821400) (lf 27022135941) (lf 27022135941)) (node (lf 63794867) (lf 34124394520) (lf 63794867) (lf 63794867)) (node (lf 32940337813) (lf 58527752) (lf 32940337813) (lf 32940337813)) (lf 34557252305)) (node (node (lf 54862473) (lf 25812582464) (lf 54862473) (lf 54862473)) (node (lf 8740170285) (lf 14043220831260) (lf 8740170285) (lf 8740170285)) (node (lf 108187) (lf 16786641680398) (lf 108187) (lf 108187)) (lf 66451179)) (node (node (lf 17055261) (lf 13213492084752) (lf 17055261) (lf 17055261)) (node (lf 30791801541) (lf 8456640042919966) (lf 30791801541) (lf 30791801541)) (node (lf 62245541) (lf 32792700966) (lf 62245541) (lf 62245541)) (lf 214297)) (node (node (lf 20354934524936) (lf 16516057685016) (lf 20354934524936) (lf 20354934524936)) (node (lf 62241485) (lf 13768079740980) (lf 62241485) (lf 62241485)) (node (lf 34019333805) (lf 16244131530812) (lf 34019333805) (lf 34019333805)) (lf 215393))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4258a564248e71770ca661c988a27705ec736a8dd97b0c15201448ef23388ed243c90e76f86f630c47671c787653b3d05e4189041005c0163fc8ecd7afcae62af5d5b2989d593f5d00a3f54fb74258fb57aecb263275db33809db17adc06e0575eaf2958da27ab5da70d79da57acc6527a35eaf3148cd239e9d9e40e5ea32989ea17aac93224b856d7a9c8ce263823a3558a2e23c5dbf2349dbd2d0c8d22d05ea33a88c7e3a5504741290457a7ca463038e517a6ca463945e972d68dd93c1c8d22908d7a3c15e930cc96dd714d9ae6bb83ee6a24fc32999c513d7ca463974f572958f5e3d5900a4188fc2427881a2728e7d7a1de8a7a15e8f0eb856d7a2c3320c893d93d0d04a3d05e875e393d70c993d57a0cc0e79fca463985e7b3749e5f797907d79dc9aa28e88ce08b8d4a23c9e737928dd1794c8ce08b9e5179bc24a091805179aca660a082b20bc5e672908e61798c7a62835e4f28a9e4d797d0824165e4f3798da2233898e3529e4d789ca623a99e25796c9e227985ed795c8ce794cd4a23c5d832999d81756c68e7565e4f23c8fce3f59082402905a426908e3728e6e32e8e21792dc824165d7f3689d7d791c8ce1b788e9790cde67635e3f01b81653d4d0963d45e3b767905578dc71e3f7d0963f7894178ccdb236e8abd78bc4de1595e2b4288fbf4128fbd789cdf63a45e2335e8a423965e1f3538dd15d6c66e1b0554328e88ce3528e2a0b088f14e6d5425d683264e65e1b299869a7145e172689e132d58dd9783c9962208a69782c1a671e5e072368a0d780c8a620f5dfb2999df977fc96a25e9dfb19a9c5177dc1aa71e5df32828e5977bc52a6ac5deb1599de74188f553bfd0623bf5de3420907e38b5ddf3808e5975cdd724245ddb29886823a48a0a0b95dd73828e062af5dd301f824e773c03e05b5dcb2368e0634c448f1239b6d771ca62383869a3a75dc30698835245c8d22455dbf1bb890d76ecae630b5007234890d046d00a4014117045801a0464b8f2c98ae62e34c8b3228c922af5db713a85e576cc4ea17b5daf3188c6e2af5dab29986720a082e50abc2ae06282e13d8cf7e3d85d7b75e8fcd769cbb61125da33fd9d9f4259091766ce02765ca463038e5d764c2b22999c5217b82760a08505763ca5636b865639c5d8b420907d761d08676188f13f4cfd238a90624215d874188fd1760c68a0a09c5175fca563799d6e39c907e75ed0824264f174028f1575dd006402906975cd0963de5d6f3798e290ddc06a0dd4b4328f86ee2444b3f2d08b3e25f5d6b2f08ca1756ce0e36f8e91742c35a2d09d09754c07e05b4f034028f013cec12e0574f2b01f9c4e05741732ba8b8905ac16a007817129dcb023614a732e9848e047842d29bc0a2120834629c83b629b8a760dc9d527564a730d18f2a3cb907241d8f1a3ce837229c9d5940cc1ca02fc0be25f4f6b40c8f69759c32e4cd5d634ed832e4c85d5f4a783264b85d5b047848210b5d572839c4e1f7816d754cf363c65d4f0d8854234885053e3cff23e35d4b2b98c32751ca962e25d4305b9d3f1f887fe2835d3b1ca879574dd5124cb830e5785d330859d2f01f824d74acb2a2af5d271cb805110acba610a5d230d18ade14a8371747ccb630a5d1b32d8b89745c9ae25f5d132b98b892e3ccda2e35d0f2b58bed742c0ce0f8490b0238909741c2ba0ad80513b0cec20055d0312a80c21128a960f95cff0ad85ed3b1cec60054f471ac85bd1c5c6ce1fe87153c1c9ae2454edb41c8f45399ceda3c14e5739589e239950532cc8b893e2c6ce1c54d631b186ea3588f8a40c905173ec0c20f7502f2c1835615383993b4ced240b5cf741c8f29739c3561139ce573cc3560248b0a0e85cef1429ceb0d59ce70208395738c3562c180820e85cdf2c98b89736cc2a735cbae2ec8a0d734c35602083a5733cd223615ccb41d8f39731c2061385cc31b380922c2870d72fce8a3ae4f3741c8f3572ec3560248b0a0e75017020815d3b2cad6018837d30fceca4058a7d30dcc362a18c3d3c3d0963c35c372c99c5d076caee2e141d7075802e0765abb21c8b5670d5a0f72e9a0e14b9ab972ec52a14c9a5172dc13e2835cb32ce8baa32c4fa34128fa172bd3764e28b564e34b9b33f8b972e68a822e55a7b0d283460d39a7972ac4ae729cbc23295ca3651994225f4bc72f18449349c97e2838d262af8e0a3715c9f17d9c9b3858e122af5c9771982f2724c2ae014479b1ca872e0f9478f1e6894e1e3490b1b3890a2c08715723ce863ae5c8b2ef8bba2835c873fe9c834208fcd71fc79e1f14ed73b58fc171eca5e1c987a6224883571dce0271cc43617c5c6f3838e9571ace023984fc71e9880132bca9a2a98d2e3298e9d32accae2a58ca917acf8641d8fc5179c5ea28285e5317cb122e98c5d719c2760aa82f1718c4c60f95c5f2ba8b85716cbfa3068abd715cbfe3078abd714c2b20b949b326a8dd1249c8ce24989b223c5c4f04a8132283442b0d3848a10a5c4b0858505) (ReplayFast.packedGroup 6 0x35394d581ac9560b95deb36b9dea42760673f394365fba06336a9e75817ce923a58db27bb9dae816cd7639550933038fc53f8cc7e3a54c4b4248ff5097ca463038801095c25e00882550a9cd4a37442a308e8d5679c401727382a20058c4a39b401727382a639b80163f860573148e79814c1360144ecb04d8ec9813cae6395604b0718841811c1362f15d873799d853f8cc463f860432f084ae112603f13d8abd80ec12e11260371b58a0d80cc0d61e3602f19b8c7e71b47471d18dd580acc7a20c602725e82f176cc2b276c60233688dd12dfcb722df8abd807ce0e17b601b11185f1805c4de0ea85690dfc37e3e4cf923c960136e788e668f4c8f3238c862af600f2be870d802c23a69760071869a59800cdca7ffcf9641a5ffb2a68d857fdcd1e3615ff3049815d7fbce0e3a75feb1c988317f9cb5a3775fe327287c97bbcc067bb5fdf30388b2344470b02187091c4c0862c087117f6c71e41841bb0bc81af06b81ba01444e703084e57f5cb627b15fd306982013f1c8963f15fcf13f8d317f2cdae7405fc72c28f897f0cfbe4005fbf22b878a1bc81460145fbb1b688ed7edcbaa30c5fb31a982e579cde7223c5faf09a82957eac0861c35fa7295826a36b8f964298e6d7e8c81278a8e6d7e7c97a0b95f9b1f289ca38843cb0f28dc22d15f9736f86a63a75f9303587917dfcde63689f7d7e3c69a7e15f8b00c824d7e1ce0e3a44f133ef8f117e0ded22835577267823655d5f7f3138e6d7dec6f21e25f7701f815d7dcdc5a1ea88017dbc9ca39b40ff03f86fa1e25f6b26a9ed57cdcda237989423e5909e421906a7cd5f673799f633688e6d7d7dd8e78e89b17d6c03e09344ef2a68d8109ec27a13b4ed73b5908d7d5cda22965f533168e7920bdc8a20b87b97d3c72620d5f4b1c788157d1caf630b5f431ea8a0d7cfc1022e082021e380867cec12605b500b0a190097cdce6e3728e223108b4a2f48d057ccc2ea25e8a0a3a75f2f78a881155dca1635595757bcc8123328ed64135eb309d8051780cda2740cde62965cc70ac82e113bc4ee0885c871e98831365c552362cd962a28d895e3ca16352957729a9c8623c53d75e393d655d5c9709d8221718cdbe3a455432bb870d425c12e05b508335289b141dc0922c283a53a3cdf63a350737bc8e8d418c79e204505f4018916092870d412c7a620d502b314865239e501b01c807a24450130a1900f02e897d402c27a0144fa71f088123ed8fa5243c8d22434d6328795412b6cada3584ff32999c9532bcd2a32b4fef36b9eb13faca5e7804f7f3a997590ddcae20dd4ecb0d79d010d4c3527314e730d18ec9139c35a71844e30d484e50edc352138434b0d283b510bc34e10b44330d384311b8c6c61b846e71b186e51bac6c61ba48f723388f50dcc3460dc437f0d1837d205ca5220548f323388f123ac8ce23a4a6b2938a69296ca5639c42d329682d139dca5639d4e6f2958e6d39fca5639f48232948821207ca5220748132948811206ca52206437b0d183790dbc3460db4f4f3df8f4d3e5d00a3e54f9b41d8f993b1d0763b14f8741d8f853bdd0763bd4faf4128fad3cfd04a3cf4f334128f31250d0622504fe7418905d3ead0823ea4f4b4208f49274d096274420b4258209048d0960484f773dd90293e4cf763e447233fc87213bacff23ba4ee33fc8ee129fd07229f4ec341c8ec129fd00e29f4fe34068a7d3e6d01229f49d33fb89d1250cfe62504f973fa89413bbcfe225047233e687213b9cf961c8420b3bb8209048cee60485e0f2939e0d086c542348821a15e850576fc9ae28f9dbd39eca5639e49b336a89b129cc34e29c5cfb0d69cf91e6c35a1e65cab2ce9ca92f1c35e2f15c6f2989c6d0e9c3560e943a30d583a11c4c6ce1c44d332368d31088c8de088439b0d583990e7c3560e743970d583950f8c35a0f843e70d683e50f7c35a0f743db0d683d90f5c35a0f5491f234891d244c8d2244491b23489191eec6d61ee470b1b387091c3c6ce1c348372978835112c35e112483b297883920cca5e20c483f297883d210ca5e2104e9f2988e9d3a3ca623a34e972988e95141c3621415c4b0d89c490bbca660bb42e329982e10b9ca660b94e932988e913a6ca623a65e6b1a29e69772cdb27725c672999c650bcca660bc5f2b1ca897d7c9c7267c8c8a21e55f1f1e787c17c6c1a27c5c2b21a482eb29982e97c4de3a3745f0f01b81057c2c0d60a55f0722b87897c0caea3609eff2a68b897beca1e3798da25505ef709a856d7bccd723599dad7bbcbf278c42af29982ad7bac8e665a5d873569d853ecd00a3ec5d872338a3a1868e2a08e9d857b9c9aa3529e527b8de4a3755edf06281960145e5326a8a3a794554326695417b6cdaa3745ed73688de628e861a353954379e8e2941fd05a3724fcf3688de62638d4a374905a4208fce41f954175cdd721ae5ed337f8dfa2af5ecf2798a0a3984f9f4188f9d3c2cf7e3c25e930bf9e917a8cdf61aa9ea17b2cdda4159093)) (q (ReplayFast.packedGroup 6 0x68ec316495449b1e8912e3b18d561d3801619a866e12682360c394d254f449b19b8ec644b8d561d3801616ba0924cc866e4d68dd24159d9e3d48f0e199866a18c8e7a29689ce4c7932a09b82d2126856d60dcaa63635797040a0e5534cda282a512f1e8801644b93460c3866a54a512f16b8ec644b94d21e8801658193460c3833a09a952a4ae97963df969d5e5ce020ac86c217b82ea3ab84de05d81a2069969256c96763d5cc5219488663d58565592ceae76554d33669e2660d512f1e8912e3b1874e00585ae2878d4e581917a45d93460c3833a26c952a4ae906a0ac92220b982ea069818a046895625d827e59d805229a885a03d8846213964a7de965d44bc0165a64ec73b180165a54ec71e88016820a12e3b1912e5af52230aa82760b9512f380935216b961246285b20ce92c63df830e54d82b219a9d920ba8a9a2a996c206881a656f9682449ccb21948c5a6984ec784ba08216c8e1a3569795357cdae1594d4314585651e8c0165a980161e8968d32bcbea0a847a31d3801616b8d561e882363508cae582952e36a8f7e5ab8d5e720905a8304d5f23c89be7d74caf16b801632b9609350c01616b960a1e88236355801682085b232b917e0ac866a3809d9217b8d2268e4caf36a87a208d801681c96a92c8c2aa72547a300593490e1c27677e42a33749e5e38c401716b82a20e180161e8a08e1d382f685394c91e8cf7e0e182a21d3801616b82f6532944a81b8a2e08ea0a50e1c30200542a3005830200581230bd94e1005c0160a881220c99749048c12282082a284b801619a85b20c992361b08386186861263c979e3a98eae0ac8e027649c7663d98e62a68aa65f58c52328a1090e1d8da693831e4c487a263d8ea6362838663c47a3194a1265f5420b0c79311048c5ae0a880160c9983d005c2a24e3866a0fa85b282085ae51494e200586c102ac32e4a3401753489862938a2e233912a44c912644ba12e32b8ea63ab94fe53b8dae4888ff63fe8f527679c8223c8d423579dfa0ac8e02098827e09d82ea17b85f23f78176137842604d856615a80521948b2202a8056500834a00581c63cb820a52f8ec61e88121488ca6a783832e2198876523928e52f9e0a5294caf534a12e84743873569a590a8e08216c85ae1d382a21af922285594ca444938229983863aa9dfe0ac8e0e77182ea76485ee17c84ba0cb8cae06992810e1c5ae16ca0821afa156801911644494ca511874e536a14677e82b23808eae09f82760ba9d9217b85f25338a9a2a98d2204d805282f93f675a844a1948c520e19c2a14c9ac982fc1a2854600753294468018ea63aba0be0ac82ea85494ce06981a252c8caa83c93f5801cd8a535a06e80161571d38d5628b823a79ca0923a997973629a39488c22a4888d5628b9e7236a83268238ea6362a00661052230c9974277e82b209f82760ba9226488822a852818a0149a2a184814e5e542a31b0866e1b0866a16b86c20a8a1560c99741855c5ae1b0a1560a8c74e19ba09219a93864e08a220a861772d9a1730378ee2409616f22d9f3d85ace0e77f8e91855c23a3558326823a155859c2aa283616301b8161857c84e856c79e20652fb0c783264be61571d38a2e79c61530cb9281853cd5628b823a79c614b0c7930b0c99309851d4d67b594d9850ce560089d4d84fcc12397613b10d85e584dce0217b61330ad850584be12e5a582364d4612f08a823a534612b34b85057acc27e7ac61270aca12306882e9847cd8a53e8d5a80142c727382c5846c66a1b05d8f16b93321959d8e15b8e7a27383aa3108c520b4932a05d86661366117711829210799e9844c26a0999515843cdaa3689619842c652698610719e81a20bb610325489567765fff7ff8dd93d3cf4e14d5f9f27989e21a09f9e83fc6823a45e372949e357b9cdaa7b95ee32639ee223c60fb3048e5583dc1c60ba60f31948c5669860ef1e79ef183acbea38b60e72e088b61e3584b36a8da261260e33538d4a603445711484566da60df022a0d32c183a57abcb567ab474f266a0d11d1c8ce1d18fca3f69c823f78e6641682961d38dd5836cc1211d60d70238f89800c1aa080492736b945123dce7a78e8dd91d1c8ce24988f680082963be8e663f7906e1d160031d2875a8005da339e9da229a60d326389aa53260cf2cb8b2a25f60cb28588f1831d4d226798d982dd4de82d9745792de4a23c60c337489b226394c9813caea8135def1149b416f9dbe68309dee6f760c3145851e6b05be76b79be670960bf26694da8248d5682a603380c8295312cc4a29a60b32bfa0b182ed44a5c183064be60b70c1930d82cc4720e960af06982e182aca1679c60a736a9e71828cd4e827cde67c48a5960dcda236a9835826cdd2825dd7629a60933688daa516608f3688daa611608b3489c49821c5ee2f185e5820c5b2095607f1858bea706607b11b9da56f9c50e6f960771999c7142ac4422af4f633d890a981cc98e3528a2a79c4f4f3d3906d81bcd56) (ReplayFast.packedGroup 6 0x37a47a319a87a141cd99e0a49a25408cdf67bb9071407c3be1334e530c795e137adede3674caf246891234d8a4232b981d369df9e83f9e26244891638187063614d9f48882ee0ba827e7244bd778c8e99063c18e0668051293c0f603b805124fc08282c47a35be82f6578401700585b224f912e606980e16b97e61e8981e36a9e76578493f44b85b20058f5644b87a200585b267a8bd6285893e44b801616c85ae0c98a4e3ff8fe642095c9293d12e0ce830e0c9899e00585b229a9e0e21188762198a4e57695d271e951206992a9293d6f64bc980229397f92f5c01616c8bd524fc01616c893e2f5ce5244b493f44b899e16c87a2362801616b83ea285893e3fe8ffe7209d8a3f99a2e352908237488ea23c8dde47591da5fa8d9e3698da208c97ee3aa8bd61b787525f89c3a22c833a4bb4bd72b38b66407902229f8f8637a86e22f58e2168bd12e1e8801616c99eb0c995ed24fd12e1e8801616c832624f95ed508c102080493f44b832600585b224f95e5293c1027f4493f352912e2678a160c985b200585ae24f88ea720905a26c95c924fcd4a16c87a2362a082508a07269d893e2935423352912e2678a1629a85b21e88d8a00583ea08c828a0a48a4e84599ea2b3875210184126c89ade2c6837a2d98f763c94a4f352912e0ce899e2858a6a0c988ce293801616c8eaa1b6884657c92aa5e59f361d095d144bc5b21e88d8a00585ae50b9426508940e50c874e2858daa3528dd241a811a29a912e4da99fa50a9bd63aaa0664cb59fb78388762228866505941a67e926944bc5b2366c3024cb47a300585b21e894264cb8d9a16c80161e8942e509912e50a932e16b874e84686be0cb926a3f08e02488942228590ee43a895625d827e68b8a6a7838876505941a0409fbd68bc27e25d89565038daa43a8ffe3f99e1237694162d282b276481020ba8a8a2a687961e481a222b8f8a02483e610859fb782941d586c32e49a512f3ab85b200587a24cb94268468d9b0c09369318cfaa71f47a300585b21e895e200585b21e8981a1d3980e28b822e44b8eae0bd96fa318909a7679c827ee99f9318d12e3ab801616c87a260385ae5f9826a6068daa233874e31899fa3669ea26088a563f7961a1c6867a5e581a25ff82ea1c78a066028c8221059fb08b8a2e3f288f223b831e34d92f65e597fe1b798062918c0e7a788b2534ca022004d9b16c87a200597aa603822e16b97e68208f7e608865219a9a2d318ceae603822e28b826a47a91e61b688ee3f28fda3d48e660a5831e03592f653481a206997aa60299fa6088df61a0a0fe3a58d9a36e8db23188b022af59fb316865239f8566670cde2137978f19a82b217b54d308087ea22d870944bc01616c87a2603822e28b85ae5f9981a1d394d244b86da23b8fca76782f65be831e4bd99c21a0867a5e397a9670d1ea4798d9a5e3a1265ea59130ac82e9366cea637d8d9a83f8e962ea8afa78c578f6058daa40a982144bc01616c87a244b9806603822e28b981a16b97e636a874e0c782f64bd96fa670978e5ff86de23b9c824168dd95e3c1025e3867a84181a225e99160809e261028b7222884da1338bc2327578f04085b2005981616b97e682097aa77e895625d897a1e288a26028c565e39e26644578f1af978d670c5b200598166068b4a2d597fe0409dfa645c95625d8791644d8225ea8caa842578f69c86c21a0867a32a54d316c87a2005980e08b8a2e16b97e66068daa1d38d3679c512f16c87a20059816603822e28b85ae5f9981a36aa08244b8d367b8831e2d28b564bd97fe04088ae1e3512f291912e1af8ea66089c6a38e94d219486565ea96fa0ac82ea068961b0c792f5534c22e0bd991664496fa0ac9d3d44bca4677747a316c80161e88f570c995e9394c32657747a300585b216b87a21264d9b37d8ea67e78e511e8c26a00585b20c987a2366830e0ce8f553e5c73606788353d5cdaa00585b254492aa3b1ce020ac866a0ba85ee1b0817606881a61378eae56795da3d595e5366c32657c47a31e88c873a986c11e8c682140c30e544449b0c995c9005c5ae00587a23b1874e44b849a1408c863b1874e44b87a2140849a0058d5608d833a0c394d216b8d9a585951658692ae5e382b20baa16a3aa81a658388665804d9b28588f2720905a26c4c873558a1608d88f2720905a53489b282a8d9a7899619140c49a1b085b26938d8a12687a244b8a163b18d56233874e00585ae43290c24cc8daa3749056416906a7679c8204688ea29a8502495831607b81ea21a931e67099fa4d0922206c81be01b8051140c6da4d585ae4cc8a4e140934e3aa97964d6933a79087424c78f960989df9140c84643090ca32d887621988823ac933e4d0933a1e99c7a1c98102067819220c878e32181522df80521409dc9693c49a1e8912e2858ec6355874e00585ae4cc8daa374905641a8f0e3d49d9e0468a6a3df935a1b08eae4d38876219888a220933e4d092564ce87a6770931e09b9d8d))) (q (q (ReplayFast.packedGroup 6 0x541a1a70c39321868c53a17d619f2ce9cf9866ca5e299813603081dd122db8a6cf848a6f3619754293260c39589848c13612a844962ac4ba112589719ea12139dcc5a39d48171c7885a205588f315886620655d301b81f25745597625988e21698a94f7d5960c993dd621c8766216193214885e622588721988826215897213886e625618f2ea8c2931ccc721cc8831862ca3e1e98896302a1871bf88017e0ca467e06183265885a29a617f265a17b2878a69855d45e76f9461854c0c23d5614f0a086720bb61472198c4e84b8e6e24b893629a9fc2204612f42890a63ef811a204892a29a612701e8aee1df870d847cbb62bf846a30c6117119808205b610b0c9936d83cd53e0c99395452c3264e24123452974a04896a5452d14a54da0e70c9938d5f8cda25f860c32d6a0bf0eb9af542dd0b646e833a43660b3411900182aca422918f89829c73e2e160972be8b02395554f5948b5a553599b5578b5655351bf46f83fa0fc999946fd1be66260836d9a06b6a584526cc603b2f0a0394f4d5725e283264f460670b3a0475ba93660c9950d801cafe3955fd300680320945fbf26688768265fbb0fc9a857deccda7445f2f6a29b821179b597bbcafe0e75ee30d683e200e9c55776d2e2556831e4ed5c3b12b83d967ecb060e6578300585c15bdc0f6170561b009815d505d2fa51253cb8258dd946fc3f669f514b0c090df0c39351371d1be437832645249275e0956a0c993c9222cafe0e644e72ce84e521ecb2a37147a339aa092249449b126887a22294a1126d28a21d927906cc786107878903dc01616c85ae1e89c3a126942e503936a2668daa77686be48881b23ab8eaa50c94362878de6505884603d8d367538dd25fa905a3109d8a3888bd20ac85ee3418b7a7fd541712685b277681b23aa94363ab943237987a228786be70e936a16b940e50b8daa26690ee43a80165868c491f4c32e4cb40f743b90ea21187d25069dbe5058886216926a5078dea06980f608047d321190ee43a884e21b887a507941649a872626b80fe37a41b377686be16c849a70e936a16b90ee43a801650a81b23ac8a4248882b238085ee17c9dfa0ba9d4e04d895609f8916401808e01441b377686be70e85b2126936a48885ae503942e36a87a226690ee43a80163a9943228787d267e89e22798a3e3fd8ffe0ba82e65068fb63f98176255897625e827e21d9e163a79416310a15a50781b220a80fe01447d3287899a67e8ffa3ff8faa3f98dd27858d3650589ae76f900650686da21d8bda1f4561b19493e64cb96f658659fb67e8a69776c5b21269c3a8469369126c7a20ce9dda1265edf2868a697a8c68237a5e27286887629a5e13286886e29a5ddb0c987a106fc1be06c8051763c086574c126058502734d9dbd2c5c12e058449b16c849a4aa47231b28b161c890262d9515b0d68356108512f76f95d53b1c08a2474da7279a06a246449b1e89c3a16c849a0c99511126c49a1e8801616c85ae1a09222574895625d897a09f9e263698ec670d915a03d912e56784220f98f562a09ff6245808e401559f02280922444ec7255897625e8da609f849a1a087a216c89e22799f9e3a782ea3aa81a2069959e7638ec637a5d8f2a78aaa329559f16b8f565674da712686820058da627889e67e78e9e0ba8eaa2c981a20698ca62a18aae2aa8b8637a81f603f4da7126868278992221e8801616c9c364568da62ba87064014da700585b201f868278989162448da636186fa3aa8a9a2e15c372a480262ad824e3618915574c49a1a087a200585b25749c363b1915970dc08601f9c35725ca863295c371a082e628289e6247891225489ae7768e9e3aa9c35574c5ae126868284182e628282ee0658f561e885b23b1959e456cdea0c991593d5c3e636e8b3a3a74ec70c99155126c7a216c85ae12687a216c8f5609a87a226785b236a83263b195f1567c0f602084213b1d59e429811a16c915a4559c3a54487a2005866a77e82b23b18dea25589760ba95ee0698a1e5768a6a211885a03f95d1567c5b2456915670e95121e8801619a8ec65bd95ee5678de61948a59724c6ee5e5502339790223965c3b1e885b20c38d9970acb6e31d8d0d6c8c9c22045adf27288116b2c2ee28189762105a7781185ed69ccd22698caf636159eb40199ea2455a4f7539a2f245900608599eb023824d600c9e227985f15fec43611d57ef22d8b821e557eb37997e33749e3a39b56f744b8de9230c8c62d088c14bcdc664bb82f23fc8a061cd88354bbc97609f8836476c7b60144b4326b8b41475cbb21ee4e5326b879532bca962e147a316c94261e88e524bd8cae054980532bc5b200587a25098e524bd95e20bd96fa16b97e660689aa32b512f19e81a2841912e0ba4caf5788a3636a807e05380865e191d62448a42607861e32b51d72559df944bc956279908301f808624447a316c942639492f61e8908139fcc5a1c7879e7cb8e7d420c5b250991ea47995e20bd96fa37ad222) (ReplayFast.packedGroup 6 0x4158f5215a462f64e991e114992d12dc12e199a079059c166869849d059c49e02581661258b6665d86be18b89f227b8f6e12da1e213687095b2c02e057505f5b789674f682f65624167059809618bca6618b89664d88f1f0c996dd259c3020bd93d918bca66865440f0c39325059c49e1698f6e0fa8096103862e3dd8b320f88f1e006802e059462f0fa806e18b440f3db83ea1278096259894a417806e07f80b610383e22a08a962ce81121e187fa30c8c3a3ab8d0d417c3ea3dd8b320f880c20808cf67444f6f64e991e117995d3c7cb322b99d121fe8f1d1c5c0862be87153b4ced24bf830651b4ed30c3831649c4c6b31d8c6a2af4a73496832e4c749d70c0830e68e449f1278a711c2c5f2192c12e81e44a70d8835e17d449f29884a61ac8a6665d8eba3ad89ee275849e3988c0e301894a025864a33e9f3e417870a33c993e64e994e65599461818752547830a4ce449f29886b265d8eb60258e42127993118bc0b604144a718b86b2129896b13a85c5129c9f227b8a6229985ee17d8582129462f1ac8096259896a298862e009802a01b808201f84964e699763ae8eb61278bf23378cf23908c062d1a03e156449f12799392e8c1fe057462f18b99761ac8a623ae8eb65b2809664e991e1278452303909664b462f025939a1ac850a29899763ae8eb63869e865b2993a18b8f6e3b48ba15b2c53a152854e7bb4ba332d8b6664796ca33c99666578ba27435eef02589ee2758e621568c060e75e93009816d748c0827bb449f27b89d66578e62117849d72ccaf2728c0820e7596f0c883324e1593f02599332999e92542831a5625927160990f2cc83d9106caf210644a712986ad106c41a39cc0760e7440f1038e71641c0de63fcee23c857b32a58c315ebc30a54240a327c89ee71c409702889f227ba076025575f2cc96d15c2c3264e457032ce83e15bbd74e5b9c2f653956d333c9d115b2cce61324097028843687080960fa85c50f4ca9e0f480513ddd91e63f83fa6554f272cc83e13c7c9662528b3233d878a2e44e732cc8bef02d83e12b5c30e4d344930c99479028c4920288096113850a27b8a6227599763ae8eb632d8c12398995e15385523c7991e64399662b58e722e88f263b48bed124c49202589f227b99663c7853a3dd997512fcb3a0f6449302589f227b849264196ca64999761af85ee17c853a04d991e12f83ee63f449f153991d124d9761af993e12796d1028d93a1248e1a02899755b8c53a17b56db03083d53ddc6be17b449302584923dd96ca64199265b696e263f83ee647854e65d996e33c8e1e65756e312484b664156db64999560fd84b663f56cb0fa990603085a60f54f773868a625b2449764998fe0fb991d124cf7627c89ee17c8f765b684968739926124993d5b6cf7664f96d3299a0655b3d32a0c3950d3ddce1a2988f765b2ceb665d4f771af997518ecb3218e4f6b02d83d53c7cf1e11da1ca8738b653c7ca5e298a1e272c8b6764799560fc99252c4c73e22e464b2998649125d966125993d29cca722c3962e0c393352c3c3020bd946d29cca665468a6f5c683264dc464b0c4864a242c3320ca92d9192c312299864354b83424a643130c482fe0c692bd18ec3de00e8abd189c3025b4449711e849e12599068669925188c32e5c644cb2988eb912dca5e299812612d44bf2978a6602b81dd12dc1f286f43532c48b65075c1e205840a32988eb1025c63a874a1b2113850a2978a6664e993e028847664b890a3c68f2673d8f363dd8352075996629c990604981de0308096649848687741d72978a62299a1e22ea8caa72c8cb26558cb633899262c38ad22d9994e29b875e64198fe07c81d50d4c35265984c2132992629b99050d4c47a2e98a7210b990600284be8779925028c63a64fa1d2113850a11b995e2b583723c69cf60d4847a12c84a612d99066499966028a1dd0d4c50a6578ad60dc8f1a3b6993e2988a6618886b21ab855e0d44623142995e2b583723c78f6a64e86221898e1e65b82c2154990d0d4c5ce64c8352138990e345855265b463b874844e14289f227b8a62299863217c85ee10d84ea64e846e6578ad60dc8f1e3da864218e975e5ec96e219285b25eb463b64e850a29896ca195863a72897dd5b2ca6229996ee5b2863e16c96e5190ca622998642194864e18d96d9190c50a2988a6619096ce5c2864616c9701190ca6219686426119ca30c086215b6e1c65b6490b0d1896625a896e25283760db9d22728806265b87fa242990d879ca862e261e32c98a5e2988baa3368c9d877cb1e0d261db620830258f618f32da18d869c5b28694c033008abd875cbd211d61d386c991d873ca5e2988bc22ce8cb1872ca5e2988bc22c98cb1871c5b25c861c327c89ee13a85f586fc0ae07361b30e0a1a786fa1b2869955986fca6686f95054b4e1c25b5935e0ce92d1870e1c20c3831649761c34ed83064b861b30bda1b186fca6686ed6d60c9935d86dd32286cc3024ed61af556a1ab)) (q (ReplayFast.packedGroup 6 0x8dacd568da636f13e82218dadea6720905a373633f220a33d614c86661463670c09165890ca1a8905e4b2668a163559e4987ec87687e63637f08a698d7cb4a332635b2d69ec5765cdf63a89d958d5c22e23c6353009804a093634f713816d7dcca4622b810276f86ee359878e2dc9f722df634b245891e26b9cc179ec6da7c74e9379e8e918d1c5aa10884e634163431c0891d613c88221d984d8cfc85a61a633b2be8f898cdc1567ea633333e82018cbc1565985ecb3689ec98cac08a0e563277168e618c8c43613360b382c8cd18c7cb823ae631b3599fcd8c5c3620d785e5825e0963e25e6735e9e657a7cea237d9e9d792cb5a7928dcd862ca5e1e9a18a31c9c9a283a3133e59d05135c4d68c3c0c20f862f32c3a2f17a3c26e1939e8d8bce2f20c293358c2cafa2bd90058c1cd4e7b6630301f82518bcc30e0bda2f18bfc9aa36a9ffd8bec3825fe62f72d0855276f62f30c2962d412c89a41262ef36f868e76b9fed8bac30258762e72a58c2d8b8cdaa8265d7b7809d7a7955c1b1858bde70662db2ab8c2d3f4c6168b640c728a8fd102fc0c602f62df423811a7835fd72689fd535fcd7e1bfc6fe24742a726382a58b6cbde3895fdb2129fd91a8cc8a1a85e5728a9e558b5c95a2835d271bb89ae74980f21e2430b0c2831a0bf93498ade2b642162d37418a0d2f3cabe2fd87aa1118bcd8b3ca1e826c99a8264a772448a7624562c72f696a1838c4366005cb772d8a0d7cae2c6838981d370cdc27ca62cb36f868e7fb62c7142a0e235598dd8b0cd7635a8abd8afc3ba10862bb11d8bd21f262b73f9a2b32d68dcd72dce0e72d85f28abcbca1ee62ab2d58ee58a9c38217162a307384cd749c6d274947cf38889ca1f35f9b3ea9d8a7e646a336f86a23a74fd308d8fd18a7cae62e14b4736e8e9d1cec73a2d14f13214817e0b48f128725f2326b9f213b3cdce3b38cc97feca827fe629b2a38ab2361625f2a38a9e2e2524f2a0a25d1b2ca9e1b48aaa1b5924d029c0a61b262972a48aa22e25e732639e7102bc12602b6293611864e5f741cb78e9ed902bc0ae0725fc70249fc58a3c3ae27b5d472a19d458a2c54a02283a18a1cbe23356283022a23989fcb5a1969b7d89ecdc236d9c5589dcb5a6df62730f583da0328b3d89bceb21b0626b1cb9d15550c776550626708585ed795c98e79562632be8bb230a4f8f01a8ae21b98f8e3c883461858379897ca9630a625b3879c41895ca862a98d85891e2466985c6302b81056cdcda23799b3570fcde670f467719d9c61894c47230d624f2a18aa636062230218f89166e2468884597166859625f5c3f70f9e01252c94a283624b2bd8afa24762472a28aa630a62431e7884e316a12e39e623f2139edd88ecafe0e9602f3aaa02d88dc19e0805b376cd8dd188cc43e17c622f2fa8616389622b0c192e9889cb060e860a3368a0a1888caf6360621f2978726745621b3aa86c1885c43613441c30708051884ca0620d620f19b9c6d78bdde678b60331b688e680c620b31097e97c4cd367c462073aa9d59880c3160c3926d87fcbea1f261fb213986987dcde631261f32bea0d587bc72606461eb2c18d85878c5e615d84d172dca623839cb617c61d37fd8d8613f85ed60dca8660d61cf35588f1243ce6226b890d872cc568565fe326f9fe1797cd4e2f68e256cdde5e388599b6a684566cd554f5538b6266661c7050814e014513f45f831a44f46430c48641870c0d21cd88b986fca862a58b9186cdb5e6a3845e6e561a76d79b722399a29377c72e03440eb02b806e04340e7458915e0144003039800203a4dcf373892e377619b368a1973139e2b39e9e2a85661931a48fc17d3c8a27d34fdf36f8db2141469f0a0869e0bb49c72959d9e3f789c67d5616b28182e14e9cb5a2d593a5845c3360cf92bd18ec35a18e57eb36897e97f9c9aa7f94b0f0bf8b0d0f4c35a0f455976219595837c86686460c72ba9cdd40acdae40a607b09d82e1819c69a85a603f1d3a0c53b9c9aa7b146cb1b28ee538cca1638c5f7b2c99f7970ecb3a70e5fb304ba11576cc2827ec43771a29db10d1c3460dd602b34a8aa62a68ca634b8e9d793ca567935f3f155a0dd7bbce0278851db13d9dc920fc83e20e87364765e87783888240090463355e7b36e8db27759dae3a55d172349d1520bc85a1c7881104eca0e04e882d743cda279e9d6d3e9c79e3e9522b0ac8a663808a4628351ef21088b9478d22a4788d4a47b522b3558d4e48a4fd33568fd223c5c3f4269d8a3885a3b2f79c3d493cca221051d32828e5d473d1d24938c5a47351d33158c4e47459672869fbd64bd92e0c3830243245d71758a0d657c4b61b052133808e5d097c896097520b484884e21b9209484d2122169205097c6ce1b5825d3ebcfae400594722986d61b4a02964fd1be66e9a960fb9af564cd0fe0c9916964bd11e0bd918162ac6661b0419306487b620d4e332618a69389ce2626f8e312d9c1362f098a927bc9aa36a826a7b1870b) (ReplayFast.packedGroup 6 0x19a991255c896217c8176069818a36ba1165608d1648a957d91ce44e56264673139d096abc8663139aad912e4664f7958a5639326592a449919e4665646243194a241919e46691bdd8255c646b0b88a06770646736a958a566957e7c6956a194a24256081a6644932619aa4497d8d0a23ef9fd9404d01240681056b7c71e2178c4e6b79f61918c22a28b93618b9c23a8b9645f32a9bd18b9ca2e8b95eaf1919ead5e8ca0620053df4f797a1916c1c67c5645735382a1773c07e7738251793c22e7934e7f36b865239f559f567a0d1859c8de85950932919091914c26a3fb4f1f299866a0ac8a0e17c813e112440f1038f1d120daea67c84826c944bf13084bd913c33e4c9644b0cf93d5911dfde05b440f0c0840d910c2ee0ba897a282a0fd0f6c3da5b683d62a7801a367489f2279fe9873c236873643f22299fa395643b0c99599408ca4237d9021755cae63368c2d3b0c086755434f2bb9fa9047c34e047809a3b0643728f8ec590cc0b2041642f01ea00d90acaa630e642730492113e4cc4239e43473e483453b1c0923b1613f3aba13d7e5c31e5095db376c8a0a7e561ff7ac897d218c71e218881d83ac79e87f5aaf6ab8e31205c99a216a0ea2058fb63ef8ff64288a6a26f9f5583ac99a36889ca26e8c497aadde67aa609f3528da28275f6f64d8e1e65a583b28e861e83a482f8608c5a3fd8fb67679f6e20b560f2918c26484544f513983a58364234208de96afde1a1a68e0e25e9abe0ba583b0c998398d5ca2e8d5641f00b8161906ca422836417191a2411eecbbe1ee5d2705488ae2d082128ee81467499e6d25cc9721e25d8f1fa9d8d2e9c2b2383869a17c434b2c78ba61218349904cda239e48f71918c5a36888f52d1c3da12f8b45903cae630a633f28f86ee20048431aa81c63a78a02282884225d82f18b9cda24d8625b28a8d4a75f4d2f8cf9c4a34b8a0d12cc1ae12c92214d8cd5679c4f1f4d88f1e542624f04a81616e1c3620d785f96e0db7e6e18cba6e062332a0a2e5879e24e7d144576a184566c952eb0c792e9711e25a711437f01a837e1b861975ba82f64fe60f70149d0688c605b301a0597d0ca463099c693c9c40a3c95d0b3ed9d9e418893639b5c8728e861e721530b19e86c14aecb268798ca14a0d2824c292b96f6c2b26f65bdf7d08abd6f6c69271d5abf04e8e9d0f7c0ce0f75aaf8988ff56aacc0a2af5a471998449690e24a24789161fe89ae7ea5a1312a8b3273e5a072e58aea08685423488b8a83389ae3634c331138c313b4c9561638ed14b5cb323b4dd0a0f880ca25f490b199a139190c77e6f7462373186ad148c12a0b8451f352a2cd0c4c51e0c48ed1147c51e24286224b5451f1909519043c02e007810d144c5126f6851e14a850e691451368185126af85226aa4513144852e6ab5a076819a0a1459a11147dbda690851e6965bdb14c85261469bd910bcd1a34a85590d2c34a002842d6f7caee2e45ac319ea0f56acc6823215a5f0aa82e1345c852865432b34592860ca946d345c32e0cc92712b6cd162b65a4b0fb9b01685da5e6929a161449ab1692c5261439a49697dac2697851a6f7640b676875a70064071ca8791900caea36147b31ec884100cc03200f81d1866c85286663ff4939d118feca162868a2259763f736899658fccb4a4f2c99a4f263ef3538daa8b36237228a2353b3cb5a3b363eb353a2cd7e1c69a0ac9f8671b897a2d982f18f9c99a2d59e0e75d8dc98f8d0868f7cfe60a963db2bc83a1096c8de23482593e1dbbe3309bad3cbc6e23e18f2d8f5c69a0ac8e0e2989cb5809c13a80963d30ac8e0e7718b6617c4f573d5a15209f82f18f3c9ae42063cb0689e69898cfb6767a2618f1cbb62eb85f18f0c54e88963bf31a8d018eec2120936383191a0558ddcdaa7a356f75bd85bd898c81e20689367db61cb25d82e1822cc828e45b1719483ae6c556f357397f20c096f16b9c52614a850e6869afe8229ae5845cbca11257835e085bd832c8528724fe30c8a11519fc67e3f860c7261a0c981ec9868e05fcf36d9fcd1f6c7da89840eb07c80e97cdcce68315d930aaa07970dca567cd474726987454bbc04a70d4e7f2128e7d31cc2764bb4c678c59d91225c7a638084a630388963198c723988b028dd63b71a59fed364cb0636463b32d79e858ebc61672162837cfa28239846ff83486fe0e9564b38096498cfc8de23685058b5c95a20d585b326a391614d8528cf9859614c8826144fe33aa8fe1721cbde38b4c673858c6629787a6225a2d672161cf266a1cd8eacafe0e08c3187bc8a287b639f2dda39d8e9c95e7fb63a31969e018e7cb6a2af6037235a0358e6cb56332639730388aa200639306aa38f226a38b1e988398e1cc2639861cf285a1cd8e0ca1623a637f12985f27fb8c8a80e5e632979e613f1c7022444c7329787a62258c723f18c0a2fd9e058dec7a649f41c30458b9664f41b706d81c1224c7a62249fe98ddca5e31c9e072af9c9a78163732da878d)))) (q (q (q (ReplayFast.packedGroup 6 0x3818e0a76b8bd57e2c01a7e262370bda1e30c082fa4a161a30c094c9867c2f60c09425845d36a0c996f983ac31e4b6605f2f6987580cc23a08a94697d6c01e7d6571f0c0971d807c3064af601308d9629802c30e54e5fcf2bb8aea4015f970c093917e4c32e4a45eff08d93497b9c3f66d95ebf095a009235c35e23688d62ed9ebd794cbaa2bd8e4230b44c32ce84c20f95e4732da25174ac9fe27ea1a163fc4168f6494b01ea339223c07e09646e3251894917ac6e217a888d363ca822a18ca1262c98a791436f2ba8d8d038c05a0db98fe03845db1cfa00d175c5da1754db736d9d293f8c34251b92fe0c7962d0d0cfe20ca934a0d09255472c2b280751537679f65439d1ca43991511b9c75a1b94ed325e8ed1097ca46097510728c9105787c6829105dc73ab98a9763c0f288d46eb2b886e9755cbaa7555d6307d9d8d02bc1f202b5d5f264a355649c40a6495d23346a4014b2ce124b246cb1b2803973ec472748413f04fa2ad6bcc13e845594765180396b7c4aa73e8a96848596f383a37d243c99280c4897290890d097c25e22557ef1a1a1e1271cda227146ff28f86fd4c3c9aa7875307291a3954bdc1025fb52cb36da3191bac06a1ba52ab01b9ff1498ce127f34ba301b812e2e85253022854a0e54e5302187161fe8e528035227131a19d486d21a0ce831e5aa510f443930e537831e5a8510f443928a0cb934d443c33a443521b4c583264b2521742e925d1f4c7d2483d2f648392691f4c7d27e595e11f4c7d2483c33a0c992a91bcc6fa1bc8a493f1ca3e3f1520b8049bd5478daf26a483f26e851cf2998a0e25882e5470c49a4a194de21f949d46dc35e007804604d8d9d45cc31e0c99305449c32e498451b6d59a9a1469a35443d30e0c992c1441c85683a506341890bb75890b70c7833a5565063757925d3eed7425d38d4a5d24a6f8bc8a6e546931e0cf952d29bd96e29b4b932a29efd210c66a0699911207cea281747473268841013cdf63a88e9500ed92e00e911e4608b9200e911e46090621d19172489822e00a804e094910e2aa8a9e19a9ab24929d8247c831e42e9f1a44991c91d1c03a460911e41892524438a52490881e489822e3529e523f68e660c8920226a86ce1b49d8277e91f2255826236a9ee61d182962d29f92483481f00e9182447881e2e4c322480481f4789061155cd4a5fa451f3ee909e6b7403b418803a48741fb4018556244410b093891d00ec66a1b39d8277e8956441866a644851e76081fa011803a074802a00e810a2a78a8e5e080160f88b9242d993e14ea13a0e7451f76091e25e0866a1b081fa00e802a19a85b20448a8e2a78b926448176478881e76082b262583e677f91ce3aa851e055839e64f91460c990d9147d252266910e482851e4858da23fd8ffe8988fe63168dda46d8b6247051cf2aa8a9e3ac8ca67fb481f0ac989644386d6235922a6aca11a8fe8eae473881d478ddfa2559d8219a86ce441c04e45ca2e28a641fb494866a4418d364869dfa25581fa926a48d07ec66a6449dfa25581fa76082b21b386d22a78a8e47885b22e288b677141fb1b386d21e181fa1e451e32ac804e141a136478648f45c89ae8a6521b923921a0c9a48f92390ad441d10645c89ae927a299928c32e42b649f26b866a1b3804e760a2e38b8a49b1b3891a401a36314f9e598b8e2e215489118b8dd4e796629b1b3802a013824e8a68919441d2524439106760a36228583268b8916242c8daa21aa0998d8c32645e62e377e895619a991276086ce1b48a160c9916236aa09a2119dc5441c66a1b386d2432910677e9912255832e42b88ae771c1f21e251074328a2244391062139252760a2e243d5173290917164ccc5a1918e79487d932925833264c481f494899a207920a8d852074879dc5207d10e482a15a207871e481612f7e3921f25e9e19418d0d248791ad24bc84e286892e24d8a6a7f090611d9c0d62d28765742ca1a1e7a12e7428e6e3fd892e29a6147286879e379a145805c32643450e70c990e5494d18e48e832644c522f80585e541fca421b3802a013891241f9005486c33a42c51f70cb9281147d25247d924a486922e36a884e14752177b78e3248564970cf90c9924de267f09fd98bfc26a8bf507f35e824d38ace2a762907d923c32e432603764b91ad487c32645051733808a660aca035443d1724878326443648b7609781921cbb684851d327991d161bce0292157c761b8c565f164877968e5d8f8ca4240160078f88e213bbc32e4994c63212871e2338a261b78c623bb53e3153a0060e749274f89f1a249647f821844a91ccaa614153e391f939a157847a0eb866a0f693e26bb643b36aa3d32d6a4714f8c66a8f4865290e866a92186524f8a3d377fa3d2644648791f866a4e6855e11e83da920c3ae6bb643b90e97a591fc66a8c5647b0d7835a068867a133647321993c9912ca467984d17566a44a4f7a4724f58d1691ba477194956b7c69569345df1a3809d820ac9dfa) (ReplayFast.packedGroup 6 0x444ca0228185ed3c7c9de2808e593a4c7be444968e5328f1e7e9964a63791566388de6760983236b8e925f38652296909e779a4528044e9319a8e91455ceaa84b4f1f5778f1e922474f636874e36a9f2a0a84f1f1ef911263687be44495de77e896219a82b263594ca5a3874e819a2623ac8a46380922a17b87aa4558f1e1509f41898dd8260c866a0ac82ea5328ba6472920613784ba5f380165db8b5a8a36067760983281998e2005976e8d690563d4a4520c797ce7c69281577c7be4449fa53a4d5de8524bd72f58e9185acc427d960337da98d9804c0165db5fa753297425a355df22ca08a00ea47a37a81a293c55573ff8fe68c1a35a57785b25555aab2fd9aa97b0c64a3365dc3310a2155b8cc5a7d95117219a261444c9c244491160c99dc1597c1467b0517b5b88421445d116444517725d82ed445c30e0c9833a54a917a45d9fa5444d34659793464459112417832e7e9c66a4a09fa30548de97e1d3f652c94ce31594da32a9b15770c33e58a58af0c99346597c33251a549b7e18ba5477cf7e53649c359789c262b51577c6a149257ce0e0ac8a661a69f8e2579c6d270c326526467319c8de907edcc207e46eb7e889c27e943470d186e9371c0828f64ab780ca0124cd494f06988a693c81a665788a685a894e25da4ba2808a06129494f22981a6657a16a3fa8c8231e82e2281824e770a4ba25382e227982ee2ada4f60808dc618884c229d8015371c35e0d5a14e10791563ad8cde836845637151570d78356455a0da91151572ad83562a48362361915614491dd93dc036044820193cc06e08064ef6578a4e08064eb3e587a680e64e731e8fe9872c33e43051df47783324794feb06988a620e8fea281a1c985ac1a60148c7285a8f95455c3566859155933dae20fb9399931ce02777a22727985f586fda0214b9aa185dc8d2420a34d262db2e6a484526d844c3130898a304814e3ab8e56474a0da380921217d8a42005a225130ceae1308082813a05a16c839d813e23a8348e557f7dcfa16c893d77bc2f65564bf31149b29130ceae9318bf27f79dee130603b006802e05b4b1b0278b1a85d539b66a845266744c34e69aa66ef83f20fe9b0267181fe02d86c21308d0d7f7ceae9318bf2005a4ea16c80f67f79dd2685a4d21415def3ab898a3365dc72938421666ce0217d595f1b5a4e52fccd322fc58ab93684d12fcc98a3ab8bf2336db7677b9aa52fce4c66578c0e62a8bf233693d220c8eae81380162dba4ea7a48abd20cc6d21b5883200e595f262a4c63ab84564f48016290921162ac98a9318cf634c98aa11593d34f4840d115c4566579a9a1169a81657c456117999962aceae33d88a600e88b281380162db8a423979e927b44d331059cb1262ddc63ab8d3216c898a62a8d0a34088b686f995d62aceae62a898a80e5dc734ca4c63ab9212290978170ec4f273f4b6b31d8b6a343595f04b9dc61124dd704ba4cd34cceae657442f38084f635a842e34c4c6304b9a45262cf7e3aba11a262a0f292d498b3048eae4848a42110a11a395835e9318c6280d8dd611981fe2624dd793ba2c25e0498b3ab8c1284692122908016318a4ca80d8a56110964a3958d360d7a4c62649c3a2d281225e08da23758d6a8b0905a8e7a4ee72088a62625c3b3409c3a64f4c633ab86c218c8c124848a42284a11a3958d3631881213e4c3260c39505318c74e3688dd282690562119d9e3e48d09262cc62532949e5218a262624c6393ca11292f967a5988c6259364f375797430bd974193bcd0a2c98d1193aca4237e8d663965ae36ba84526b864e71b4a4ba00e600f7d6803e0078a4267a9d4226ba00d938ddd269064df03e8795936cc8200e8c69935c65a53a5e930109e91934c03e008816d933c06e05b64cb55693b60bd96d574de11674d64c7198a4c1906c8d290664c33ab86c192fd34654a830e5a3538341797420bd94c9417c3260c09381103c40e41760f383c830292b619786595b592ec8a620d64b753a97520bd96ad92cc2f653a64af0c3935992ac31e4c664a78429705927c1ae367649b2668a69750ca42247559f5679005087c0220879d41923c03e008815d2c1cb0673444ef2a084ed915cdaa8f94dbb19b8b8a7378dba7fb64432bc8b89324cc9236ea3b5489ddb248982ed900c2b217c612b179a12a17c6387291a385045c50a03d811531bc4f634c48f308e88f1190ceaa3428d1231b86418e5cbda915637f368899a82689bf26f97e18dbce0e17e63571129af20ae8a0d8c6d4e20c896a5809dc4e754495f257a0250cac32a0c98fe1472c69a4726227151a2258bac13607462e34d288764d3588b58896620cf933d5ecca825ec570f8ba970d590d88a0cc9641297ca622978ca98abca3e7984587161897d868dd06402a36d80fc98229d899380f874e2618992538619f8689381031c99203145373538535845e19e84561e38789385894c3260bd974576bcd4e04853d324993d1382c32602a4e070d6835e1344bd7)) (q (ReplayFast.packedGroup 6 0x60080a23a482b25a48d2e53a94e650994e2384a03e7b5442b0c8946d0eecda2379868610d85e613f855e11e83225558d4e197969e3dc907a7329d9e39b8c4210aa2166d183ba69895b15d0c67a6b081c66b2569f28e9d6d586d3621d356075819d824e1560753a944a53994264fe8dae28e8652740909a7629d6e35394e1555cd4e0ca511719483293fadebe1d3432b28e9d7d0c8c3220ca4f7b402a21d0f1c3c61084f5b0e084211aecd7a2909eee1ae8eb93d1c7a62268f965974f431a1843684e9c7613f9c5656c9ecd2cfcda28159e3a8d646bb3049c69183c03a069995e1b246072d6a369010c04258644a37f38b890cac6b20ca8a6d0ecc8b23038d050cacb3e0ca43333799c850cadd82183833218183b25559606368832a4fe9d0a53786ba3de9d9e3d043b376084a109cc3b209c44a30cc860e53a8b3e581944a36a869a0ac860612893fa18d86ba3de8f52786920664482622d98566137a36d183de8a128c332128456f3139115128c4a20c29385128c60e128856e581911e4468cb63688e6a1ac97424fea382314909e3f99e165219dca2289cd9183c6b23f8456f58184a236886b20cc8fe229b969e760911a4479f1a0ac95564fe860e3808c123d0909e3f98f4679989923768b4a15b8382836843e0539eb20b881f607ca3453d0cda290499323fa460f7c69d82128955658194e61839d7278044a358186b25db83323f88a6e7609206786944a7c6869a4728ba6310826236a93fa64484de109863605d85661288f423d6456f1ac85c509cc27215b4a370928a3e8d049c328b8a3627058ab0f098a94d8ca2e08e9361742e3821919d713d3cf4e80853e32139d092b3d3e20e5483f20c883d1b9cace1b943431ac834144fc98e8274ed32588ed10bfc2fe44f57cf1b497cd17ece0e17e4c6f3848c6d4aac1f24aa5e533379e5158ac74e58a5ae71429ae531ac99692443db0d683d912cc35e12c4bcf08d93610efdc9a31a8bcd063c2b6741818e0ef84d906cc6ee06c5f4b3169f6264c5abf0ac9abd7bcc4f22c858db06898da9085de30928fc5218cc5a2185c7b1e79c795f3ca8e2ac97cd408cea24085dcb3aea45d736c1a6731a4f231c44d710d84d571ec84a7d25c73179a13217c5c673329ef240f89ca7785013234901100cc0327195c6f1a481c645d88356f7ddca3225b237269bdd697c07e246494f1be89191d8c6da1d84193064894d39dcc5a7d88e7524bcc5a24ba41568fc8d28c29cd9638c83600e46f71bd8919637c1a21a4995e0bb9c6609f965e636c35a0d784cd635dcd630b58c700e818d62bda5e2535833066a1c55f3e4da1b5a04a00e4feb3108fea52d576f0cc94e92cfc6b22cf57431a491db84e836247656e31f581695a7c3220cc94dd2cfdf1a0d043df7c68a6d06ec97e2cf83dd052c14a0569eb206e56930ac869271c5557191863e4fa51db06886928649c66308c27e8714c033088c01207cd6a47644d7135a215013c81e555804d207ce0e20747471aa87460719691511cb267259cdd3a6ce9a5118e9d123d9f21239b255a6c69a71b56977e3869a5a4c97a0bb45fb1a682b217e56772589c4d581c3328c642ff0cc82fe46a55df1f587ee28355b37388475555cc7a00e54cf2a694cd322cc9a00e8c89536c9e60b8432b1ac8329535c85a52254cf2a98ca5532c1a68e3504b069904904eca4a04e4cd321d8cd152ccbda333486305e8861034c196034544737d8ebd4fdc69a64453b30719c79294ca5236a8b562179e161c790568bf8fb66c853471d398ae1d398720c894c94a0c15274151f72d693c92c5cb1611d51df0498201417cbe24f74e932808a0681d495f006a41d1d3c74e2578f7e5a793465a391f6417495f1d38e9229293465a391de417895e5a791f7760960636b866a0ac8e92270833a644928262581a656ca24259d51df1d3969a4d1968e5a491de5a596063a489c2267955678951df760905f92f874f1d3905e47794ca3a489c247d9d824fd944547de19e417c3263a4874e47d84c23ab905e19a8e020ac85f217b93b205a812e11ba14205853b31d3905e47d8eae0dd8256603822a68f51f70c991f54e0cdae89051f71d3905e3a489c2635a14a3df98e219a82b2625991276088425f398da05d98326318652866505f41797411d3ce922708a4a4e095de1d394ca535944647d9f8653351f747d866a0ac8a6627099120b9884225894b285194da383813a481474f1d38326637474f4ec93823a48a4a1d3895e0c9980e80c98e11d3d3b25778e92270832628d980e60c98d61868bda1d353b357793823a48a4a27096e25db94464ec9f8725794da4fdcdae7e993f689094b20cb88424a053b3511866a0ac8e927e9832e64482e64a08196069896216c83d68f59f864ec5fa70ac989647d576f0c996e1257ceaa25756e37e997ce53295de60c826a637938219a82b23a48a4a636831e64482e64a0896216c81a65db98c68f598e23fb8f625b85fa74e094ca0ac989685255df7609381) (ReplayFast.packedGroup 6 0xa3c3225fc981a3688eae605828e603825608b9a562f8980629181520b18d3671a42c708b8a2e47991ea75782f60b196fa18c8de90a3ca420a39c6a7e291ea479844e774965e085807e8ee9f5a0c897f27cf83b10a3ca420c897f26068da23ab9816295844e14798062f89a560a39d4224589ae5ff834e2d59c0d0a3d98265f8a4223489aa38da1768d389ae23e806e5ff9bfe6758b561d2828e7ff451f290844e2d097fe71a83225fc981a3ab98162d58a422348da226a91e647a8d3638d8dca3f9851e602889a93a9e6259782aa0bd96f9215c7d2083c0a210a89d22698256290844e083885638e8e423d0e4e201f87fa1f8a3ba1b8a3e13cfc24e8eea265215c42a0958a427d680a21139dd201f824e8ee821621583b31138f6e11583b2380a4190ecc7aa6919111083c44e0c892023ae820e3039dd1083c256290a3527e2844e774807e22c965e8ee820e0ec9076534a2810ecca421138f6e1159c6a23488fe35c8d6638da41a1ea83b26bc49d306b822a274825668a49d306b842a3f889322484857380a28110ac42a21589d28458f3e1b0485710a83225fc442b10a81ae0c8885661f49d3274a11627483b93cfc32219a97f134bcbde2fa98b1274ceb610ac1ae269842a01f838609349a706b822a68a49230bda0e910ac42a0bd8122118df6a5d3442b0bd9751109dd8229b41af509842a53a94e2368961a10a81ae02894ea1098462380844e290892241da28275085ae67e492306b842a10980a253a846216b93b6201c3666a14463380844e53887a24d8874e290846241da2822c19d41118d44a1e894e24d8874e24c9386195844e1189dd220186c233685ce6854807290844e1af9f2e390a4e1118c7a253893621d38a4223484c2537911a4478e021709f725219e163f9851e52d8152250442710a8d2e76094ea028844e53894e64e19556269865a41e908e42293fa7678fd63cf9f667a98c421d384265278a3e201907616b925267e891d109cbea16b97ee4ed84260d98461201d4ea53994e2269907a7679f66310842a06b8d2e7609386555865a4fe829e3798a3a29580a28e494b67df94de22c85ae7b593b6248836627488066ad4d2f06b8d2e53a4f0b2a2a42934bd4e2539944a555865219593fa7c69385325c44e05a49a7353969d06bd2860be938634b938606b949e4a1842a53a80a25398de660e907a4239d9e3ec910652d82b27609ac251293fa15ec6527f241af4a182fa4e1842a53a94e236881ae15e874d06bd4e206b94e6291931a10a41af53a942610a9556353969e42390863f58fe67a9874e06b9d8251241af18c922228f9426353911a4479ed619489822688dce4fe9dfa64494862d281ae1bb901a645494322687a68c49e610eccabe936a0ce0ec42c73f28fda7678f0a0b18a5922ec8ba53c8bea52848bb2f78be252a465f356a06e53e40c74da9d864e440a303182f64f6865e028874e53a94268b994e115ed36250940a319780c60a7911e53a942644694e288d89a653984c2537894219885ae4ed8b5a3d393fa10da13a02881563d097ee15e857e5278a823259cde2cd94b6745885222e9c053d3c65a6d6494313094de538944a19589424fe86666d64943195826e368902a250909e42993b63f98f1678582d2521817605f942222894b5269d5563538656196969e51293fa41e8436767a16a5fb494336b902a3d89e8d197e2f2031c0c65be83bb76096f5031c3ba031865e08a97a65b789424ae8fea290974a26a85ae5d29752198a4267778d363d384de84e89a54aec94246b91aa3ab974a5d185ae5b58b5a26984363d097ee2a09cde6d949a75d297465b58b5a5d496ea3149b6e4ae9b65250db765d4970638091ae46a822a3ab974a5d189a61d38a421af831e4b6894210da07671c82b62a28a9a35999ea26b97262e18b5669497ab7e2a1c5250c9aa5d1975236b826a29596ea194902a314997a4279bee3f98efe2508caa8aa8dda7eb871a5c98b4a0359f215e9dd82031865e19a8e020ac85ee5e08a4248f531b380866a0ac85ee48fddfa0e1895608699e9197c322197971939bce6e3148c4e5ee4e6f61a8c5a5f040c739b80c65be9822760866a5f982b21f498965ea86526d6523b10d838684a40c70ee8e6e0318e7f5d397527da9749031c31e03193de4c5923e490976d031c31e03180ff3aca119031d31a3799f6a031979e48d923a4c4874e05598b639f989e22d89ae19a9dfa7608dea25d80fe1704e7f7c6884276097d66338e7e60f531b5e99246492931a5dbddfa0e18c21581c66a37a4f7310da2e9269cda291846eb21789a636b8c4e1c786e939bc3ba0c8987e5fc88576209f6a61e417b316885605e9e290eec3ba4e18d2f53a94e2368832251b9426586893319a8e020ac85ee2909dfa76a83862559a4d197dd8216f43bb4f6960619794ea50994e60ee94e1197c43610a866617984de19796fa5d397525c1974a36b8d4e7b5969e24c907a3d49d9e15a9f660ea9dc1197c43619985e6))) (q (q (ReplayFast.packedGroup 6 0x288912a43d90e244290d64369529442cdaa1a082ca2d683ae4f29af62118876219a2964ee81a644250f743c90f654a512b44a913254ac14e7a854af224948b1a092f348198e22e951274f49125224c3262245227214a46539bccb639b465f238865d31cc6d231c49a71b492f1212c9a62124ac7078961912ec4ba5a743532b183513d3c6a64894ed335c9c05381c74e54a4a5707c8a5525bc96e3b44b1b1fe8f4d2aecaba5f3418f381818d087c03e08743f70fd8b194ecca666af52976b89a7d225cd362254e17385a019224d29622488877c6910d126d28a126888621a948a4ec94b94a5c32e169929622453bb1b4a4f237a52974ee9f1a4a553bb28887a216c9f1a497928e2d693ca3bbc866220849a49f93b249d48930c9889244385a6513884219a85b20f693b92cdc84e52e48930c98eee22485a62cd9b0a53f899a5168a2252b8a6a3ff8fe68d685b24f154af21d815652b4b372cd832e4a3899a16c9c0d2cdc60e19aa3164fc489316988925169b0a53f8daa288884253185b221991f64f1489303f85a63bb976e1e88a66288866a0ac8e0217c9af290689920cb8c5249b8652768884621988821268b3649f889249d5c0f0cb928e49b925e6c5c6522cf576f3bb8c52299884219a82b2380991232a85b217c81765b69af2906874e7039aae6c593ad438d0e2439976d4fcc14e37a4eef5008eee5028da228885b24e78b5a4f2886621093f153dc99a2cf53ff0c99f914eeccaa53d93fe4ee94ba3169b15703d45a6ab9441489c2824895c071c19d4149cde2649c5bff36a99795d0cc825d0420b08294e15c5d716538520346083224805bfb6098322582572354f83225c85bf71fd8ec10ffc3ae0ff511737983267c693ee50e86527f2909a4299d8a046983a855946285f885a6fd9465083d33608394764fb911650e5bf7069904a25d9cc56fbd35a0c3953d6d1c156518512744993256c3c50a03d4b3b2ce8d0d6c2db0a0c9833a4b35b0b4d6832e4a55acb88f815259c5ac388f815252b571b5c6832254b51535c182f6512507b0cc915241e5ab776096094bad2ea4fe5a5321da285693c3265405a4777d9379517dd8254d514b0cf93592b5d14a2b59531452c302452527351892725175a1f0c8833e4d359d38b8933d673da366e588e66f151a78d991a53fcc35e8148ff1636c9e625598d949cc32e29a92722199e0a519529b2758a7329c833a0c99299672c30e0c99531660c2f6582597f65f9f964d5597f0c9a0094bdc3260c38a6a54c8882547479b26b81024bd8b821e68f5965ec8822d593c95e4d61a5e492b1657cbea28e8a6a3fe8faa7629fe260e4a3734d8d4a28d874d64cc33a562494f09289ae253585b0c396a545dc1a645d9049442d10a00e937e52581527a8572f4de985a4df57170bd97491bdc9ae1bd4d7f28f8d7d4d8cdaa4d84ed72f682a12adde5e3b5a15908bc8e20c8822e2ad51fb2f78bea5cb411302d811126fc9aa3688bce35589bd043c412043516f47e832245b552b5c5832254a57c71c6881132bca8632b4e6f39b97c5638cb666444f7b87b8f79633d22292758cb7fe8ca5476c6aa47658b336a9ef5161c58a16158a7195a0a1627c65a828589b51f947a8969469624ca2a352898e743581b61d832651c48bf7f78cd9071c1c622f52bb4ae9819565ca8256545931638591621e2525a855972a58c3945fc2b229b46e701786e51b5c6d645f484b565989a62c884a632586b8c698795e9da62144561b0d097a6586581b70199ce1d69bf5269d886269580f01d83a1602cc0e13081691b5c32247f46d31b486d663857c32ed97c15ffcc0e30490955f9c12e78f57c3380a3555e9c33a3f857a353a831e5ab508f4239ae912bcb3a12b9d695e6da8666a83fa6d956cb19886c11bbc01a5b241db1bb81d9405c12e11990155e4c32649c569f2c9882a729561b7598fe1555c112403c0b240354fb113815d508c9e65e8508f4239a852cddaf232a9d6a2d98b352adcab6504539361d83225a8531b1cf8b954b6d7be0c895b50c5d28a0c593892cdcb3620d503341490314aed2ba6fe875e67252bb1d487566744973254897147ad56657083ae58551e758e91070cf9355423c3ee66a508b42e929d417c85658e5053299a1fd0bcdeb20bc4feb6c39b0a2399a1d3f6c4162bc90510d2cf360d2470f1cf870d3cbc35e726406b2b8806a0fb809e1d58f2e8774fd71049cf93f2c4721064fb33389fb5164c59225f435332e83513d3cafa7ea4f432ed8cd938dce0e72d4d2f61898721b79855295c06e71849d39029c1523ec8fa3138c5256b49a7837989221c98a5248d53254d8b5654748fb5ae95c631596890ecc3b261f485758d8d4a58a474b4ca8c524d6434f0d398ea41798b9147d6aa8b196610ece05e618434f34b979a2f697910b1c922878428f8bc9371083d46a3529475028c0a26dd41af1139f75028c42a06b80a20838856608828e0b1980e095822e68a42c73908e3a392844e3d08e423929a41) (ReplayFast.packedGroup 6 0x1098e0217c820e0138a66288926a4a3926e26693621d38a429068bca12e9c7619d928a592816919dce0232d8eee65ea09a225927512ed2666bc865284f928a3149da247088668de44270839b0a109820e7e4820e0cb84ea4a34427083804e1f4420f0839d8201385bd083c04e083843a0c9842510ec6824889ab2383994619f8eaa7e7867683f9e1e84085c25e08db2062a15267a92ee87a9d2277144277608426013820e1a092226ac8e0e2998a221a282b24819e1a2109f1a6449b863108956258897600e843a05d9ea204e86ba1c186ce1be80fa645878a2c984ba329a47217e470753ba3ee53c46cf1b3870636aa3ea65e94911c1d48e31a94a51b3d4c252f9482353a4551aed44e5159452510943e1868ab51a2dd82013820e1a092226ac8a6645d82b24819e1a7c68956258978228f9c8a63299e9197c65e21994d5197d4ba220948110ec43a21d8b3510ed4a22199495109c04e0838e0e109942a3aa86765bd4427013820e1a0942e2669ab250c8a222109f1a644941e4f981762198a6a3fd8ffa3ed9d8a832988e50689ca72181564f3420f0c9820e0138192109832251f804e5049d8250e946610e832236b8a2231686524e0882e39e909e3f9947626693627b6868a51a443b1c293ed109c3267c68426013820e06484c21839d8219a843a540945a44e94c637a94fe266a30675d9ac110eddfa255838619a804e06484c228887a219786ba19486ce316938239e909a7209d8a10e870644d9fa252a47071869d6e34d8d4e67a8a3e52946cf53084ea52f46bb50184ea500465f43c945637a8de6054912113ac99a7b5419322984ea25d827606444eb06982ae62b443b288874e264865e23c44277c6804e43a943643b93e6760940e19a884237a941e4e08152506420f0c984ea1c2832213a947251f8a224fb842650e902a429811a10e820d1a2cd36855442710984eb76080fe01384ea84189565e0907e43544eb76080fe0138a660ac866a38088420e1a12a31985ee46d8d220729f4204fa41a5e041cb91fa129013c32601341c71b39eb21c18c8d013c0aa0c8979202a832251d899a43f90fa0ac81c6288868a38083766f6943a36a81ca1a691ca2e9804e3d584f210f94720838ffe3f9a35a4e88156293946245e88768fc41cb02a832251d868a0dd943a0719bda4fb86ba51f81ca13a468b02a832243f90fa071868a1a693f11a2c0aa0c8947a51f80aa0c894763688de626690fe43e81c6288870a10993ee50e8652312884673694662139b45097e2a6156420f7839271071ce0a02a870a0c9832202a947651f820e0c880aa4fb81c650e8746072c0aa0c890fe43e82b25e481ca518938251988a673641cb1948da22668a46303825e71a946634d8c5a0728e79083c32202a947e4fb81c650e865251d93d651e820e187832a5e48d3644541c71a281c5083c3224f5947a187947e51d989a2ae820d1d1c0aa1c28745296c9e677c47472968746382c69a4bc47470dd80aa3ae9eee1d14a5b02a8ebe52680aa0c893d60c98a592aec6320714a5b0c894724fb947651e947e31490791d1c32613aca220c894724fb943a51f946a40a8dae314865226184e91c2c3227c6979113ad0a6768811a220927110ec99a51d41c70ac9db679a84ea69d40ab16c870a29680aa19e8aba1d18e0a3aba05a304a0fa4748d6a154854e150a0da2c8835e10e814a936a3be8b08d0a2cca39e07184d9382c3261c28a5a02a90f61d1e47a2ae867a1d140ab1c28e0a02a9ab21309b0902ace0a1c280aa0c991565404e0b296870a3828eae304a0fa19a854261b50f702a9f91296c70a2969f1a02a93fe3ab9309296d10a02a870a0ac866a2969a4e3ab90f5442c70a3828eae0ac866a43dce0217b85f21508e5646d9da5382c5a602a866a0f6832651594064f0856b0eb824b1949aed02ac5b215a85a61c2a02e19a8a22092969210da0e22428de202a899a150853e14e84762f49a421d38d4a3889d8a0c9905a8248dd102ac32615a82b262580a9092c3261c2856a80b82b26259b0a1c2856a0ac989619a85a6382899a2aea3160cb91263f39dfa5d098ce1d3895649f824a3f1927a213995d15ac32615a4a5b3aa949915ac70a45585b243d85a6824910a296945a4f19b0a50283ae266866a8c582b22108dea77e94c60079ac20988ff63d4856a1379131296d0f6169910a8248de6169832e77e82623f3874e44a9266485926e1948fee3d88a5944addfa255866a644a3160ac8dea062824a44a854244cc14e821512b0218919448d3ea510943e31693e1442c60e92850f753f8de616c90e350094fe16993be51487a21948a5a436d09e7799dfa0988fed0e4c3920928559435c67a84198da625474705398cd1c2c32e1c288921a0a31652b83264a2912254a470b0cb832616c889252b870a1698a221d190d64a3926e497a43a49f50d71d1803a476470b16c889252b85a6435928e499926e497899a4729e1a36aa35a0eb84de0988709435c8921a083da)) (q (ReplayFast.packedGroup 6 0x4d5417f19ba21a0a7817e54d817e0a7952e0a780f616b8016545953254e8daa3538a1e8faa3e66598846219951e548952626b872606c417f0a7817e5a9829e437417f19b8e0e0a780f616c85ae005817e10d8b3660085e671c8ab634a89ae7fb8c4232682ce58296a24d2964e294967905fce0e19b829e03d85b216b82ce0cb89aa099a31658295b65aa918236a864e353a3064158f0e3d4856613785e617b829a0ad82d20c1817e4af967a6d69b8a3d1850e89184661479ac50cbc29e4d242cf0c389d64d393324d58daa3539966055933d0a7c0160b38a42380a13e3df829e0cb80f616c85ae2aa866619a974a26080a12aacdb28c580160b38e020a7832e16c85ae6f69c762cd91ae0ad82c65ea8aa936cc0160b38a42380a13e3df829e0cb85ae36c98e65f598f65d294e260f902a36b86520ac826a4279e2e17b4db30b38f7e16c832e02880162908e0284f829e03d85ae26082b2350c5ee2e1c5b248f8015260e08e4e197065ba97525d1826a194902a4278fe67798d4226c42cf0a7832e03d82ce19a866e39f93850b3e3160a7832e03d85b20b3842a186974e53992421aed3f248642cf88682cd00cc43a00c42cf383829e0cb80f616c85ae00582ce10d8c922cd96926009c722ad974a5d397462a289ae1868d4e5c98b862d59c110b3c2ce0a7832e03d85b216b80160c786ba048931231a91c91aec31e26a86ba2848a3e796898231a910e4c592fa45c861a3538daa3b549835c18daa2604c6b3838c66210a029260d74e5d1972a186a3951aece0e23486ba0b182b24728c664ec842680a46bb23489827fe86ba5c18ba6481884272946bb34d89aa7b6905a76281564ec974e5d186ba5ca498308a8e0e2ad895677e974e1868d4e69682fb01f8f3d0b3c29e0cb80f64e194e653891ca1868d4e786821a6dc429f0cb85ae00582ce2908f7e380a13e31a863219986be777960e34d82f60a794e2537944a53a949e4fea092815826e0be8f12427928652d8fe63748dce78589822d294860409f2531ac2f68c580160b38a42380a13e3df829e0b2832e16c85ae53894de512911e53aa0920b18aba4fe9c762cd82b67b397aa6904abb195826e40a909e4298fe67798f1678585660b49486137817605f91127d394b50b3c32e03d85b20b3866e2ae42cf0b3a21a0cb80f616c8abb10a8a7718696e50b3c6c23ac82f68c582ca0cb80f616c85ae38382c6539812264b944a1868d4e29d82ce19393fa2cda07667f82b660c4a775399bf229d9bea055a24529dd4de2f68156527432f03d804e29d832e19b8ab90cbca7601380f616b830231a804e0cb8c8f76b997d31ae21a2ae432f01383260cb8ad6048936e4968daa65981564de4b3710da07617982b67534abb65f8a9f04884ea83c4a7701385ae0058a423df8e0284f83022a78d360c9832e29d81564964a9f0c08a9e0058a42380a13e3df85b216b8ab626b804e28883262b58122824997a4dd4ab768b9cfe67a4aab2909a4271a4a9f0058a42380a13e3df85ae1af9dde5838d360c08a770138a220c98ad6048937a8249fbd272c08605846f72e58dba2a086f5245c66610d890a838854214f853a245891e11d89ae2c649871998e9210d890a838854214f853a247a26e24584760218e0e1b887fa89346d38c5a0f502bc0ae07f86d287148f326b85b236e8a827f3a3621bdcdba05c86f51d1c90a838854214f853a24789165fe8afa26ba3351c1c86e4f240c70cb80c51beca468c940c71be8302031423b0538142868a1c5031c7061d3823a1d184c288180c51d1c04e0c98746048423b1d3870620c801608e804e0c98ad60489e4a4d74833013a115031c9860138326031a0f11c1c6fa1c18832225ceaa5d6483313088f11c2cd4a27247071c186fb0c086f91c1c7060c085a61d3804e20c8ad616c889636aa0f23df870a3529e768b38a7665988665cb4a7736a804e79da0724e593664d7866e38383ae2d182c26ba47070c085a61d389860138a2216c83264e2938e1e8935e29d997a2d693764f2886621d870529dc04e4e2938e01383264db93661948b3e6c3935d272dd7a0b0832923cc74e013a0f20488fce65f4897013a0e520cc04e84247474da93624db470b01397091c1da461b346fb013832649646cf01383260c0937d1aec61a797468b2a78aaa328883119fdcbe45d467778388822d7a0b112ec1a691a449b19e98cd0a8ca0a27999fa2228e61083ccba6ea404f0c8820e5e4832601340331a0867e3aaa0fe3a58c7a00c8fde472416b2548db229d404f083804e05a8e0e6ac9d820a8867e12e849a513870650a44bb013816a38382a219f9d826ac820e0cb929249a928e49b8eee8fb42a305a820e0a8832e45592890a8c32e0a84427234a2ad0a8ccb676082b219a804e05a8e0e6e19ab20838a66288929249a90ae4a3926e186899a36a8d4e4d8a3e61d3a3ea0a892762349e1a6449dfe21191c22f489ae25da33e28f87ae420903105ac20e6c2832e76087a219a82b2) (ReplayFast.packedGroup 5 0x1aecad662194dd143c03205f85a6881a2ca0be829e3108dbe19ba3162d6850e6d9864e4d296aa5788d4e7f9906641194b28cb464f29da115143d92e310830e0c0997e4cb8a1e32386766ee933a8959ffa26b832f3299f2603e8f790bece0e19b82fa1bd429f86d8f9277b417f225817e00c85c2261829e0b1ca720b1952d0a7c29e880a0b90a7c03219b8e0e2d18136275a22a02992d105fc032170866e1d188963838b4605f829e0b3e4a6545429f00c829e19b87460b382d20c1e25254c42d30b496d6830a1950b4cf920c98b5a82f950d0b3d38a4d9a0c24d7417f05f81920bd830e582429f19b88f22e5419351283024cc417f00c85c219b87463838b4604d866e1d180320bd830e55680a656d413719b8e0e2d1a1b602980ff4fe83024ca40a7193a48100cc01602982b219a80322908e023504033029829e00c93525a9918e19aa3160ce9dfa0e18c224b14033029803219a829e03d85ae03fa10e5ab960a4d296aa26a826a353a30682897ea41586523108f5256d843648ba21503fc0a619aa3160a785ae03f9332458833a77e838630892ad03fc0a619a80fe10d98022e185e503fc5ae16c80f60a780a600c801603f817e19aa3160ac88d277e9dfe0e19912255897609fa12a04da29a414819287186ba266a0a20ce86524a9419326696c68c1906a6c2811a0649aca5a2417f266866a0ac935a4d5a0a2194923a4ca403316c817e383803105fc0164728e0e5a48b8628f8ba610f866a8c58a6623485b27869dfe6448c6631a895625d821a2ac90322729a5d029c29e0b3817e0058a42380a13e3df829e16c85ae84380a65ab960a5a8934a26a82d219986be56d9dde7c490290b4d52e09b86563808a420b490563d49d9e159902a137a13a86542d34d289b27858d3659389ae2ad40a70058a42380a13e3df829e16c85ae84380a654c82d2548887628699664f28d362489dde26b86be2ad42d33df829e029953e0058a42380a13e54c85ae545899a5839f421af8d362cda02254390567679029029c0162908e0284f8f7e0a780f616b830e843899a4d6934e4cc90c642f865609b89d6055933e21d8a1a6599e264f29da265e8c4a3548d3e3fd8b4e3138c462738f0e2718f9a02982d105fc29e03d85ae05f82ce06c931e545952e54e953e267a3063538a1e379a0a25fa905a18c86523109d8a543a2163888436100a1d50b3d536616935106cc29a266830e06c429b5ab960a4d296aa26a98a506cd35a4cc98a6))))) (q (q (ReplayFast.packedGroup 4 0x326803a07182c615d983213342c70589781073d60a54ba37656d413704d81c71bd82c504dc03205881c60a7889607381350a7e4ca031a1a9073c66e3839c3a8c58a627c08b968978dba2bc8ae60558476292a302871855a76385de511a3a638d41371ae866e38385a62d18b5a04d81ce03196ea82f9705073d31e0b4951504dc66e38385a62d1813686580a6660819104dc0c60c381364cc41c705897820588032881825607381c608dc29e1d141cf8b2a20619ba3162e5a25e5119d8e08e41c71ae8d8a1d38b5a07380c607195124c7823679241cf2d69f2a6ee41c71d380c60c3997e4cb8d5a6ee416319ba316383803205891ca2e9969210f9d821709c3a13d854214f817f05f866e77e9912481895609f891a071a2e905fc66e8c5884277e803a308416319ba316383817e169a2068b282fa3a48436326a07660085e600e82ba0ad857613f84ce1a89832073801a7e2a24a230a18605842fb00c817e169a2068b282fa36f866e8c5850e1d183060cb82c50c1c3064e2474786e95050cbcb5a6d9832e54b96fa186974d0cbcb5a310997e28786761d19512450951e32389ae6eea2567fe832d1d1c61a845450f14386f7275a2368079349143c17e881850e) (ReplayFast.packedGroup 3 0x48181623838a6219b991204e827e25d895677f8eaa4729d8200c85c214e96923d58ba63dc9e6220a815a045993e422411725d8956045a4321bc8785056cba610f866e8c5a25e056905104dc66e04d843617984de383a0760ad82ba324a02e058874e8c580320b185a613d853a1358c8a11d8c423268a8e2f49f7a30082d260ca3220ea8bee08088460bea4ca5e6830614382c20cb450f24d8daa513982e60a8b5a83b432f28b9e7281c96e63ee430758296a24d28b5a27b42fb031a1aa1d3997e2b58d4a3b342d325797028a842c7383813681d82b619b8436179a3163f79fee)) (q (ReplayFast.packedGroup 2 0x4da12e04d866e0ac8e0e0588a6277e9912481896204e81560b181360ac9dfa25892060588e0e298866e644813a09f89762559dfe3aa91ca7608032170853a5a48f562e98f72798882a056811664f9dd90b1c13648182b277e89620588e0e298866e644813a013815604d82b277e8962) (ReplayFast.packedGroup 0 0x1635dd974a60f80a65f54137))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(5,55673513),(12,50682537),(14,105667),(16,45172368),(19,41730589),(26,1025256141130255059465),(37,58550957),(40,17478931478557),(41,6696445524333087),(42,13287194149405),(43,1607988936100460958342),(47,8670640303840903),(49,28504801821),(52,3572702457211719815),(56,665021086242160251398),(57,3283766948358286364),(58,26887659145),(61,50680372),(63,23365959192),(66,4403268461775627396),(67,13766079092361),(68,13766487773828),(69,610396244228816941245866121),(70,220001),(71,7009926146103710212),(72,81016),(77,17557340117625),(78,1192346509959135426065551),(79,27702433451),(82,969877892068319266944146),(86,161930566165464296379162343854239),(88,1755725441179070296160),(89,58550948),(90,4602555084978874516),(92,16868545252520),(94,2291985805800398353),(95,82907184653531590254992815010423946),(99,2198664035161604956804),(100,24441798168),(107,20036260909),(108,4584536206373830172),(109,3735818307338051204),(110,2272956331814239162006),(111,3735817413582200452),(112,4330504083888742441),(113,81040),(114,1755725652698423960714),(115,2862530084908392534556),(117,27416659985),(118,8460291865418437),(126,3970782161138707109),(130,19358859293),(131,8388189403533904),(134,64317079),(135,4511953607512119443),(136,12252775786643),(139,13218321021461),(141,44121128),(142,3501243961183380102),(146,6696455190109734),(149,55666837),(150,28367202948),(151,4402281167039584916),(156,10915272581733895),(158,12599998097555),(163,25811255320),(166,2347282537669178179100),(167,14594477210664),(168,8914038773861019),(169,25855332248661),(171,21380014731),(179,24469072926),(184,21381065870),(185,25543128214),(186,25543128206),(187,25543126158),(188,1792762621682010100868),(191,42810433),(193,2216892173286686084124),(194,33311),(196,50412688),(197,8455126335406616),(200,33309),(202,2292234987857541149),(204,13378805574162973),(208,73793),(209,2960719208271909),(210,7017952859361398823),(211,8882981866363488),(212,12674016471191592),(219,16868813678772),(220,10280715588489253),(221,34005150367),(222,10280715587439108),(223,1804118820303951909),(225,50675347),(228,8599648378378885),(229,12392635386500),(230,15692245061797),(231,15691170269828),(232,15692244011652),(233,15692245060228),(236,4548086718262460480),(237,21035421296146),(238,47267380),(239,2236405611060827610786),(241,8175372714709127),(242,8389854532038313),(244,8139638313653380),(245,12530342776454),(246,6697561039654559),(247,50421393),(248,15829951401606),(249,15829952974470),(253,1034912703361480397316),(255,10421728358191624),(259,45169708),(262,31317904009),(265,17208511928986),(266,8954172003088413),(267,17418690054292),(268,20492642702858),(270,8988602227834513),(274,16103756617354),(277,31720032301),(280,1191495938557497566575129),(288,11704628443183),(290,8601367571130415),(291,16378089732143),(292,8879672574378013),(293,15346766516265),(294,6839054574894724),(295,58556597),(296,4331669436036655784),(297,65619610),(299,17487022085799),(300,6837817086647940),(301,31860293291),(302,14251951205521),(303,16449638322343),(304,34020360849),(306,34556985024),(312,21043474884659),(313,32125832847),(314,4477021455673885),(315,33887211220),(320,6344057686079513),(321,16654588274322),(324,16791486146613),(326,8315765930383413),(327,8882981849841692),(328,21380013195),(333,5552841110555223060),(341,4477021459099733),(346,6696455190109737),(347,14539888238304782),(350,26267918560815),(353,7825802248421047),(356,7825802248416935),(357,4006810751191576243),(358,8883330312677580),(373,7826077127376555),(374,16313948112969),(377,49898666),(378,529828845200978394488836),(382,34272269471),(385,4265085746041373),(387,17480965242513),(392,4582425770742852750),(393,3464686359044706333),(395,29975201837),(398,4367733624648847527),(400,2356309657270708686985),(402,62217387),(403,4545972481943682589),(407,8458432382542360),(412,3501596492101919364),(413,3983406231753257),(415,2374738492431379021457),(418,17487013971630),(423,24607800974),(430,62995568),(434,17487010552974),(435,27674319901),(436,4510438475514317956),(437,50415200),(440,17209454072986),(441,22279225379337),(442,2292128880022285849),(443,45162631),(446,2338025326599455736994),(447,3844292071432464516),(449,2183901135422659145),(450,4477021452532765),(451,15695472822345),(452,32939020485),(453,62236869),(456,1034912703778240876550),(462,8671741968469127),(466,8948802895231000),(467,55673428),(472,5915661191067503624),(473,5916930096207273545),(483,15970888681608),(486,1140058527925552314405521),(488,24460979736),(492,16386830994574),(494,16451657373322),(499,3510866560342452902468),(500,47259700),(502,17349582624453),(513,11278061165097),(516,11759150178276422),(517,2292092596138572814),(518,11759150178276366),(519,34291967669),(520,11759150042745870),(523,2291987044768715311),(524,24184645661),(525,14321487285390),(526,16383207117966),(527,4294759441364491396),(528,27833745041),(530,16520376848465),(533,7472297830285340),(536,11760318273576465),(542,17487962428086),(545,32258211440),(546,16310720352421),(547,55404693),(548,4584114757903893021),(551,16593392080073),(558,8882981849815576),(559,17624046326829),(565,16317849118379),(570,11970670340647492),(571,11969020535539732),(573,2292093078384443951),(574,4584115650305515036),(578,25950772909),(579,1324406191591051335315990),(580,15147331848340),(581,14663200104109),(583,16797136160916),(585,3482842190580051500),(587,4475091667943983),(588,17414666676383),(591,62220453),(592,1182624552886484941218436),(594,16315023723145),(595,16796193483397),(601,23110637599),(602,25817343656),(603,30914203287),(604,17001680832648),(610,14316511207469),(612,108633),(617,3754291133480246404),(620,25854794034713),(623,4476745098226201),(624,28507683357),(625,7444423326557568022),(628,9023168515707452),(653,3699754734366028405),(659,3500750621911618697),(661,44113545),(662,34426185883),(663,32275021486),(666,24202299093072),(667,98462),(671,7011619336587609122),(679,8947704990558749),(685,4512199761492016308),(686,120606615967033096733950666880024),(689,98321),(691,9024608411929220),(693,32253730913),(694,1145808777914811966980),(705,32930617509),(707,50347549),(708,16520780027977),(709,8317553848950916),(710,62230725),(712,23932512403),(718,9023791847809191),(719,1173551972789899779625),(720,28642218644),(729,32123213455),(730,9023791707558575),(735,4367733621030212258),(739,16455825723560),(740,32677941928),(741,32273436840),(742,17692233142440),(744,28096681609),(745,66933919),(753,17271987721866),(755,4265430291343897),(757,4620674625356528802),(764,6907828383275557),(780,8460567284127789),(781,17349582624940),(783,7155734524663464994),(786,1173570163732780195902),(791,6597218146119605291),(792,16106311735467),(795,33081648821),(796,3754289208930147460),(801,34291942078),(803,17338545259061),(804,66965167),(805,53551149),(810,17487022103726),(811,32273978056),(820,12955629020824141),(822,34404386861),(837,4581719879298603036),(841,74784054865502219011070316880934038),(843,3826243865606654528),(844,61167781),(855,10915891057026070),(856,2256100638004920892),(863,15765402380948),(866,33887201460),(867,17487022115502),(868,8883330574543013),(869,33887201429),(870,12382538579480),(871,6838846670838916),(873,4403303646150344340),(877,4457805617201508002),(880,4169151857939541654),(881,31320002725),(883,50497644648),(885,27425592969),(887,7083486392946823),(890,6838846670840452),(897,28495620126),(898,66934943),(901,31591063194),(905,26130208839740),(906,591423245649162930270268),(908,47270111824),(916,8354667072948872),(917,34426185964),(921,221977),(923,4582918419581820480),(924,15691170269833),(925,2292126543291644975),(926,26267916753982),(931,17626478013678),(934,8988952148672702),(935,17557085609150),(944,4511425704496552090),(945,16797136145029),(946,12530075127439),(948,17416819386501),(950,199475),(952,207625),(953,25854790888985),(954,207631),(957,201493),(959,215833),(960,219929),(961,17414668774036),(962,17349985278124),(967,34426185931),(969,31320526470),(970,4511425704489986704),(971,17279518606507),(972,217897),(973,199467),(974,23130349700),(975,17205417814660),(976,17624057333805),(978,213813),(979,17548072537759),(980,211767),(982,8175235813952648),(983,17626208786637),(984,196407),(986,12530342776457),(987,31733925933),(989,15972892217385),(990,1163670469095689225314948),(991,66976449),(993,17623379141231),(994,15696548432516),(995,2254760258020069413),(997,14321487258247),(999,215881),(1000,217929),(1001,1016519721563463126084),(1002,213837),(1003,181069),(1004,8425382101751980),(1005,211791),(1007,217935),(1008,49888918),(1009,14872049166469),(1010,31870765705),(1012,13378666927254061),(1013,62212745),(1014,32273419941),(1016,50405472),(1017,215929),(1018,4402420800562690086),(1019,10915890115400214),(1020,1792762938340823075972),(1025,16797136956100),(1026,6838365632402564),(1027,8670640303837831),(1028,1163753714160272794525833),(1029,44911248),(1030,15147331818117),(1031,6697079466695815),(1032,8989433312674978),(1033,28642218613),(1034,26267915415087),(1035,32928518309),(1041,217969),(1042,14252498304657),(1044,1163698193149439382459524),(1047,8881056095961116),(1048,44113960),(1052,11702210941977),(1053,26488166565),(1056,29584632453),(1059,11429480527913),(1060,17418428455620),(1061,27425592964),(1066,4367592538999445154),(1069,22559076881),(1070,44060689),(1077,7507628783386257),(1078,6906316156401638953),(1079,16131571228),(1080,1201264464191780060459032),(1081,51207214),(1089,17333976597020),(1091,62988400),(1092,53312690),(1099,4403021344362489884),(1103,8744182524478),(1106,17471683985948),(1108,12528176360477),(1109,34288796319),(1110,31182898824),(1115,27430831692),(1117,14252496207505),(1119,98459),(1129,13216058491456),(1133,25546276491),(1135,11429480550953),(1138,66938015),(1139,8811238468959898),(1141,16314218419850),(1143,27955369608),(1144,8177090298945577),(1145,17343110496796),(1146,4546043959879683612),(1147,2217904083270107237518),(1149,2183901753897951273),(1150,4330644128664934942),(1152,51216480),(1153,66968735),(1154,17624986626133),(1155,24196966416),(1156,34426181852),(1158,33860679705),(1159,51216481),(1160,49888915),(1161,14539889450458701),(1162,17414267180191),(1171,17349582638796),(1172,23129574037),(1176,64087735),(1184,7226149640675974),(1189,11704634202662),(1190,41492577),(1194,45162121),(1198,8177094318133820),(1202,34020895415),(1205,2273154701721228365991),(1206,25815466030),(1210,11976541494301),(1213,3250957460360295133209),(1217,8918235100058308),(1219,13237930111298073),(1222,32273420361),(1233,55617565),(1240,8326479637021),(1248,4475091667938863),(1252,32262643808),(1254,11700576471560),(1257,7048435559879192),(1260,17553049622687),(1266,4265431905122384),(1268,6803113887474220),(1269,25814925356),(1271,33868019756),(1272,4476813820862029),(1276,6838848148029073),(1277,66928270),(1285,12526297312285),(1288,16245767637147),(1299,32260022326),(1303,24593316892),(1314,34276202655),(1330,16383072353937),(1331,16731107859630),(1332,8847524773337796),(1334,29703875726),(1341,1173551973408375070249),(1342,19363596333),(1360,16039743163012),(1363,8458015777018396),(1365,2272956331817728807556),(1370,6062657869731868),(1373,4263986241497625),(1381,17349178398892),(1383,3970782160059717797),(1388,8636413162902696),(1396,53550729),(1399,8811376986659482),(1409,6839052829270660),(1411,34426165933),(1418,28476211228),(1424,14045636759617),(1431,7226149638316678),(1437,17209723268747),(1444,33600395935),(1445,34426666638),(1446,34426707103),(1458,67207863),(1459,11978420804636),(1460,17692776320168),(1462,12530342776463),(1464,28104808592),(1467,17338547093533),(1468,13218340175924),(1469,47802420),(1475,7050089789165632),(1477,21237907485),(1478,25811271710),(1479,6766273249968157),(1480,17480558378014),(1495,17692776288423),(1504,55667892),(1507,33605117087),(1508,25807602240),(1509,16588423123601),(1510,15964965992489),(1512,34124382225),(1513,2328657588816322832437),(1515,6062578412304409),(1516,16524544678060),(1520,2337790363848125536427),(1521,11765270238502474),(1528,4476815302253656),(1529,14041903603849),(1530,4477021460683864),(1531,31991881386),(1535,17418436302468),(1536,58031274),(1538,17418436313772),(1539,15692244011657),(1542,16518473613341),(1548,3500962486206145167),(1549,32945055924),(1550,13378667723119133),(1554,8954172278895223),(1555,3681987379683697216),(1556,4330717392616596032),(1562,50393184),(1570,27430787100),(1572,8744182524476),(1573,13286388872337),(1575,2292234984097078815),(1578,1145039690876508902609570),(1580,10915478740159513),(1585,3717134510257938052),(1589,1192254240421764630403226),(1591,16588954484369),(1599,31320001156),(1601,5280754788997532676),(1603,16036111405223),(1604,49888910),(1605,15969947823752),(1609,31322889383),(1611,99871),(1612,11825662931473),(1615,15965241806889),(1625,4265433519931981),(1627,2356399941743474727066),(1630,4265433113081929),(1631,33864349793),(1638,34003834010),(1648,25945765427),(1650,16513910227481),(1651,8601230931712085),(1652,16520076081176),(1662,16860476166309),(1665,4421987925613962920),(1667,8174064213741621),(1668,16034633436815),(1669,17616119867445),(1671,32241664577),(1678,2254762346420661178413),(1679,1192254240210520422848666),(1680,16799419706004),(1682,17614476954121),(1683,8954164762690077),(1684,12955628213672493),(1688,17350255041204),(1692,17350253701299),(1694,22860613667),(1706,4367980190407951522),(1707,4476193597595150),(1708,34291942047),(1709,21365812252),(1710,2180902467831573027401),(1719,11842745355919),(1721,6414971354500133),(1724,27291900075),(1730,34129116257),(1733,2292093696853433897),(1736,586208347920316431466054810),(1741,2292234987869616216),(1760,8390129542029886),(1782,34003049119),(1783,4602273061310914210),(1785,17624981915701),(1787,17475986571804),(1789,4511425016630696090),(1790,25817563190),(1791,4265087366894135),(1798,4403825353660066349),(1802,9023791707545257),(1805,298847063504384990979989998614),(1806,33604332179),(1807,2292234987869616190),(1809,4620287254184906813),(1810,16654588274325),(1811,17209723298955),(1812,6696460177407017),(1814,4566173758384342178),(1815,16868545252552),(1817,302766098836366164282346556),(1818,34021169372),(1819,14321487273631),(1821,17411574946458),(1822,22962928652814),(1823,11687544483519044),(1824,213845),(1827,17694120313023),(1828,8494098489365137),(1829,8460704186473646),(1830,17279518606498),(1831,4151347049530999962),(1832,30646816933),(1834,16524806543015),(1835,8458014430608408),(1836,31317905573),(1838,26486067365),(1840,27432946341),(1841,41757838),(1843,17350251342003),(1844,30648916133),(1845,8354875116201114),(1846,7332600406949521),(1848,32930615461),(1849,24203315757),(1850,24204365989),(1851,23129573941),(1852,26488164517),(1853,199463),(1854,62214309),(1856,26267918593086),(1857,13353362459780),(1860,16524545215656),(1861,8670639898856598),(1862,16042568011889),(1863,8882779749193841),(1865,3844293517493483153),(1866,28367475877),(1867,47262354),(1868,47277717),(1869,47266868),(1870,8178677569393288),(1871,8812409389685402),(1872,17418832677012),(1873,32273978024),(1874,8460567143602344),(1875,32931145362),(1876,27425581706),(1877,17349448422060),(1878,67239607),(1880,54889103),(1883,13378805574973500),(1888,93855),(1890,213885),(1891,27835835015),(1892,41756302),(1893,34291966669),(1894,34426184397),(1895,211839),(1897,16309915047562),(1898,25952075418),(1900,34288004767),(1901,25549433514),(1902,8882986311865004),(1903,32805067465),(1907,28507723925),(1908,27427690645),(1909,8989294401258658),(1911,34426185948),(1912,14872049183365),(1913,215863),(1914,13484350219510806),(1918,50675350),(1919,64848543),(1920,26267918594622),(1921,1107159247668909791855770),(1922,14252499091089),(1924,24202298038857),(1925,25854794588745),(1926,66928278),(1928,17626208774837),(1929,24204447887437),(1932,8989020060222626),(1933,7444104398663094806),(1936,26267918560799),(1937,17349171300977),(1939,2292234987460901401),(1940,17693851638444),(1941,23381431069204),(1942,58031282),(1944,8811239547181722),(1945,17419644021429),(1946,48053902),(1947,3843905110712587398),(1948,4265433514420756),(1949,4406377427778073),(1950,5987719060522049101),(1951,17419646130381),(1952,17419646132941),(1953,3983269733644361),(1956,53565603),(1957,13237654829445161),(1958,9024618900871373),(1959,17557487739597),(1962,28942861364774),(1963,2292093695784419887),(1964,6836922120737924),(1965,23123268745),(1966,8953355324478158),(1968,17624041343021),(1969,25854790905911),(1970,4476815299096638),(1971,34021169307),(1972,8918925657080994),(1973,4477021453314589),(1974,25854794051639),(1975,24202298040397),(1976,2337880964289690685607),(1977,15950982434313),(1978,16795894581781),(1980,24335165587),(1982,4477021460677180),(1983,6608492181525),(1984,8883330311628968),(1985,3898336713567707784),(1986,9861050570910740),(1987,22586397318),(1989,45956750),(1990,45956753),(1991,5984586550283639364),(1993,8177645567419016),(1995,16243340901421),(1996,8988395661241998),(1997,17693851636392),(1998,27425578628),(1999,32928516757),(2001,8883330312688812),(2002,2291985805803291183),(2004,13449173369912367),(2005,26267917808190),(2007,2292129434739424793),(2011,32804502125),(2016,612804715951486085588665498),(2018,47262343),(2021,8877336112151064),(2022,7516410210944065613),(2024,7226153400614545),(2028,53565093),(2029,8460705125734572),(2030,11284102795815),(2032,181071),(2033,28507736741),(2034,26267918564407),(2036,55650951),(2037,25854782762537),(2038,22967089928777),(2039,62227109),(2042,16383207118025),(2043,34290130110),(2044,23123271300),(2045,17351061129396),(2046,33887211188),(2048,14321480180360),(2049,1155123526658522396757),(2051,4566244124846549131),(2053,13421529807901),(2056,25855600683096),(2057,4511425704498387093),(2061,51199072),(2062,53565575),(2064,16447085301386),(2065,23395327006),(2067,9024609486719620),(2072,4406372990728729),(2074,8174478674655789),(2078,23380216818244),(2079,4403825353650629165),(2080,15965778661421),(2082,16589230792337),(2083,17479206497888),(2084,17479206497816),(2085,9024613790091908),(2086,4265433515735120),(2088,4477021453319221),(2089,16524007557193),(2090,17416687291012),(2091,14246312750225),(2093,16513918623840),(2097,23380216818196),(2098,11759356201950734),(2099,8213862748890262),(2100,16860476164740),(2101,15696548432533),(2108,34132786273),(2110,17626207216301),(2115,17479206497820),(2116,12528158519831),(2117,24200636445),(2118,67207839),(2119,16524537583269),(2120,16103487917711),(2121,31326309001),(2125,34006983834),(2126,25548119725),(2131,25952075406),(2135,11759152459979278),(2136,27418236041),(2137,8811378326978195),(2139,8493479469601425),(2140,6505733887642307588),(2141,4511425705306069164),(2142,24206058500176),(2143,24206058496073),(2144,24202299088457),(2146,298876484633130354230061245060),(2147,8882917590800497),(2148,45956758),(2149,23395352622),(2153,16793897839164),(2154,11566103941148),(2155,22590017564),(2156,16244146210861),(2159,8596276664101412),(2160,1135299322630015454613639),(2161,6837678436328070),(2162,21902950940),(2163,11971014608316953),(2164,4548264289141352602),(2166,17480549957663),(2169,8883330312677548),(2171,27835835019),(2172,16315023723157),(2173,1173624206928308641854),(2174,4330716830105901632),(2177,34288796343),(2178,8417809111771224),(2179,34426707137),(2180,14321486214798),(2184,30657321157),(2185,33612457130),(2187,13378666917816877),(2188,17349582638764),(2189,37764637),(2190,16310720350852),(2191,24202298039885),(2192,2291987043023351343),(2193,8883330312673460),(2194,16317309627028),(2196,16513910192665),(2197,33887213236),(2199,32273434280),(2202,8670639898832007),(2203,17488632971966),(2204,4006810749039628455),(2205,8175847295188009),(2206,4566349675407170210),(2207,2143249525012600476191),(2208,4566454058410396309),(2210,30645766805),(2212,4582072751254175263),(2213,32273420451),(2215,16524545215688),(2220,25854794064425),(2221,26198391448105),(2222,3065281999803544279626),(2223,8175373521340552),(2224,4566279105339288226),(2226,66968759),(2228,1182643179879890703420548),(2229,14527781246094),(2230,8882986310260899),(2231,26197312714825),(2232,16503566252056),(2235,4602202830009888418),(2236,98335),(2237,28642218677),(2238,16242135882409),(2240,55650962),(2241,13237930103434805),(2242,16317309628629),(2243,15829951401615),(2245,97443),(2247,9059869699440809),(2250,12392635386517),(2252,9058976868408456),(2254,16315023723140),(2258,8600133716494996),(2259,4511425704498387076),(2261,2310066204542032763051),(2263,12963875762264144),(2268,8495335842613384),(2269,10915477798539807),(2271,4476745910108752),(2273,17419646114477),(2274,16383207119502),(2278,6633563740605292617),(2280,13449174320438815),(2282,4331810446246236837),(2283,6849877879081167405),(2284,3983268792799785),(2285,34290130095),(2286,24199899780),(2288,32927468164),(2289,31871302810),(2290,24607800977),(2291,29583839877),(2292,2183901753897950761),(2295,28947708701781),(2296,17418833472196),(2298,4406377430949941),(2299,4406374607908405),(2301,4476745910895181),(2302,28507685469),(2303,8882986311588008),(2304,33604326559),(2305,8178677567555720),(2307,8882986311865036),(2308,26267917540414),(2310,8918855859934362),(2315,16313948932745),(2317,16796194523781),(2319,9024609486721189),(2320,16524007526565),(2322,8918854247750298),(2323,11832786180124),(2324,10915890115400217),(2326,54353567),(2327,9024686268177518),(2331,11841104795676),(2333,1589289390171825657884),(2337,16309646347919),(2339,45164176),(2341,26197918236),(2342,24205521631312),(2346,8946743051827737),(2347,17471683968540),(2348,17471683706397),(2349,34132786272),(2352,34020360894),(2353,17626207184042),(2354,22590046248),(2355,5992768953668133),(2356,53565587),(2357,8943436048383512),(2359,4186954599251911301),(2361,17555867385489),(2363,2226585613083045338250),(2364,27955371141)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27937,get4 s27937 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27937 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c141d3823944a4e194de2ae94e9058c306843a3fa47d8ad5029c99207480c605880a60bd97525d197066c596e9029d44a4e180a64fe41d30b481d284381ce3768b5a67296a1073d0563d481ce0c3a0f22b5950e6c5951502ac5560258e0202a85425e381c502ac09602a8eae83e40ab02580aa1558f7e00c81c642e92e2224929d045c54a8d240ab045855602a85420258e0217b817f0ac81c502ac0aa045c66a07140ab0258e0215581c60ac85ee02a862a79940ab155809638081c60ac85ee14e853e6f685a600c83da1d38e020ac85f26f682c68e18f7e930846e2c5a162021811602a94164ba83ae68682c23fa41170459c52193833a05f9b09193d60a56d86525e8462b290853e69044d713596a5155c4ea76081c5045c1164b344eb00c85c112fda0664f439356d8c525a842fb263855509fcc5226f426f3689e75082d9c66929aa5074d3224cc931e029932904dd34e5ad95ba20a944d045c1364ab40e76b99a7d025c09676080960be82b262580e6045921a539411702582fa07480e6045866a10d85e60ac989600c85c209f826e08242fb0259d820be81d2039809604580320e4977a63c97da5399842612a4521949de6427831e4c588427d498d10e4c096039866a074a3160e491f24fc94150e4c03202580e60be84be17081d219aa31609a8dae13a86a25d891ba79d86521d39e024278fe677989b21598d3613790b64b8839237a44eb02582fa07480e600c84be19aa3161bd90e64fc92e912fd4e251293b64fe86524369e010bec1d20398096045924a19aa3164fc827f92a94e9074c0e6025866a04596aa5ab81d210d85e610d934a00c96a626a826e57885c2353a20a5fb426f10d891614e874e11d8a2a2f48191074c096039811600c95b64d296ae5aa955a1bd9ab504dc56a4a940e7025804e0ac8116039989604d81d2098d21a4d541d319a843617982b2625804e00c8a1e03f891614e874e11d8bd206481d24d441370ac98966c240e7025804e045866a00c844e1ac813603f85a60f680e646496be570956647a93564659616612899a194a4526c18f52779862a415909e3d989b23769f562b28b5237c8dee30f41d30ce92c505fd3324ca93524d3865253d40e700c8096013811604d80fe1699dfa098817e0ce80e658495be1bd9561039c66a64485a600c812677e8976258895677f866a013a31603991464a7814e41440e777e827e0e1804e074882a4ab814e03941d377e827e0e1866a8c590e687192a505fcde643893224cc932a19487463fb415b368930d04dc096045804e467866a8c593f26c240ff76085c1025c116025843605680fe19985e605f81d2245853a1d3847628b8bd204d96ee064cda2379826d05fe4b25d440ff54b866617984de4d296ae5aa96a603f89aa58285a65fb95e2310817d056c116025815a031891613a415b65f8116025866610d85e61378a1e05685a6245853a1d384762f4a0f2379819254da10e09bcd4a801419303f830e064415b0258436045803217097ee310815a54d953e09b9511056c15a83c426f266817f35397e9056c1220c3899a5fa8c8e4cb40ff09b865677a9e41025c11600c809603f82fa93240ff025811600c8159025c03208d997e19385a603f80c6025811600c830283c83263798a224e3936e1e8936643486f2433899a0eb8c4a7b28b3e21181c62d28b624e28d0e4dd81561b08c4212f937a4f89b121b382c2763a1ee79b9a2103fc03286a811605f80fe19346f791486523d89fc9193c09600c96ca17040970458032025a4ca05682fb07485a60be97525d293865ba97065d3a08e194a4523d89d010bee4b20bd94e206493fa1bd94e5074c42a074889619382fa5d24897539861a50941d363e861a608415b556815a5a985a607446f34db86524d9409700c823604586f203186be00c83022258096169a0f2234812265f83262668de64db93660eb86527b28b624dd89ae89c9aed225c1161bc84eb83c812284584ea65f46f300ca1aa045817e1bc80ff16980fe54d953e4c7950e545882b91486521d1dde64279e0103fe4ae437830e03f81921bde3a23d8a37505fc17e54e46f30458eb200c81c605585c21afa31628786f2517953e4c7951245095222668da23798bce353a3ea5f8874e21b884e310951e549889e0538f7a15f91111bcc12283c830e03f899a627932d056c15a5a9446318684290bec4625be41d34d295e254b95b65aa96ae26a989d05fc30e4d5415b54b95b65aa81ce5ab9de6427a3a104ee08e0b09e7104dc0c65c5411719b86c219b8e0e0b1a31600c82fa4728ba65a49d820e185c2150853e13d817e0be9dfa2588e0e19b920664482b2298813a05582fa77e827e25d89622559d8200c85c2472853a383969219b83da481991277f82b23aa82c604d81d220a9e62056811664f86a35dd804e558407301c8f3d143c0fa03c900a01484fa16844d75ac887659a432f21291e10bec13604842d3584953602995bd0b1c04600b801e00f86d1) (ReplayFast.packedGroup 6 0x562462b15f886621d8882560957e7829579183e44e4f54607287a1f515fd2a264c932515bc56e0c8958515bc74e4f545576188322598450f0c89659140c58a15f85e513ac35e42a44d717c857266644cf64899860fe9901128cf866f4420f0839ba26ec8cbe6ed420f0838cc63309bc1083c20e6e9428700c9809073db9268c88e66ee408b0f59d820228f7e65f408b16b85a60228662133a31638084d61309d8200c99fa0e5839a8ca926200a8a823b486fa03181ce1d3408b1699d8200c840e13584ce1309d820a180c61d38ad608d808a0488b5a0d98d566a581626a842871339d8213a808a1988a42234a31638084d61309d8200c8ad608d81222d683666479a962e5a25e26b8ab61289a0637091120a1844285d44eb84586122018235133c3d6760997d11fda8a6a0847e69f43d776080321039d820f5874e38680c61698d8a133808a1859b71135dd824a644cf3528d5a57a43d71699d8200c840e76083d5129c8b23448b7a73444432348a3e054a2d10f5c3d68818442048a0f202280971858095119cf3a11543d776085a600c840e16b84662878e1a0f5a2ca3108ad604882362f78b5a2669e86333904e410811a3f99e26129a2b234d8c8e44b43d728780322b5812208da0f22f7a3b22d6899a3798da2376905a419906a7629046046a3ae38884a640983d5129d2f64ce410b3b18109119c5ae119449741d959d119c0321038e1a2b5a1160488c8e08da2b63f444432a7a1150f5d5e655b9a5257543d35bb96a90ebc99e85e439360a97ca1bd97690dbc1aa631432f0c394a50c5df9653942d3220a3990b1d33201394490b0d4ea01393590afca162f3429f537804e4d3427f26a9e9508ed026547422326aa0a102ae0b60c5830e02a41d33319b6503ac0ea136413b0eb902a1949b167aa909d03ec0fa19486565ba40fb8a4975102bce0e74185f102ac33a4b7407301c9559029dbee5ab40973539ef901cd6ae5aa960a56d86f64d2403300c80a6760823602985a61988072025803202a843656c8e421b040ab02986621b080720258f7e02a84c20299d82169813a0748d72359866238080323909ce202b822256c84420538f3e03e823a0bd96fa5d1974a08a8b5a68c423b53894de4fe823a89d422334d83260c0938e4de93968fd938902bdce256c844234d814e3cf80fa02b96a654b96ae5a8a27e56d40af088812202ba0f2672830e8df8c5281142234d4934e4d699d21d2a37d03ec2c68c58b9689781722cb863a36d80fa402849674541d31d382220e481cf0af812202b83d1058cb920db413b05580a9029c0a601c809638080321708d7a150978e0a740a702580aa029a11a58380321708072150890a35e8d361308f7e05889c2031874e04e9b75058c99205899d2135a10e0738dd1029c0321708072150890a0258d7a1d3854e34d80aa1308e023df86be17b82b205580a63da990e5b6979a080884605880c6270813b04e8121058c99205896ae5a895b65a99b1658241638fe8122843a09902bd9ca0c3887654840730258e0201c86be29684a67778a423958f1e198866a8e180aa1308f7e00c85c20a780ae14e846a93140af1d3866219980ae3da83d67f4816102bc66219a866602b855a089820a035899204881d2031a1960b094de53a9b1651241d384382d207493324ca934e6c59359074e1120a540af19a866613c820a02b81fe03c8f962e5832d01cc09602aa31601c9c7610da13a0ad81d215d827d0f4d57614042bf1559349074c09601c9c767b382b684e843638082c68c580aa00c85c213d814e074827f13381aa00e9831074c3d27b8416308283d6006a33a482407300c81627608236058809601c8576074423b9359385022c5024cb407305885a602580aa380a386130803208e8a422ad9c6a254895626b85a22e584fa09f824e022807264f427f8d282be247423b05885a602a9d8202584c23df80321d3823a088c0c608882f65d496fa5d196ea09f9749088d426538860653740fb03e803a228868903ec0f203e82c68c5900a14386d2741857e088423b380a3860e4a3fa26482560b1a31605384ea11986ca080860e08e900a8704467380a386155a31605d81f61a2823a06784665a096b26ab96c1119ce0218a9ece17c846646f856e368a0f118accaa11b847246f856e36895c657c8d56122456f3768bce41595e657c856e576460f05386ca08e900a37745574cb934e4d4935a4cf8d568fd44eb0e4825629584ea1b280f208e4393578934a5ab96a60e489bd13ac9928fe84ea4bd8ffa3ff9c823f98122553a1ce3768da257c44eb4d3933a1d28675058c0aa8c580963808f7e13a9c3a0589912183819687141630258e0213a81622909e66690846e0c1c53e17942d33be8e663d4906e3768b5a51395328dd95b90afe42e64f41630258e0213a80aa8e184c23df803205881d379685e611b9c69058c29e26484de14e80a60ea8f6a64396da5e68202211812205880c60afa19607482c30bda2525d49b16)) (q (ReplayFast.packedGroup 6 0xa982321ac803208a88ea582815a54b815219c415b00a8d4e26a97ea310803208a8616056905a7628e262f48fd25a888b23419d6e26d9056624874e08886321ac8da2099865a56da08a59e9e365939dbe7498b76874423300c822a06cd6aa193981d064c1920a281b219a802a00c822a0a9804e02282321ac8da245d8dea08e95ee4d596860af9dfa7c699121d38956570817628f8702406865220588f2595423b0a9803208a808a02596f508ccda258583d657241b300a808a064804e266828a0a99f1a19a917606c961645795a25808dea3168a365fa41b300a81920a282a619a808a7c685b20f6804e266823a06c9e024278fe68088a368c58de906cc02a0a282a6064804e0229f1a19a85b20f6823a287917606c8da2194914e56b954677e8dea8f481362558232778874d092de023d898b108ed5c247a824906cdf1a022804e26693324d5932a15e909e3f9866a00a90c237a8a367b641930a281920c382a602281b208e83160c0803208a861e0319efa022936e4338a2200c822a34d8a3676f93760cc8ad610386ce8608ffe16c8fe67f58235103c02a22c8a3e234a1890c3c28a0a9819202281b208e93324d5931e790909e3f9830e34d8d4a1d39dbe4ce9fd616c93210c3c08a4cc931e790909e3f98da22668dd106cc30e06c931d0c3c99a7b5831508ecd9a4da41930a2840e74d828a65f8a1e0a98da200c822a0c3832608e8ad62f7997a064951e8bd874d08ec28a0a9997e0c3842a0c98cb608c874e16ca1ae20a96ce822952610e8fe626c9fd608e443b2878ffe860a2f6547442b0228326545440f0a9803208a83ff025997d0f5cde614d42a70a998fa69396c50a9c02a0a996ae53a92460f5807e0bd96065d443d70a996ae00c822a187842a23a85a603d977e53a96ae823984679d874e2d098a200a94ea7f58b6203690660bd8f325d483fe43597dd0e4c07e3f142a70a982c283c42a70c3832654f866a00a919a7e8428b0a298be1c296710a2c74a264874a0a296621d1802a00c822a59888ea60185a609b874e43580f60e4428b1d283d60c38326599952208c874e00a808a00c822a3688de614d804e43595fe56a882a03d955108ccd4a2338a1e26a803208a81e210382a60eba0c681e843a21182320a29c360be81922028be617a453718585351d2d49e4cf804e0c093790f5c03208a8cb63ac8c360f594aa22e9c1e187933d0f5c98e32d8eb232d803208a83d60d38bde0c3874a013966d0f5c3d6264d8ba0c9966d0f5c03232d8c3670789aa368822a379861e18580f659895520f5830e2878b5a57f95228f49eca1949f1a21095ad263c03232d8c363ac822a6308bde707861e59c49874e9948e2d793bd260dd9e7f2915120bd6525a896b25ae967e285a10e20b433328e8331259c4b6336495f2a4a2d902bc02a02b49376d99a961179bb124cc032318492700a965d248ce8a363491b1169b29245e1be6a1490b0c088e923cc9762559f0523ac50a19348c318585fe58e451f5c4832254843b30d3851e00c83220ec489f6149856619885e61d48970d097923f846270c886250cce2de0cc48936509eea642480728f9a6224742d764491ce0b58fc11e8d8560c8964d1d2d1fa5d58be25cd47470bd97291c2c04e0c097391bccc1208a46b31ac86f21b4870a1d0c04e459470b1ac86f246986d11bec32243046f31b485fb0c8a1c90bfc35e0d885fa0bf46d31ac86d511dc2b2666404711d80451b2d1c6453804e0c091a11ace31600c822a0d783561af8cd91a2c67660546832a09c9519dd5e601396fe0c095e50cec33e4cb415f0c897f201396f1011c45608a403b0ce92c100ac15e00a918264b914200e804500ac02a0c0802a013a01500ac02a80d464f18480a1057d21e480404719d90b100ac02a011864e00c815e00ec84200e46770ce90c9193d202013a49645a463b19aa40118dc996784462b1179aa5181db766d0845a6f2457f11b909515bc7aa735880114dcd4e35842a73689c8241682a510ec84635288ce79588ea0a2874270d440f368a3de3ff41cb19a81c908ac62a259822a18a96de18a9d825e2422b18a979e15b93de10e840e18a857e5e18daa5b783224f58682186991248193da2d9822a4c385fa41684de3d2853515fd3de118978515bc62a103843a0c893d65e797865b7936224c856d103c57e18a978a4f6843a0c893d6103831e18192e518ac43a013840d183c6561c2460716c892515fc43a0c885a64f5443b4c9843a4f597ae10e93d6181857e760957218d956910ec60e542a46e10e959a15f860e542a476181443b15f860e542860618c8c864f7958a022957224985b255b843a563959218aa3ed183c2ca103460756295924c9860e022957236a899a18e958e15f830e542862a24986066ac93de16ca3ea55b460718e958e18a857e5668606345463b564860e562808a55c857e13093de266864e5669e024278fe68c18639193c60e455840d18ec60e03d860e15f958a02293d1183c60e) (ReplayFast.packedGroup 6 0x124c052115c54a14e8b210b2c2ca147431b14785560b2c3020c696210a7c49261f413704d829e4e2403b36d815a022944e36e934e09a803a1d396ba46196b22b582ca56e865211590563fd8ee638c8b4a211910e210866a77e882e10e895625da4dd115c08a5138dae3d49d9e15999c27d542cb2218ad500ecdba5ae8db6056803200e867604d953229996b202596b619a82b2380a41a17c856a2d141370b286b900ec6ba00e8dba36d815a5ae808a5ac82b244385b26258136557403b36d815a36e8d7a290934e29988d200c845671a8d427c6803936ec15a01386b936dcd9e36cd81a58c4d9f6878159113c44e40b4d9b1138e09257c44e3c244eb113895d08ac4ea08a44a711384a5125c44e125446711384652c5cb1608a403300c8229097c25e08a4d631139595357c44e6fd479b1e68229356c44e88c4d571139eb5354c44e375404311380411bbc44e1bb4d4311397c134fc44e5f94d331138e7134ac44e7284d2711396e1345c44e3ec4ccf1139dcd326c44e85d4c8b3d68229052c14a08a4c8711398d531ad69208a4c671139da5318c44e8d34c4b1139f39311c44e8134c3f113a4d130ec44e7a44c37113a03930bc44e34c4c2711397b1308c44e8094c1f1138f292c1c44e2c14c17113a355304c44e4aa4c03113a48d087c44e0874bff1139db92fbc44e7944be71139add2f8c44e4944ba31138ba12f5c44e9214bcf1139fb52f1c44e7554b871138ec12dfc44e41d4b7b8ae82292d9c44e8794b531139cd12d3dbda08a4b471139af12cfc44e8a046ff11386fd2cdc44e8344acf1139f451c2c44e1c24abf8be82292aec44e88e467319c8229196c65a08a4ab71139d49106c44e1064ab31139cb12aac44e8484a9f1138b652a3c44e8104a8b1139ff1222c44e2224a771139f3d29cc44e85b4a5b1139dd1294c44e3b24a4f1139d5128dc44e72e4a2f1138bc528acbfe08a447311c82290e9c44e0e9446f11b822911ac46a08a43830e082290e7c44e0e743971138395288cc1608a4a1f1138c35285c44e30e416f113816d112c44e11249ef3078229275c44e30b443710d8229050c14208a414f053822910fc43e08a468b30982290f6c282370415705582290d3c66276d415b5a883da63a939200c822a48c861e53786ba443815a30d834e1a2866a10e468b01b807e6758292695415b4e483da1ae910e53782f600c948a1ef807205643db53793925a889d60bd974619a82b20f6856b625910d0f6d3923df98ee51397d21a2850a0f680f615a97710f6d3921a296a20bd974616c83d9275d392169868b4e4803208a868a5a886123df80a1273c63e35745231488051260d92a64d845264647637bf95e118ec8e668044430488b5a1ae440f23a95590e6c4426ec42a300c902e1d8863a00c8e020a8853a796978e7778e623ab8afe84781c6054839d0a8c63a10380320e683960a88a8a008850684d476318e803238085e617c853a0a8463b00c86be90f8ace153853a0078e5600c8666769a4c5183e19603196cd115ce0218e440f00c840e1698889103c03240b9ece76a840d110c45a6cc440f1699d3600c9ced0d2d0ba0d2437b05484390d2d2e2013929d0cadcf60d2405b01682950a9c03208a9cea115812e0e181c90a5d9060de41cb00c9f1a76082b2072426f0ee9d3508cd93e08d41932f081b1056d8f65d298f27c6803208a823a169983e53897d616c86f61a840730a2819205685a6110823201c82a6056832a4e1826e1d382968bd97250a5c2a6368844201c832a4e1970608c826e1d3860e5b58a3e09a89aa46a803208a861e28e8de60569fd62d880da419906a7b28e2a3e88f0218c8d3628d829689b840e089973e247871e1d8460f16c81590cac44208c80720a9815a16c803208a861e0bd944a4ed865618389820ca874e4158d367f59dbe521423301c82a61108de6056934a54b89aa16c955a08c960a1959f5e44f9eca34d874e2d89dbe5934233169815901cc15a7c685a608c85b201c423300c822a110861e0a9a11a1af98921d3a31608c444305682a60f49f1a19a85b25f6977a16998420f6856900ac02a11044eb00a84e906dc02a06d41bf00a81bd126c02a12649cb00a8ff1270c02a43549bf00a8f2d250c02a25049b700a90510bcc02a0bc499300a9b21063c02a063498f00a9cd90efc02a0ef414b00a814923cc02a4a048cf00a9aa922ec02a2f5482b00a8a4d205c02a408480b00a9d251d2c02a8b0474700a9eb112cc02a12c470b00a996d1c0c02a78146cf00aa2ed19cc02a89e465b00aa1c5193c02a40245eb00a9f8114dc02a741443b00a8de910ac02a36743d700a8b7d0e4c02a7b4433300a9e6d0c5c02a78c430f00a9dd50afc02a726429b00a8d25099c02a727422300a9c5906cc02a2af405300a8051056c15a0a9803208a822206c423300a866a77e8dea2558391088c55e00c822a08e934a578829a088952e1949f1a56d415b00c822a08c823a4d2815a578423b18780a1056c02a))) (q (q (ReplayFast.packedGroup 6 0xca082114813626180c68538ec5031c5c20f88f0664f932203193b512acab600c430700c8c2674480322878c9618c84aa1b09fde390820280081a6192830518cdfde00c86be25944ab00c9fde325820231280861e3884a262864a12a9f1a08c460f1449d3511fc55a1448239114c47e1149a020a4998911fc47e4e6829268a447f682829266343f386983f2114c45241c43f3680829266588e6664432f209831102acaba20b404300c80460fc8e4202a8eaa0cb804235887be0d3cc4e071432f01183f22bd8e423608d223b5404300c804602a8eaa0fc8e42260862e0d3860e35b80420cb87be233807211f432f011803218b89820fc8e4202a834e3aa8af634d8bd22859cd6284832e18ca4b60f49c3e048463318ca3c50cbc0460fc8e4200c862e260834e2bd8a167358a1234d8bd2048899a0cb9b3665f432f02a8eaa83c428b0a2832d010c0323258d6e00c8042233460f2bd9a627fd9d3e257434f071860e01183f239080aa00c8af6285a256142812a33c816e30d806e03d834e1ccc3e208c432f62d832e5cc460f02a8eaa01183f23908ec911fd1b2462830248d40ab01183f22bd8e4200c898218b84ea2878d5a13480aa11f9c5e2028b6511fc0460fc8e4200c8a1e1fc898a2fba08211f86b902ac03201183f23908a1e1fc898a2b38bae3568ed22fb898218b8c1e2d98b42717a08202a847f3309b3a11f9b6d134ced27358c8630c8e3a74f447f1149a9d0fcc1c60c1c04600c8ece3b6830615686be03d83f23b49a4208d8ec68209d122e59d462ad87321838bfe0d8803218b8e3a087975e24980f2933847d0fcceaa3ab8eca00c804633ca0823ab8cde3b683061698ece03d86be3588c360f89802134929669082360fc847e18343071af83063b64eef3b48a1e38e8c613b6cece74d4ed339287fe2874ecf00c862e0118ece30f87be3b5821e38e8ed13b5c6be1794ed33838c4d3b3c50a74b86be01180326009a42005891708d83670d989153b2c7be3134ec7110823506fd22206f84293b0d30203192b53a5cb4646d8a2e0b54da7369891d3a4cfc246d8745098d21a098804e5394e7f32594fa1ff812a7138e3a3214e732d185d5399c33a5734e5f04b8d5520cc7f2325423b08e81e21f4415f0ce815d08ec33a08e815f05795cd198c84e7c7423b48384c200c86623aa8e5e20c823a6074e5f578808a5bd46631b080f619885c12d4cb523364def37b82bd04fc13e475804538dcbb630c433b0c8833a57844932a18491135ce0213540fb15780f937bcaa237b4e17066901d230c6122304dd30d68dd1064c35e06446871a1a3160af85ee38584fe06c4e330d88d2206c421f237821d23ec8fa00e4e2b278a225382d39a6624df364a99361169959094c2521564def2a68a8262a4deb0c8861e18497f5118c50a1184b3b2cc8b39377d91a64d845e6564dd78bc931d29eca7a6e9496b25a85c9138d9be138998929ec45e6a444e311799a910cdb6e1179bc10edc04e55240133cd8eda0ed84e20048a7a10c4dd304980c20144dbf14d85f536ed63661e889e5c74d430c895a932cd9526558a0d328e37e83c4c4f01c8121064cb260644bbb229898d2b5d82601395f5209d2fe01392b11eec8261ee489f61e804e58d44876f39b3e1219afd0f6ca660f6485f4e09625168cdbe16847332c98b3213446eb7c6889519ac3168ed447732d8876219850e11d456f22783221ea447787e886661740d31d180d201442f32f0844901dc38a15b807622681a61e9904a3e589761cc9c6e3288bba536856901dc38a15b8caa068885e013832219a986611d9882379803a0d582b21a481468f282ee38582f251b9bfa2558c9e02480761ba8b26901985515bc66a15b838a00e885e0c8804e6208ad611d9c2218781552b5cc4231394ca619485f0e2803a2b58c425329f1a23e463f18f885d2b5df1a0e2856e0ac8ad625d904a9174ad76f4a0ae32a447719a847612991e65aa4477055856e11d8e0232c44772b58a4615b8e0211d4cb32c1893e7a64477396854611d4ad77c68a4615b8e021928e5d19ac35619a837915bc56e2b5838a0a88eb12b5c56e16c86be0d5843a488801e072485f79a9bf91eac7aa59e885e59347ab220886659146771d182e117ad62a013987115bc38a3ae44932a587aa17a438b055814622c83560e280821d184920b89cfa28d942102cdd920809cc602c8925124c8b20519d9293b438b12487fe0e2449312481960d5845624944a70c8804e61f4493055838a27988b22d49ce62a18af21298d050e2c1560e2849200886760aa88de06981a222c83562998a360e7856e2a08af23418d122b5843919dcafe0e78a21124c35606589250e2c4920e288b21058d050e2c18a06583560e286752efd14a5ab48870cf933919dc49219d88862818156129c1a606881960d584a62498b5209d8a820b98ad73a28cb1221c8b2055882f2df880119dc1962ef8bba15a449324f818a06583560e2c38a124456b299a1660d58925) (ReplayFast.packedGroup 6 0xd784b601f8e927f7864a04b80c61fc87fe1fe87be047803206b82623cf85ee142855216c9c3a27f853608da3020db89422389dbe401820204489521368c6e0868b8e1ae8ec647887aa6d99a966e49bba6d4861e0da8ad9098c7be3838e02313421b33c8cde1ce88cd047c04214e803201080c6047888a2aea436005411f29d8d221518e423648b7e2014043010811e390854269c411f09880421af8542086811e00c8dde3db80463489dfa17885de5778d5e18c828a1419c4a30082a61ae978228f84262d089121ea895218482d624d8aea1c288ea0c9865d0b5ccc66da428b010821a77e811e00c8dde3db85ae6818ec624d4263010811e00c8dde3db804630f8d52753857676085ae12f8235047c0423aa8eae0118032086854208e9dfa0b08616071803204b8542895844a3488d862ba8c4e1ef8c3e3549d4e8af979a08d40db2e29d462cc84da112408b1789d3d010c08a031804228f9a4214f9d31010c08a0d886be00580da01085de19285e204784f213e9781047c0c607181521fc87e21ff89260db820203c80b61368cde2e38ec632c40db1af92228c0801600c808a03183620de86ee7c387f21fe87e21ff874e0b585e2382898a0fc81ee047408b0d8808a14f85b21af80da09883fe0a2843a0218da50a2c03213886be16985b203681e2011812e08d845e05b8c3601580862539d420b083662e58b9a3c98eaa18c828a2fa8295117c5b200c823604887be28fa2f671a82c201c83663aa8b950ffc5b2011803201b8ba2354843a1ef8a3e8bd812271a891e01c8642072cec6072426301180321d383fe0de8d5209843ff00c80960488d4a0ff82c1025c0966f143ff011812e00c9c6a291816e021a1b2673a1a6025845e18e426301180320de9f1a10e8e960219dfa6448842292895625d81f63ab878a19b40db00c846607190620218da61d380da71a8262673a1a63878095036c032011812e35584e211980860718c9627987ee0b98632255897607b878a04780da3b0436713889365e683fa6a68e1e6a840976a8845e6dc408b74c808a02581c5072cb9624d409702287d200c808a11980861af8da600590620d98031022c6be011812e0a9808a71a81ca00c88c219582c283c8096048408b00c82a61af885e230865683c808a5e0812229083fd195c03223086be7cb88ea5ab952e19588be58248c300c8ea63aa82c204d9c1a1ae48bf00c85ae245485f011812e072d22207242a703d82a674d46cf49886cd0b1c2c62b595a6217963d0b1c33e2ef932a4d093820b148bb31097c5224c7b601443c720a83c5223c04e58a44c3130807120bd336013946d168c6a616848276f785c11d2c8c691288c91ccd22229b438700c86b20e19dfa3a489c274b89563f18c95168c282168462757d96366ff961d0edc04a55283b618946e737a88c2399425b095812e2938a3e01fa3ba0968e0e2838f3e1a58b451b1caf611b8bee19a44b312c9d91094dbca6f48cbe6eb404b5d9832255640270d8802601282511a8cade2b89c2d1a1c3560d780450fbc7f22874297142a1b26a69afa1d583ee6a69afa2b8809e0a5466f212863329e9b6106dc1b620f45c30d7844619a456b1d28c6d14bc69260043b70ed976512ac12e05b42330208231103c9321b043d32f08baa011411f495811e88d9259047d2860139255019c6c601986e60478f810e9c8d20e983077f180922c282320c143a70e99d2a0f443a70e99fb10fdc03222543d3223808225689460f498fe1e443d3104893e73889fa2768e62234990a64d995a7db889265a852e60443a70e987f20f488ae4058df10f4c0320c143a727d895a2768946200878a3f287850c1c9fe27e89f625889da2258a6e0b8819615a42c365f83d108cc0320e985b20e74137323812235383d1031c032031806e3258d5230e81367f786be10e804104dc0320318d5222f40c700c80c60a1895e04d8af62858bb6698854208c8032031828625781362bd8a162ed9a6216985520b0413703180323259fde04d807e312857e8cc8cda00c423319b85e504dc0c60a1813600c8d623258cb67f781e230e8c360c185a60f882324a582c219b8eaa88380ae22e8bc633880562b08e0a820898a1d783f50b0c03203182863588c3604d83e23259fde30e8cda5b4804233e845264f9f1a26386a20b182c24eb93b64eaa092890939d08cc03203182863588c3604d85a60f88c962579fde30e864a2ed9f1a06c8ae608c43077f78032170a20608e808a760851215d830619285de1a18ae664f840d0c1c0323b68cd904dc0322579fde30f85b203d85ae29685065e940c77f7803228780c616c80162968a428929a4230c8e423d040c700c8c262879fde3258c360c181f612a80c619284b615f9f161b0807e3908136169873104dc5c208d993e74d857614440c712a8032325830607d8c262879fde30d862e260813638f8e4e30880c504dc0327f7898218b84aa325830607d8c262878c3e30d80c674b807e14f8eee93140c7)) (q (ReplayFast.packedGroup 6 0x8094f90b0c0320318cda2fd840d0a9c23a222802b6f9802a68542a36eb82976e7875667142870e4830e3ad41cb1d19e19048db766ba99aa3399ee5029dfba6d94067239806501fc01636d402b29d8af601f80a600a8e3e39381ca3098c320488bb618b8c61091c12e04a862e2609d3d072c02a38f8e4207288de084997674f41cb74b9e228c0402b0298a7600a8cda06bc0163af40a706b8a760298cd906bc07e5ff8029048c8da260835e2ed81b1029ce4229d802a18b898206b80a604841af3908af62a98bae2fd8c222418d81048c6b23908af628587fe1f88a7600a898218b807e06c8d1e7138a0e08480521549f89029c5527fe402b2bd835e2ed80a604b864a28587f21f887fe00a86c606b87be3ad84c2637812100ac35e04b807e29d81ae09183be26f8d9634688da23f997604b81ae0d7802a06681c9091c35e2a68c762ce8d827fe88d20598246175836e1364267290a41a1b8849e125862d098cc0e1bc808205b812a0a1893e1278c9673e835630183a62e0979604088b682a8e522e1872a0e4425b33e9b7508dca9e080421b2ba89be38c85ed074c61e12941cb403820106ac26617982b21ab41877138d55060dfc218d416b1d19cc5058d6961399699056e1965b383260c0936504dc4126034113056804e58c40e70399bbd042c3de32540ff1f587b903dc6ea29b40e76f28cba6f440db2a48aae30a8685029caf6029403f00f8b4628b82b628340a72ed89d501cd62e1899631010cea2395401700c810a0058e5e1af801601b807204281121a1843a010400b060800a06140430a8803235487be048804208681c9010c032010911235487be08d81fe048821a11089361df9e5a200407300581121a180321af80f616b8406104841e7cb804224d806e01c80a604081fe10e863204882d63318b5603986126d5856257e40a70058112104806e119803101cc016044841201b80321198016044806e1af810a1a1803210e8d521ae81221ef8219015d95a6548cba658401701c805600c81120a9801603d80a602581362909c69029c03204282a601086be44480fe015840a03d80162d280da02980720448f6e1a18aea0588eae3808d6606484da07d81aa0668632111802a0f58849058cd3600c81220b08dce4169d8a3f4a22e08686b903fc0da0298072015810a04482a604b8032010a2be03d84221af801616c8a8e0f08a52080812203f88b20748a4e14640ff00c80423db86861119e5a03f80fa71a40ff3ac825a05a9fed03ecd6635c81b1036c0a601c805604281120a9812e010868600c8a2e1128a96036893603d84221af801616c85ae2949f2e17b83e608081227e28c36211851222c880a34da2561ae8ea603e88ea242832672b40db00c810a04482a604b844a28b80563db80421af9e5a17b85b200580f60ad9d2e144a2563ab8cae26b8b4232640a70718073015810a0a9812e010807219e801616c8385015c10a04482a604b80421a1805601c849a01f80a615680fd029c05604282a6010811204b807219e86861269f1a00c80a62788a0a3808e120b982ea2558be64208d822ba993e0d240a701582a6010978d01cc03228b978d015c1120a9803213880563838e0201c8d360718eb204881d20d382360b08a32036407304282a604b803201080563808e0e01c855a06b8eca01f803212a810901cc1120158e023838eb201c8239015c23604482a600c84e201580a60da86b9029c1c6015810a0a9812e3ab8eaa2a5804200c812207482c20d38a321ef8c36293826234da25602985a642183e23f991be373405704482a600c84e21af8dde3db804279681c604880563aa8eae074821a0b087be28c8c220988d36036c0a64218fe637383fa6a640a73898e221878de60294057044810a0a9803213880421af812e07181e217b82b6796844a3778f6e1a186ba11089362e5837a308816e098a3ce01580862ba9f3605c81620368b3207d86320a58cbe10c9a9d0dec8ae054836e080436b0f49d4624d83fa6a68cba6a742a70a986be04281121a19fb20de90150a9c10a044836a0a8c03211382a230b9ce67ec82a61ef874e0d3823604882c23aa84423529a3a1ae436b044803216c8b060da40fb03ea0f25b38c5232840fb03e96090dac03216c8b7e00580f623080722909d423808b3d01cc122071803204d82c281f80710d9db2e1169b610d8c45a689410b044804600c810a0a2c54e2c142170498a8a0658051074c0323ab821a2fa82c1047c1d26d8410b04480320858c3e0a280461af82322c2810a16c811d042d80204242170a28112011808200c8a3e0d88b7e1bf810a0858ed50d8c28a04480460a9c2321528d7d0a2c016047c112011808200c839614e8ed5044c1120478ed5070c0822bf8e7d044c11212d9fde2ed864a0d780c61ef811e070837a0988e421b18c4d098c55a183421b3aa84c1070c4b67f7864a04b80c61fc87fe1fe803253e8d5607199128648bd62558976420878a005834a0708cf264f4113) (ReplayFast.packedGroup 6 0x899f0a0fd432f0d0832d113cbde113466f211887211146670138031197c3160e846571018031059cd9e05941d32d88399005c01607441ab00581a90b0c0160b042670058265190c0161cc463f005a31d0c6c0160c6432f005832d18ec0162b5462b0058e65189c01637545eb00585e9147c01614746230059719185c01618f460f005905d11dc01611d45570058555097c01609745ef00592d9179c0166fe45e3005972108bc01608b428f005828d174c01639b45cb005916d171c01621545bf0058e9916ec01662244cb00584c916dc016188449f005849d16cc0162c345af0059c8d169c016459457700591fd15bc01643e4563005985d14fc016589451b00597b9144c0165194507005986513fc01661c44fb005946d13dc01650e44db005947d130c01658b44bf00595f512ec0164cd44b70059639129c01617244330058eb9109c0165ed442300595a50e8c016546427b0059371008c0168a280220e8a3c214e827a09743f764f842201243df13d8dbd044c1120c1c2b200c428704480860a1838a00c42c70058eb50a1c12a53e427f187829d044c11209f8a360f7427f044827e2c283dd09fc0161fe81121fa827e1a18b6e26f80162db8286181427f3448d063a08e023ad41131fe811237782732348305044c0161fe87de1fd8a0e1278b7e3db4073005838610c82b5010c01620b855e225804e1268ffe3f989b234d8042101807238083627a083862ee82c5010c01620b8daa2668ffe3f98dda26c8aca3fd9d9e3d4826a1cf804211983620fd8652914902a09c89c639e8c5a1c84043005882e36a899a3ff8fe63768b4a26c8d363bf8ffa3ea826a225804e09f811293988b610980427a7824658a8bd20e1890e198427f005882e36a899a3ff8fe63768b4a26c8ffa225827e0128102129824612e89567c944a7005889637d8d363ea899a0138866129962a12d88e612f988a366815512fc86671f44b7012810272088ee1b6991678644a729089ae76f8e628f883862f49e79126c0161d086d5125c0168764467005963e01398810b2c01661883860b2429f005829d113c60a6da43cf0f383b71e382b50a9c2a60ed844d117c01616f444f0059869112c7a6111dfea0ad433b17f8339110c9d233e92b910ccd2e1b7888d109c6b220542470058246589440f005882d101c3521a6a316366814e10e43b70cf83224d442b710180160ed82b65c344070ed832222143b700587a1012c0160ed8322012833e4c843b700583b50ffccf233d83c10fedb6266a87566d743f700597be01395a50fcc0163af9b750adc0160ad41130058111029c0a66ba43df0058e0e3808eb609343cf262a0821d78e0903dc01603d43c70058ac50f0dc02676875670243971a4843637b8c690d4c016225409b00585b5019db2666a81e26d99b6a3419b6e22d81f673099f26d7809a017875a0d483ea739844e14e8be26dc9b4e68a8206019435385c83510e1c016588804e155437b4468876440436f00586e50dac016613887622096410b5c0160b5436300586e90d3c69e0d2c0161714317005a2f10c4db7e66b875a6de402700583560d780250a9c01636e41670058db100cca6e005c01619982a5005c31200c801604b8166112401700580321819fde0c4c0320a98016199830f7b082310a9c0161b0424f00a82336dd862a6f2421f0879a29088d9be116999d087c36268d42132f79b69059ca8608c415f67d845a67b410b29183920428d6a396410b0e482223d740c709380270118c1a0a9810a03188960578e4238e821e1fc87fa0548146059821276f878e03c8026014421303182a6011815e225830e29b416705988de08484d10c3c7f226282d619f94c90aac8de0aa84d10b5c56e36d42c32278b560add856013961d091c3220139865087c0460578e3a39088960a9810a05980c626082460549d3e1ac8212249821e2e5a29e20a83ce2cb80d229b421f39086b238e82122fe9dbe8c0855a3ae896a20783d5084c166084821e156410b057804630381090a9cc0e011410b093810a3ae424f005815d042c10a3a9815f33680c5042cdf676586b20318a4601189822fe8c1a0c5810a0a98cda390815e0548a6274f86b20ad8926093894214485d214185ba3a78e1653342b7087821214442a72e98311042cba60c486b2031804637d824605489822989d3e1a3a2ca17980ae0ad84fe0888b260f185c903ac1560fd40c71a2804500adec200a80c6042406b07f8d3d00aca22336997665c808a01a802a08e406b2889ec233687e265d87fe01a85b23028bf60d787f270a830d01ac0ea2888cda65d9972022806a0a940eb28887fe1fc87e27b08c0a2fd82c2336835e65d9972175812e0b580ea0c3d17e1c040eb31d8b6a2ce80e9022c5de02242d770a87020ad882a355406b28887e21ff82c21fc87fa7b08c0a2fd830e0598cda0d7812e01a82b60b5836e53e406b11e8cda0d787be1c08c762ce9b9e6719aa66eb9b0201a9bd10c3c15222542d7336812e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a83de18a442f0c88a467ec836607f83de18a842714e8e290d9c3666e9429f10983220a744275aa910612d43ef0db80010f7c5fe14c42bf12585e106cc1b20af83dd0f0c68a33643bf08d83224c743777648031035c0b205595d2011812e05386860e240b303584e2011812e3558c122e88d521a180b200c43072d582a5035c0d60aac23209fc6560b141bb0c8827d064c2c60c340d737780461278e02799830603582b606ea1b21d6875624d86320dd8d7635a9c5e0648b2a0aa4377011812e3808dde7b39e7e1d28a4e07d83c106ec1ba1c49e7d035c04604b8dde035808605b87de48a8031035c306011812e0358dde1278376293842e0ef878e0fb8d7606489720aac2aa3a385c216f8e4639c43ef0c18e5610c8d9a00c43bf011812e2938c9607d83be0f0c55a173991200c43bf08c8dde39184324ec80310ddce02377849e79f8d7635a83761f588ae0e4d22a07143770118e023d78a46377868650888021e384922648b462c9866a10c43070118e0203586860c181127669e8286c8d7635a83760ad930622aa3720ef8b450ddc75a1d5893633f86310c1c04604b8c9605b808686c8306011812e05b808686c8c9618c87560ad979600c83760d2430722d82b61d6893633f82310aac43208c426725683a647b425b1d686ad085c75e1d499de11699a107bc9762558a361068785063db8e1d69ba103fd5ae0c8851902dc8fa0c885d1000c0b600080861fe8afa1c58c9630e816e15f812a04c815a03f91dd056ca1e309839209940ff09680b5022c7920ad400302d81ee0f09b7600083560208afe24f849e00c805f3b482aa08582021fc83ee30d816e38e9676148400302d83c26dd8ed207b842638e80021a783f607d87f230d8c261a2801e017898218b808a03f8306283408b1238089034c5820bb408b03d83e679a8159017c0b603d8649000c3c26dd80b61098e4238e8ed207b800a00080d264d993a1f881522ed864a0d78ae60229d3e17589422099eba063400302d83c26dd84263908e3a3b481ee0028e0a260862e0318c2630884528a783ea078873e0008ede0c58ef608d83220179a85115c476155885210ec5060c89679109c3c20fc43ff02091de05b43c307b80b60ff82b622da37216797961a796d209341ef0cb81ee20c80b702d835102ac9ea12780a908dc40e09e40b76da85320f0816604780b608d84550f0c532109811210e83c2093859e0ad443b14c8426044800a5e58439109c53210986ba3428d062e080091aec6ba011853208d46bb10985321678a7228d459f1a797962ac453314c88b222d842706e84260939fb218141bb0219cc206e45336dd853200c445730b804510ec3fa0ad44270ad842633f83f9109c0ba0ad42432b98cf622b8c3105cca4671a40bb66a80ba6d941230448155045c54e04540d333c8ae638d40b76d88cbe6db40a73508425019c02e0498521002c352002804a1a18172019814202980d207d8032101a3c21d180b60b840d300286860128172034824200c843a3418e8a01981421d180a60b1812229582e28f09ecd048c1221608349090c0a60128172019800a1a18dc6090820200c81961158659090c04a05c8066050800a1a182421d18031090c0a600280322958dc60b8840615380b77b382c5029c0d20298cfe09040a70128172019814200286865e680a600c8a5602d84ab1d18521090c04a002868605c8066011824229581420e2c16a00c437b1488031090d08e684820105cc0d2002806e020979a423804633f9a1293c406700281720908c361a180d205b8c4a04b80467398df22ac849e00c8522255897625e837a07f8cee019437b4778786555424328d808606ec4aa0114173034800a0d48156051815222c803204494220e2804a1a180461d182e23048be642340d30d4804a059824200ca2962e580d201b81f203c837a14840d38a581720208ab2371a4423f681422cb84560344173012800a06e895610c83f24238b323d381728c39ece0b841bb06e837b0a0834906ec04a64d8b9200280464239a1206e82ee1678e8621e41bb29992d60a0a3ca06e400b00286b902ec75a6d7400b0d4800a02e993664e837a0558ae6134c306134437b059804a090db662d682a502edcfa002806e1a2824207f9b62059803202e86d2126833e0de40bb764814207f806e196874603c80ba0b8a2120b5468b15f816e3b48a1e18b898238e9c4d14cc40610c42430029cfa012824230495d21a281ad090c6be5e6405f6dc9b5e0179a2a869829214c824107bdb6207b99a91aedcfa1ae804a1afd75e42346bb73e86bd002dcfa33c800a1ae81f21afd79a01246bb002832e1ae81ee29599a91aeccfa6d8400b3378cf233e9b626d9800a19281eb7c58031002d9f207a9b6e2038cb66c9848e31790363ba831600244436d89b661d49b5d0ffc3fe11046af6d7891a6e5469f1e392ba0ad469b22d82b51a3cb6e06c4523764852119fc53e21984c119ec34a0e0845d0d0c7260ad425f0978382) (ReplayFast.packedGroup 6 0xd481026dd8c8a0078015019c03e00c8322119902a4278fe60a9804e01984fa26c8d3676f85ea793829e01cc3520078155019c03e00c8322119902a4278fe60a98daa78582b500fc322179863a0c082cd009c0927f18b0a82a811663f9cf273089ae09c8356009801e19e92ca00f850213589f20ae8536193a26900fc356007846a08a843e10d92121ca9d3a0f2864e33b8a5e37040370479b6900ac0b600e40270098036129402700a802601e801e2c586b200780ee19681f20dd403700a802601e801e0358b1500ac026849807a00789ee252a42e82a877a1db802a0d48036040834900dcf0626b849e234801e1bc85aa164804a00d80f2059803e0cc80aa478403f16a804a05985ca47888761b440370079012041803619c402b90b876e01e894a00a801e28a86b203e89ae23484a611781020f681c500ac6b226b88d2007845e19ca00e26d8031009c07a2c2a0aa7f1811604d401f00a812e009801e355402b009803e01b801e011802a32594fa0a187ae4c1810d00ac03e37c8066009801e00a84ca01c8df6061407310c806700f802a484405f33c824d00fc0260078e5e00981320564027017801e009823265c8c961f88391009c05e00f801e00a8066390807232580260318c1a1f8864a10c8a623248826177870101cc01e2fe8c95019ce02017801e00a8dde0118f6e0198bca05f8a0d019c05e0118f6e377802a71a8e0200f801e305806601181c60fd82b21a48aaa0ba40673db8dde0118c1610c8c921a5817e086405f0078c96020805e00f801e01c849e0428e3a1fc94fa2a281c204a80660e982d6652410b05c80020888082007832e0798a8a057407324f8b0601c405f00790161819cfa0208c460d5801e0e3860632587f21fe8bfa04282a22a682b6017878d00fc01e0638c96405818e05b800200a822200f828a398418f05b800202c823a17f8612377801e0cb8c9607184c2044909248a8246349886a18c403f1a18dfa37f803e0e68a020a1930609682b505cc01e405416f303815b0078c95048c53673581b101fc78e0ad807e1e382b604899b21d7818d048c7521d699b501fdba266e87566e4405f2bc83d60e7403f2bc868e2ac401f007803e01780460208c36011868600a8e0271a807e36f40ab025a1ee115405f00a801e00f9fb23db8dde00c80f639c8e9500fc01e00f80b2153817100fc152051801e1a1803e304838900fc01e054805e05c8b363db8dde1a1803e249802a38080aa0808dd206683f62d18c162008a9660d812207640ab000833a054801e051868607d816a74d8612197405f007802a0118b0671a403f054802a237801e05c8b363db803e12c8031007c05e007806e30480aa051838904ccfd603140ab007806e05b857e3f5802a18b89827138e3a336401f017801e04b80f6319405f0098c39007c15a2c6801e0178c0e05b80820938cf233e83cd017c15a2c682b604c87f20a8815a0ad816604c80c60a98b56054802a1fc80aa24f8c1a2c68e42017854a0c59a423818c2e07341d318983220a34133059801e056800205b8c2602082b60a9a29e2d5a069007c01e05181d20f0814607491de04a812604c802a73e893e2bf849e8ea8d160999cd5074d1de0498146007802e0568b1a0ad802a3018cfa65d8b523369b9e0c581d207a8e061b7831907ac02a0ab89623809c4d074c1fa2558379056c1d21fe87160218afa30e816e15f813204a91de22d8159074c1d22b981ea0d7812e2ed8c66380824208089722aa8a9e06685c20988296012820a33c84310a5cbb60d78ae65e58b7218f8c32235997623c9d3d098dcfa24f8b7215a83d507ac1d230b8ae618b89823368cf213441d300a878e64581f61fc88b630d8c2607a8e0207483f60f980d3034803107ac78e07d81e9074c3a6074421f262a0821d484422fc9a8d085c7ea3e241ef71099e21d69c31074c08224f849e318407f1518b3501cc02a71a406b1438561019e44a1e9a2d500ac072291806a00a8a427f1821e085806e01f8356211816e07482b604081ee0198031074ca4601c83de00a9fb201a8a427f1821e08582a6104804a0748009085c846000878e0ad9fb20858399087c07e291802a01a841a21183fd01fca46325407300a8afe3928a422919fc601a89de0209cfa312807209882b6104829501cc8460598bce20e845500ac06a2118a46277802a08c868602c80463258c3e30d8d5204b805208084e2021a1b201c875601f82b65e584a500ac06a2118a46392802a0c38cda3258d52059a00211540970ad836a21c855501cc4562a781a619b831901aca4601a803201c836601a803201c8e4a6eb40732918c9629089e607f81f60b88cce103809639280727c5864901cc7166e78cda01c8c2e64540970008a460f78e460259fb20888292087409700084e202580b20a483ba14a9a010f7c6067ec82310d9c6327ec836501aca463258a4601a8e4a6eb9b7607d85fe09b83de7ec84250f7c1ea0c3406b0c88a4610b863202c8046)) (q (ReplayFast.packedGroup 6 0xf1801a009813a05680220fd401b009801a2348116012815a04a813a03e80223dd812d006c0be04580260888136056801a00ba1f208b402f02f81160098136006808e835a1f28258a827b3896e0d681160128026088816604c815a04a813a03e80223dd979a0119d620509caa19d805625f85ae03a9b81006c0be045802604d802275881c60348a820f8835a00680ca8ce802e02440bf00981362c080be88840d316380d102fc026045804a088815a04a813a03e802223480be06b84ce04bc5920d24117021802604e815a4569d62050838900bc046173832d009c7ea021811600b8026008870e2c0847e0d79d62173842a00c411700b835e0a9802600881662d580861fa8b121c395422c0828a09b855a17381be00c40eb0c5832102fcd7a129402f008808600b8045024c55a0264027024808e050802e00940931fa9d62023870e2a48389009c0221fa802500bcafa09a4027011808604b402300b80220099cf22c2809273382c6100845e1688031024c1ae0b183561b3845d01cc2b621682d500bc3c6055802273c83c6009829e09b80922c286da1c3807202f811e00b40bf0a781666dd86020ad82ca21d9bad01cc84608881320599b7618082ae0ad82ca0b5899e85e8bda3eb81cd00bc472344402701c8025008c3c60e080ea7f18b0a024870e035849e09c81160d289e6008835600c82820b9802e0b8858a02f805108bc16606b83260fc402f00b822d0cbc032190842a06589c90c9c04a0a782a62d69c450c8c6b60a3431f05981ae128414b052867d01ec14a01e430f052860d0c0c14a17142fb052a2e10bdc14a16e42eb05285a508fc14a08f42d7052853d0b0c14a5a342bf05293290aec14a4d242b705284c10acc14a12f42af05284b90a8c14a5ab429705284210a3c14a0e842130a7819a084428b6839c1269985266b3427b214879e1f08fa63ea871a40fa35e05c42771a580ad08dc102002422b064829d052c14a0c885b208d41bb0c58621052c3260c8857600582f61888a6609e829e0a9828a08a81ba18684368649d820ac86920ee852e255827618e8abe052a06213fa30a0e59a3d08ac31e6dd832200582f6188827a08a428b0c782f6188832200581a20d3422b06b82c631f82290a1cafe34c427b0c882f6188819200541bb00781b909ac7e61c340e70398d0205941b732081b505bc95625d816d005c5ee00584c1099c61e18284c1075c14e1c3410b0698201041c0f20428aa283381060d2412f04b81d5041c06e193810605041ff07f8165083c20e3418165098c34204c815d097e4120a9425b1e981e1092cd0e22e816d08ac1a208a86aa7cc42470029b75090c2220ed423b088816508cc01e055422f062852108ac6aa06882ed078c34220d41070788105080c2020cb413704d832d04cc1320cb42231a6832d040c1020cb40f303c832d055c1560cb4153054832d086c8b20cb4217226832d07fc8a60cb41f707d832d07ec1fe0cb41a3068832d03bc0ee0cb41f307c832d065c1960cb419f067832d069c1a60cb418b062832d050c1420cb414f053832d051c1460cb41eb28c9f99079c35e05a41db0c88bbd074c22e1d841cf286866102be31602b41c70218215058dd5a05841c32b486a106cc01e0fb419b007836d064c01e2d3418f0078a1d061c01e13a417f0078d5905ec01e2f141731e582b505bc7860ad415f1e282b5056c7760ad413b1de82b504dc8ae0ad413322882b504ac76a0ad411f2e082b5040c1020ad410f2dd82b5042c7820ad40fb1dc82b503cc0f20ad40d726b82b5031c72e0ad40b713d83224cc40ab14483224d040a313683224d640971be856d01ec61613040770078c85019c60a000403f13c8e29005c0161998316760862100ec4660af401700580660c884061194017019832201e849a09180960cb80160a7803e39a803a00788a6069847a053804f2698c7216d40170198322025832e00f8e6a00e863a1948dae103826a0138e1a1188de67f286f608e909a427804a7628fe63bf9de600582a609289aa26c8ee615983aa34d8b4a137825d005ca3a3868322005983a38b83862f4807602c40970c880660c7840d01ec0660c8840e019804e1798c5a00f8e6a00e80660c88dae1948e7a42790a23f99de63efa452012807a0a7801e0a9831e3b998b20cb8b4a0ea81560e19fda0ad979604080260fd407b0198e6a38686523168dae39e90a23ef847a0c8807a0ad9fda21883860cb8076064815501ec06600f8e6a00e807a386804e118823a37986523168dae39e909e779a452012909a762847a0c880960e1817a60e879a0cb4097724835101ecc5a0a982fa4d140670198322188832609e40670bd81d100fc032101803e0a98daa00c804e32d8322119843240a8c5242790a23f99046019807a0ad80960b089a28e68dca2f483b234d8e5501ec32200c803e119902a4279de63f982a604e804a1948cb610c82a636a804e0c884fa09a98b226c8ee615983aa2d2807a0ee8516028407b) (ReplayFast.packedGroup 6 0x80812600b81ca00c402301b804e01980220099b5e0008aee075402700080222d2806e013806601580262bb805e1c3405701386b600b9b7a6e78e8a01e402301b802e013807e1ad80220c480826e74023013806600b802201583f501fc06e01380666d79b6666a80261d79b61015c026015820213184e602f81260309d82077406f01f86da01b802e0c48076020ce8a481803101fc02e2d2807e67187566eb80fa01ec07a0a9407f00b80d20a98b4a01ec0020c5a2ca48182ce147862236a8a1a1c1406f01386b66dd83fa04380b9015c00201581d500bc0ca00b81b9017c14e020808606c805e01f402f00080ca1b485560a8806e05d804e069818a068819610e85ee1918c5a09790a23ef9c7a00b814e0149222000806e065818a03286d2014804e0a881a217b8646069843a316825e42790a205d85563ef9c7a1e7882224e892a574871a779909a720807a0429ef20cc82c228988ee1b682a60568b4a23d410b000804e032806e06882a217b8646069843a316825e4279de605d85564288fbe71e879e208871a24e82de065818a1b48052237881a2118c4a0b695d204282560008a6603589b605781722ca8aee008890204f85860a6410b2c884de2738572179407b2378a660a882267bc8b2207484de0b089ce0358596179406f03282a203281867c5800201386d201b843a01e855617b816a0a78de639d802e067406f07f810a01b8c7206082e2023ca06023416b000804e1b4855600782a6368819e7d2816a10e419f08e820201b814203c84a905ac10a01b814205a418706e80cb00080ca0bd418331c8521032c032032804e06081fe069810a764806e06186363fd833e76781da02582be20f8646310825d061c1a607f804e0788a061ed85fa19d4183060804e0cf80a9060c04e0cf80320d881ad059ca6a26682a5013c0320ad81b60ac804e07f81f60b581664fd8039059c0020b29382071404f00082b60ab899e0ba82ca06d818606082d6069810a1019d9201b8166013418318d8ffe3e78ffa3ea8ff63ed886e286879e0609fda1f281763108bd20808766083418700082b60ab899e0b28a1a06d82b206782d688f8ffe3f982a6010818626c80d60c3418700082b606782ca0ab899e0b5a23e28681b60ac8186010829d067c2ea069810a0789d9201b80f2224418700081b60ac8daa0b282b628682d6067879e88f93ca8268ff63fe8b4a3ed8faa1f187ca1b68e1e0ed823606141c77c58295060c18271e41bf00085d906ddd82002410b07f8109067c002067406700780660a741af0af892e028405f01780b1067c2ca21382d5024dbd66dd8e1e6f2402b024802a6f440c70318089066ccb60c7418f32d8b11059c1b60594187092816500accb600a417f32da0a505eccb64c6415b0908165055ccb60fc405f0178165036ccb6036415332d818d051ccb612b413b32d82f904dccb6903412f32da3fd04accb6493412332d87d9047ccb6891411b32d8599045ccb67c0411332d8ca9043ccfe05940fb33a8165034cce605940bf31e816502bccb6329409b32d8c9d024ccb610c40030f18232000407310d8091000c29e000821a06b8072000821a05981361fa81561fc81fa2f781ed024c2761a5901d01ddb9e671875a6ef40730558b4a000821a059821604d884603d801e0a78bde335903a4138fb6046a17e17b843a099871e315881226e9c65005c572026400b0c5828d000c00a0008016055811e0438d2a0178091005c0020028156007829e03481662f780726e9817a112801501cc156000816600b814a00f825900bc01e0a7806618281020914017007829e6d89baa182802d000c00a055801e0a78152034801600081662f79b62652994e6e9819a1828ae605e818605f87fe19280726ea8122067802d000c002106805e18c4003007829e0008066099829685f8ff676783160a39d82366863a15e803901cc01e0a78bde6e9817a8e2802e6ea401700281460558152005811201c8202106805e1a1942219d803101cc156007829e304806601c803f0698031005c166055801e0a78bde00280d2005860a6da8ae605fa0a5005c1662208015002c1560028166007829e2f780ae00f87fa0c19bb100fc0d2055814601d80ae110803e01f407719282f2083403f055801e0a7800a0598bde02b819a18282ea087803e0129cfa2d79bb100fc49e051815605480ee0e3805214d88de13c803e17d8076534400b055811201f8c120558112034814602f807e007829e054800a03e80ee00c9d92014835a12086c902fc64a0bc8d05002c07e007829e02f800a03ec60a0ba838902bc15602b8112090816e3049cc600c40af055814603480ae040801e0ed87fa08382f206b860502bc15605480ae06187fa01f816e30480eb03c837902bc0d20558146054820e02482f234a8606363868224880ae0678259034c032032c1a27c540bf3448286093409300780b20668212059800a093408f1cd819e20d40572be8aee083402f0a58c560b5401b))) (q (q (ReplayFast.packedGroup 6 0x983160ef82a692693f60068ff500bc0020c581920ef402b0a982ba00b90024118ffe3f989960c583be01b9ec602d803e0289db2310802900fc00200983160ef801e06482bd00ec132002401b3ed8176006400700181ae0614037076800500bc636061402b0658185009c13a061401f0608005006c13e06140172868185004c336001400f0cf8005002c3c600f83160038622001801e053814276486d2002400f001801e053814200c833e7648096002c0520238675001c00a06182b6005800600e86a676c82820bb800e310817685780120b5401700081860ac82b600282a602b8a1a010a499004c3c6069400f06182b602b8a1a3ed8ff605940070ab803206182b602b899e7b78ff676780060a58026916819e0b540070629d8218e400300180020a7827e0244007056800e001827e6ef400f0038006004829e0a98d4a034806e005829e09f81566a98f8e6e7401731081520068199003c15211b800600a802e00380160a9806e6e840170f1800607e827e01d400f00b815200383c605380da00180120a7801607e81f600d895603582a6352830a7318e0500dc0da02280c625d837900bc02a054801a2be810e6ea402b05483c605380da001884600b81be00a81b100bc84600b801705483c605383b605b812603a400f00481522f4829e015800e0438afa0f1801602b82b5005c05628c82a60c080623fe90023ea90462de807e05a879e03480d60b5804a0408261003c3c60158bd20a7800e02e82ae0ad83ae400904606882a5003c29e0158a32001815200382d6052879e2de8faa3fe8061003c132066400704d8baa05681520f1829e04a8ae62ed817e00482a63538d4604b83ea107840a34e8b9e09f9a7a0059aa60dc9b022c78f1a3c8832a29f8ee2669800600380dd005dada6799b1e0278059004c0164168046013829e0048a320058ffa416805e21180ba02681b2040802a00d83b5017c29e017826e180806305982b5017c5aa0a9a49a0ae89b2179404f000827e70940130009b720f18011011c04a05782a500dc0164168b4a37382a5005c0da056815211b9d8a3ea8bd20a7800238983c605381420048a3207a80be0118e2221180ba1b68de200583b604d83d203d8bb206e80fe1219926122401704080f2014853636f85f213c8015004c2a604a8002004806e6ee8ae605f4013000815205380120a78056180815a00d8ac26a8837e6e64037056815211b800204380f6029848a1219aa26e69926070837d004c15200681be00a8afa01a810e03d80a60179bcd000cd360048b4a2ba829e0a98dce4168faa76280da00d83c60008bd2054811e046812a11b855215085aa05f80f606a80d638a8ba624486da06d804728c87cd000c01200d84160aa83ea34d8b4a0a782a6373905a2ba814e011817e00084ee2c988e209f80660739ad670c884607a8345011c01234d8b4a0a98dce416804609b829e055860201582b603280ae07a40470048036105840a10783ea142855209f80666b59a6e6c699e2027829203840370048aea04b817a045807a01283c62349ffa2cc849e15380b2041827e08240130f180120a782a6011811e362826e071814e00d81fa07d801a013806209f80e5013c29e04c827e013406304781c68959ffa021807202040370838036310860201580ca28c810a04083b603586da05c81ca0d082d5011c2a60f1801215385aa01880462bd811a04a80c2043819a03d81fa07d801a0fd83e603387b206380d603140470f182a6153801216a8062053814201180ee07d81e600c40ef00483c60a9854e16a806201180da05381421508552083827e00c8b2201480ee0fd8162051406334d801e01582b236a81120ad401301284a60d2850a154854e150855e0a980d209f9a6a6b49be201882060199c420548af604680c22388bb608f9b4a0048ef1019c29e0328185013c9d207b8602032805500bc06602e802d00acafa048810e111401f007804e0a7402300a8021066c19a00841cf0948021072c27a0084003000870d063c022000818d071c212008403700d802105fc17e008417b05e802106ec66e00840a700080a506dc0020c641b3008800211541570558021036c02200080d9052c14a0084153000815200841a30b48021067d22600841470518021065ccd2008418b40a802104ec13a008418700082f5060deae00841370008136008412f008800204b416b8e6802104ac0220008129057e2b200841230488021047c022000811d046c0020468021056c0220009e4504fe0ca00841170458021049c00257441136598021043c022000a18d042daba00840fb0448021034cb5a00840cb2f68021030c002747802102fc85200840bb21c802102bc876008409b21f802101ac00201a408702b8021020c09a008407f332802101edd1a008406f2d58021019c882008405f3158021015c0020b2404f0008022054844d00bc00215540273798229008c3c600c802200b81f24fd402300b804e0bf804e019802208e814e) (ReplayFast.packedGroup 1 0x180120018002195800a00380320a9803606485ee007803a03e8021002c84600281b1001c3c600a803a00b82ba02a80060af8016)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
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
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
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
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  intro h16 h24 h64 h70 h76 h78 h88 h92 h93 h94 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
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
  have good : Claims4 f s27937 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u92 Z1017 92),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1990,(zp true [25,37,38] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2770,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z186,(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),Z186,Z186⟩,⟨(R u93 Z1299 93),(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2199,Z2199⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1532,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1532,Z1532⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z781 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1775,(zp true [14,26,31] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 55 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u93 Z1077 93),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2787,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z276 70),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u92 Z1337 92),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2225 43),(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨Z485,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z485,Z485⟩,⟨Z1580,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1838,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 7 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1160,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z2066,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2066,Z2066⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z324,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z324,Z324⟩,⟨(R u92 Z1391 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2242,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2242,Z2242⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1608,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1608,Z1608⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z920,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z920,Z920⟩,⟨Z1883,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1883,Z1883⟩,⟨Z2673,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),Z2673,Z2673⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [11,13] [16] 1 0 (by decide)) u76 76) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1192,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨(R Z2099 u112 112),(zp true [37,61,62] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z345,(zp true [22,35] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨Z2522,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2522,Z2522⟩,(zb 0 0 (by decide))⟩,⟨⟨Z969,(R (zp true [11,19,61] [] 0 0 (by decide)) u76 76),Z969,Z969⟩,⟨Z1964,(zp true [22,31,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 48 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u92 Z1029 92),(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2017,(zp true [25,41,61] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2775,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z191 u76 76),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1313,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2203,(zp false [9,30] [40] 1 0 (by decide)),Z2203,Z2203⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [37,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1536,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1536,Z1536⟩,⟨Z2329,(zp false [9,17,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1781,(zp true [14,31,37] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 57 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),Z1100,Z1100⟩,⟨Z2052,(zp true [31,35,38] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R u70 Z286 70),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u92 Z1349 92),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zp true [61,62] [32] 0 1 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1590,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u76 76) u78 78) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1849,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨Z2637,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),Z2637,Z2637⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1165,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z2076,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2076,Z2076⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z330,(R (zp true [13,61] [16] 0 0 (by decide)) u78 78),Z330,Z330⟩,⟨(R u92 Z1395 92),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1612 93),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z926,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z926,Z926⟩,⟨Z1887,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z139,Z139⟩,⟨(R Z1196 u88 88),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z349,(zp true [22,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R u93 Z1504 93),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2312 45),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z750,(zp true [7,14,19] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,19,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z981,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z981,Z981⟩,⟨(R Z1969 u6 6),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2734,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2734,Z2734⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1038 u88 88),(R (zp true [11,25,41] [] 0 0 (by decide)) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2022,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z2022,Z2022⟩,⟨Z2779,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z218 u6 6),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1317,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z455,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z455,Z455⟩,⟨(R Z1540 u29 29),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1807,(zp true [14,31,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.2.1.1.1.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 8 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1120 u6 6),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2056,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2056,Z2056⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1371,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1371,Z1371⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z512,(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),Z512,Z512⟩,⟨(R u93 Z1599 93),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1861,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1861,Z1861⟩,⟨Z2648,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2648,Z2648⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1172 u24 24),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2082,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2082,Z2082⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z334,(zp true [14,22] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1412,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1616,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1616,Z1616⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z933,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),Z933,Z933⟩,⟨bk45.1.2.1.1.1,(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),Z165,Z165⟩,⟨(R Z1275 u29 29),(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112) u124 124),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2155,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z353,(zp true [25,41] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u93 Z1510 93),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1754,(zp true [14,22,26] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z986,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z986,Z986⟩,⟨(R u70 Z1979 70),(zp true [25,26,37] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2750,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z2750,Z2750⟩,(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1067 u29 29),(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2043,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨Z2783,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1327,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z474,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z474,Z474⟩,⟨Z1572,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z793 16),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u70 Z1140 70),(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2061,Z2061⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u92 Z1387 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1604,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1604,Z1604⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z905,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z905,Z905⟩,⟨Z1874,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1874,Z1874⟩,⟨Z2664,(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2664,Z2664⟩,(zb 30 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1188,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z2091,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2091,Z2091⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z341,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),Z341,Z341⟩,⟨(R u92 Z1450 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1625,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1625,Z1625⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨Z953,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z953,Z953⟩,⟨bk109.1.1.2.2.2.2,(zp true [22,26,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [11,26] [16] 1 0 (by decide)) u76 76),Z174,Z174⟩,⟨(R u93 Z1286 93),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z2178,Z2178⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R u70 Z380 70),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨bk109.2.1.1.1.2,(R (R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z776,(zp true [7,25,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1770,(zp true [14,25,31] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z993,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨(R u70 Z1985 70),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2762,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2762,Z2762⟩,(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 47 4 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u92 Z1023 92),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1999,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1999,Z1999⟩,⟨Z2771,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z188 u76 76),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1304,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2200,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2200,Z2200⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1533,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1533,Z1533⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1777,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1777,Z1777⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u93 Z1083 93),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2049,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨Z2789,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u70 Z277 70),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1342,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨Z495,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z495,Z495⟩,⟨Z1581,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk109.2.1.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1840,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1840,Z1840⟩,⟨Z2626,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 61 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1161,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1161,Z1161⟩,⟨Z2067,(zp true [35,37,38] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z325,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),Z325,Z325⟩,⟨(R u92 Z1392 92),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1609 93),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.1.2.2.1,(R (R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z921,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u112 112),Z921,Z921⟩,⟨Z1884,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z1884,Z1884⟩,⟨(R Z2675 u124 124),(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [11,13] [32] 0 0 (by decide)) u76 76) u78 78),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1193,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨(R Z2100 u112 112),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z346,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),Z346,Z346⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨bk45.1.2.2.1.2.1,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z696 u6 6),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨Z970,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z970,Z970⟩,⟨(R Z1965 u6 6),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1030 92),(R (zp true [11,25,35] [] 0 0 (by decide)) u76 76),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2018,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨Z2776,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z192 u76 76),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1314,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2204,(zp false [9,30] [46] 0 1 (by decide)),Z2204,Z2204⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [37,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1537,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1537,Z1537⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(zp true [14,31,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 59 0 (by decide)),Z35,Z35⟩,⟨Z1102,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z2053,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R u70 Z289 70),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1353,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1591,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1850,(zp true [14,55,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2645,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),Z2645,Z2645⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 6 (by decide)),Z88,Z88⟩,⟨Z1166,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z2078,(zp true [35,38,55] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z331,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1398,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1613 93),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z930,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z930,Z930⟩,⟨Z1888,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨(R Z2679 u124 124),(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 34 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [11,19] [16] 1 0 (by decide)) u76 76),Z141,Z141⟩,⟨(R Z1198 u88 88),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z350,(zp true [25,26] [16] 0 0 (by decide)),Z350,Z350⟩,⟨(R u93 Z1506 93),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z761,(zp true [7,14,31] [] 0 0 (by decide)),Z761,Z761⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z983,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z983,Z983⟩,⟨(R u70 Z1973 70),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2742,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2742,Z2742⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1042,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),Z1042,Z1042⟩,⟨Z2025,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z2025,Z2025⟩,⟨Z2780,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [11,59] [16] 0 0 (by decide)) u76 76) u124 124),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1324,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z459,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨(R Z1541 u29 29),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 59 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u70 Z1127 70),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2057,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z2057,Z2057⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u70 Z296 70),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1383 u28 28),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1600 93),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,51,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z894,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z894,Z894⟩,⟨Z1862,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨Z2651,(R (R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2651,Z2651⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 62 4 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1185,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),Z1185,Z1185⟩,⟨Z2085,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2085,Z2085⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z335,(zp true [14,31] [16] 1 0 (by decide)),Z335,Z335⟩,⟨(R u92 Z1440 92),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk43.2.2.2.1.2.2⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1617,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),Z1617,Z1617⟩,⟨bk113.1.2.1.1.1,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z934,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),Z934,Z934⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),Z166,Z166⟩,⟨(R Z1276 u29 29),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2175,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z2175,Z2175⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R u93 Z1513 93) u94 94),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1755,(zp true [14,22,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 4 0 (by decide))⟩,⟨⟨Z988,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z988,Z988⟩,⟨Z1981,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨Z2752,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2752,Z2752⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 54 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u93 Z1070 93),(R (zp true [11,25,62] [] 0 0 (by decide)) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(zp true [26,41,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2784,(zp false [39,51,53] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1330 u28 28),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(R (R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z475,(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),Z475,Z475⟩,⟨Z1577,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1577,Z1577⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,37,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2063,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2063,Z2063⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z300,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z300,Z300⟩,⟨(R u92 Z1388 92),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1605,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1605,Z1605⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z906,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z906,Z906⟩,⟨Z1875,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1875,Z1875⟩,⟨Z2666,(R (R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u94 94),Z2666,Z2666⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,19] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1189,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),Z1189,Z1189⟩,⟨Z2094,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2094,Z2094⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z342,(zp true [19,22] [32] 0 1 (by decide)),Z342,Z342⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1628 16),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z959,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),Z959,Z959⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,31,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z179,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),Z179,Z179⟩,⟨(R u93 Z1287 93),(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z2179,Z2179⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u70 Z383 70),(zp true [26,62] [32] 0 1 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R u93 Z1517 93) u94 94),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1771,(zp true [14,25,37] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨Z999,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨(R u70 Z1987 70),(zp true [25,31,61] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2763,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩,(zb 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u92 Z1024 92),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2002,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z2002,Z2002⟩,⟨Z2772,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z189 u76 76),(R (zp true [11,38] [16] 1 0 (by decide)) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1307,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2201,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z429,(zp true [35,38] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1534,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1534,Z1534⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1779,(zp true [14,26,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 9 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1091,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1091,Z1091⟩,⟨Z2050,(zp true [26,61,62] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨(R u70 Z283 70),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u92 Z1347 92),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z505,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z505,Z505⟩,⟨Z1582,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1841,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1841,Z1841⟩,⟨Z2628,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 61 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1163,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z2069,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2069,Z2069⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z328,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z328,Z328⟩,⟨(R u92 Z1393 92),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R u16 Z566 16),(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1610 93),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z923,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z923,Z923⟩,⟨Z1885,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨(R Z2676 u124 124),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1194,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1194,Z1194⟩,⟨(R Z2101 u112 112),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨Z347,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z347,Z347⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z724,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,19,22] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.1,(zp false [17,30,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z971,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z971,Z971⟩,⟨(R Z1967 u6 6),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1031,(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨Z2020,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2020,Z2020⟩,⟨Z2777,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z193 u76 76),(R (R (zp true [11,47] [16] 1 0 (by decide)) u76 76) u112 112),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1315,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2205,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1538,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1784,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1104,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1104,Z1104⟩,⟨Z2054,(zp true [31,35,55] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u70 Z292 70),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1358 u94 94),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1592,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1853,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨Z2646,(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2646,Z2646⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 62 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1167,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z2079,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z332,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z332,Z332⟩,⟨Z1399,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z618,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R u93 Z1614 93),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z931,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z931,Z931⟩,⟨Z1889,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1889,Z1889⟩,⟨(R Z2680 u124 124),(R (R (zp false [23,33,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),Z161,Z161⟩,⟨(R Z1199 u88 88),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z351,(zp true [25,26] [32] 0 0 (by decide)),Z351,Z351⟩,⟨(R u93 Z1507 93),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z764,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z764,Z764⟩,⟨Z1731,(zp true [14,19,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z984,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),Z984,Z984⟩,⟨Z1975,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1975,Z1975⟩,⟨Z2748,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2748,Z2748⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [11,25,55] [] 0 0 (by decide)) u76 76),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2032,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z2032,Z2032⟩,⟨Z2781,(zp false [30,54,57] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [11,59] [16] 1 0 (by decide)) u76 76) u124 124),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1325,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z471,(zp true [41,61] [32] 0 1 (by decide)),Z471,Z471⟩,⟨(R Z1543 u29 29),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨bk45.2.1.2.2.2.1,(R (R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 59 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1128,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨Z2058,(zp true [31,38,55] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R Z1384 u28 28),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1601 93),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2456 u64 64),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z895,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z895,Z895⟩,⟨Z1864,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨Z2660,(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2660,Z2660⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1186,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z2087,(zp true [37,38,55] [] 0 0 (by decide)),Z2087,Z2087⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z336,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z336,Z336⟩,⟨(R u92 Z1441 92),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.2.2.1.1.1,(R (R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1618,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1618,Z1618⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z936,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z936,Z936⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [11,25] [16] 1 0 (by decide)) u76 76),Z167,Z167⟩,⟨(R u93 Z1281 93),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z2176,Z2176⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z362 16),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1756,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z989,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z989,Z989⟩,⟨(R u70 Z1982 70),(zp true [25,26,55] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2754,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1072,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1072,Z1072⟩,⟨Z2046,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2785,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2785,Z2785⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1335 92),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z478,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),Z478,Z478⟩,⟨Z1578,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk45.2.2.1.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk107.1.2.1.1.1,(zp true [14,37,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1148,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z2064,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2064,Z2064⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z310,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z310,Z310⟩,⟨(R u92 Z1389 92),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1606,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1606,Z1606⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z907,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z907,Z907⟩,⟨Z1876,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1876,Z1876⟩,⟨Z2667,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u88 88),Z2667,Z2667⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1190,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨(R Z2096 u112 112),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z343,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z343,Z343⟩,⟨(R (R u92 Z1461 92) u124 124),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z967,(R (zp true [11,19,55] [] 0 0 (by decide)) u76 76),Z967,Z967⟩,⟨Z1939,(zp true [22,31,38] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),Z180,Z180⟩,⟨(R u93 Z1292 93),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2195,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z2195,Z2195⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z386,(zp true [31,37] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R u93 Z1518 93),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1772,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z1005,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u112 112),Z1005,Z1005⟩,⟨(R u70 Z1988 70),(zp true [25,35,37] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2768,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩,(zb 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 48 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1025,(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),Z1025,Z1025⟩,⟨Z2006,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨Z2774,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2774,Z2774⟩⟩,⟨⟨Z190,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),Z190,Z190⟩,⟨Z1312,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2202,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1535,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1535,Z1535⟩,⟨(R u109 Z2328 109),(zp false [9,17,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,(zp true [14,31,35] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2575,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 55 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1095,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨Z2051,(zp true [31,35,37] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R u70 Z285 70),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u92 Z1348 92),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R (R Z506 u76 76) u78 78),(zp true [55,62] [32] 0 1 (by decide)),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1589,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1847,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1847,Z1847⟩,⟨Z2633,(R (R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2633,Z2633⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1164,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),Z1164,Z1164⟩,⟨Z2072,(zp true [35,37,55] [] 0 0 (by decide)),Z2072,Z2072⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z329,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z329,Z329⟩,⟨(R u92 Z1394 92),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z567,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u76 76) u124 124),Z567,Z567⟩,⟨(R u93 Z1611 93),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z924,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z924,Z924⟩,⟨Z1886,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1886,Z1886⟩,⟨Z2677,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),Z2677,Z2677⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1195 u88 88),(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z348,(zp true [22,55] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u93 Z1503 93),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,19,26] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z972,(R (zp true [11,21,25] [] 0 0 (by decide)) u76 76),Z972,Z972⟩,⟨(R Z1968 u6 6),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2731,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),Z2731,Z2731⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u92 Z1035 92),(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2021,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z2021,Z2021⟩,⟨Z2778,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z2778,Z2778⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1316,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2206,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1539,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1539,Z1539⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1113,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z2055,(zp true [31,37,38] [] 0 0 (by decide)),Z2055,Z2055⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1360,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1593 u29 29),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1856,(zp true [19,22,26] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2647,(R (R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2647,Z2647⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1168,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1168,Z1168⟩,⟨Z2081,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2081,Z2081⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z333,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨Z1404,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1615,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z932,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),Z932,Z932⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2681,Z2681⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),Z164,Z164⟩,⟨Z1254,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z352,(zp true [25,31] [16] 1 0 (by decide)),Z352,Z352⟩,⟨(R u93 Z1509 93),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z767,(zp true [7,14,55] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1742,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z985,(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),Z985,Z985⟩,⟨(R u70 Z1976 70),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2749,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2749,Z2749⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1065,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u124 124),Z1065,Z1065⟩,⟨Z2038,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨Z2782,(zp false [33,51,57] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [11,59] [32] 0 0 (by decide)) u76 76) u124 124),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1326,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1326,Z1326⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z472,(zp true [41,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R Z1544 u29 29),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,37,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 59 5 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u70 Z1131 70),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u112 112),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2060,(zp true [31,38,62] [] 0 0 (by decide)),Z2060,Z2060⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R Z1385 u28 28),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1602 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z904,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z904,Z904⟩,⟨Z1867,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1867,Z1867⟩,⟨Z2661,(R (R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2661,Z2661⟩,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1187,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z2088,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2088,Z2088⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z340,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z340,Z340⟩,⟨(R u92 Z1444 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1623,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1623,Z1623⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z941,(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),Z941,Z941⟩,⟨bk109.1.1.2.1.2,(zp true [22,26,31] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [11,25] [32] 0 1 (by decide)) u76 76),Z173,Z173⟩,⟨Z1283,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u76 76) u124 124),Z1283,Z1283⟩,⟨Z2177,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2177,Z2177⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [25,61] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R Z775 u80 80),(zp true [7,25,26] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1768,(zp true [14,22,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 8 0 (by decide))⟩,⟨⟨Z992,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨(R u70 Z1984 70),(zp true [25,26,62] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2756,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2756,Z2756⟩,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 55 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u93 Z1076 93),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2047,Z2047⟩,⟨Z2786,(zp false [51,53,57] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1336 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨Z484,(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),Z484,Z484⟩,⟨Z1579,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk109.2.1.2.2.1,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1837,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 61 1 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1159,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z2065,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z2065,Z2065⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z320,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),Z320,Z320⟩,⟨(R u92 Z1390 92),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2241 107),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1607,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1607,Z1607⟩,⟨(R u49 Z2505 49),(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z908,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z908,Z908⟩,⟨Z1879,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1879,Z1879⟩,⟨Z2670,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),Z2670,Z2670⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [11,13] [16] 0 0 (by decide)) u76 76) u78 78),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1191,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),Z1191,Z1191⟩,⟨(R Z2097 u112 112),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z344,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z344,Z344⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z674 16),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u92 Z1658 92),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2521 113),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨Z968,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u124 124),Z968,Z968⟩,⟨Z1943,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.2,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z183,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),Z183,Z183⟩,⟨(R u93 Z1293 93),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z2197,Z2197⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R u70 Z392 70),(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1530,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1530,Z1530⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u16 Z780 16),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1774,(zp true [14,25,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u70 Z1989 70),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2769,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩,(zb 47 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
