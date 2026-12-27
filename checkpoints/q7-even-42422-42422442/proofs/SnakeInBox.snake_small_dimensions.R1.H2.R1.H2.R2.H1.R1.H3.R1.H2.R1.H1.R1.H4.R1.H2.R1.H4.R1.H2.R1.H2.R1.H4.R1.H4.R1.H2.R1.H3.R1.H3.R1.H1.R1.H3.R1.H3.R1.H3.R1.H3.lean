import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s41091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 855781789896474674) (lf 57349)) (node (lf 532509) (lf 100066497396790) (lf 532509) (lf 532509)) (node (lf 4362575929) (lf 1144026467081896012) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 7674692286165279014920) (lf 942181) (lf 942181))) (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 8781713131959281877052) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 711652306021744664) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906121) (lf 950362884595482632) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 9445669791436188024844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 3457357) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834773) (lf 1116985074618007580) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 1004406082137194534) (lf 5436465229) (lf 5436465229)) (node (lf 8657952849) (lf 7674692292762348781588) (lf 8657952849) (lf 8657952849))) (node (node (lf 117110136316053) (lf 89619861569552) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 9150341752166807830558) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1153049062116687976) (lf 1630359) (lf 1630359)) (node (lf 9372063017957968363702) (lf 9003074047650059616292) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1204363) (lf 9445881518900173848766) (lf 9003056040948131495986) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 138551552344128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 927840484519837748) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 8781695088973470040072) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111941) (lf 3227943) (lf 8781695128555888640080) (lf 110512261111941)) (node (lf 130303739125901) (lf 6715326495137909162008) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 950357387305697292) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8560054940210190172174) (lf 7449976939) (lf 7449976939))) (node (node (lf 927820697673220230) (lf 3440993) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 113254932529180) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912858316945) (lf 1098994318964588586) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 6936723459416915230756) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 89620801110044) (lf 12282159251) (lf 12282159251)) (node (lf 12819259563) (lf 918821190502973470) (lf 12819259563) (lf 12819259563)) (node (lf 16711885001) (lf 8559919828922833928200) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 7010609516003201613862) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630814725) (lf 8658067521) (lf 1153029265336860728) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 79167924437008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 9150512902146787754038) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 9445399575458545303564) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3162419) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 9150395792063801491480) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 950362884998135822) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 9445615749340171108366) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79724190736521) (lf 3342701) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 954863182198259740) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 134154579509304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 7674647265562168016932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118757524684936) (lf 112161125400604) (lf 118757524684936) (lf 118757524684936)) (node (lf 68723839311901) (lf 819747495453573160) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826971) (lf 8707529810309797806088) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8781695105466144456742) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8707718990081450033212) (lf 4765048839)) (node (lf 31338833174537) (lf 79169132544016) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1144030862041055296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1044912086343680012) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797112474236461060) (lf 3375425) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11289920813158069854242) (lf 900806791724777500) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 12322920480632667160590) (lf 1004400584444756004) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 9002749779680795328532) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 954875276826345500) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 950367286265937982) (lf 974919) (lf 974919)) (node (lf 9150688575524852891828) (lf 8707709969688055742500) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014031999119) (lf 92369916002344) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956079) (lf 11543248942) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 9445480638052814864392) (lf 8389369933) (lf 8389369933)) (node (lf 141304224768245) (lf 7010609518202224869418) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 155655) (lf 14093889002893308969022) (lf 1098976173398360114) (lf 155655)) (node (lf 303139) (lf 1144021519950659638) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 1144014369366392878) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 9002857859474782650376) (lf 942147) (lf 942147))) (node (node (lf 79791760605869320014209030) (lf 3178773) (lf 9445831947411052724284) (lf 79791760605869320014209030)) (node (lf 1342130966160039970) (lf 810731499300290584) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 8560262138234951729288) (lf 1044951121154342920) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 9445831921022773657612) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 3490127) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987412501) (lf 100067101294620) (lf 64324987412501) (lf 64324987412501)) (node (lf 663631) (lf 1062965521677123622) (lf 663631) (lf 663631)) (node (lf 8657903697) (lf 9445579723841686962196) (lf 8657903697) (lf 8657903697))) (node (node (lf 954862087250813074) (lf 878288798419763216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94298575369917379513745432) (lf 918828892587393054) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729173) (lf 1153051261945249900) (lf 729173) (lf 729173)) (node (lf 70926621024313) (lf 9445831934216913190948) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1597587) (lf 8658083965) (lf 9445831941913494585394) (lf 1597587)) (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 9150485879449511854132) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 9445795890026731372552) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3424553) (lf 9003074071839315427408) (lf 110512261243017)) (node (lf 12684992653) (lf 6641584554839210524696) (lf 12684992653) (lf 12684992653)) (node (lf 51132458639373) (lf 950367282910494732) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 9002812826777043746830) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 139646432821276) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912791199888) (lf 1098994319501459506) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007157) (lf 8781397866791225835556) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 10939121692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845889707) (lf 1134993975837982750) (lf 16845889707) (lf 16845889707)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 8707709970787567370278) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221568645) (lf 1056833) (lf 1098992666072973368) (lf 13221568645)) (node (lf 100616656707719) (lf 900799095143366672) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 1117002666804314176) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 9002749775282748817420) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3424567) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 918817891968090136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 950350790772703252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 9445669792535699652622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059465) (lf 3441009) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 112155286831132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1004407183125233724) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 9002812838871671652388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 116559171977244) (lf 1302683) (lf 1302683)) (node (lf 11658900736126696718364) (lf 918826688061112360) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 2056395) (lf 6936714436824497684488) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 9445804913718660546598) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 8560172059089269456956) (lf 13355786375)) (node (lf 57728185999397) (lf 7379517363785671557136) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 7600977402648716738632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 7010609501709550452748) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 1116979577059786780) (lf 12148170899) (lf 12148170899)) (node (lf 114912858267791) (lf 1004407181514620964) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 801722101290909716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558569) (lf 1117005965339246620) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 1153044112905076798) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 8560145024297365651492) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552427150) (lf 13087637568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672799) (lf 954862088592457780) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353237) (lf 9445498652451324379144) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 8781496949281563050026) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 8707709977384637136946) (lf 1138821)) (node (lf 1351843) (lf 112163272884288) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 116553870213166) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3178789) (lf 9445831948510564352062) (lf 110510650499207)) (node (lf 11611234443) (lf 918817891967795224) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1071972718918615048) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 6936714440123032567822) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87420906365067) (lf 3473749) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 136350985551900) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 950362886877184042) (lf 5436448841) (lf 5436448841)) (node (lf 1657395038999380048) (lf 9445669795834234535956) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 1237015) (lf 107212584484888) (lf 1237015) (lf 1237015)) (node (lf 94300641436780481642561560) (lf 1144001175226794014) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 729161) (lf 1153055659991761012) (lf 729161) (lf 729161)) (node (lf 113643749955258445145505848) (lf 9002812839971183280166) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1409359877) (lf 8658083961) (lf 1044938474622779448) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1144052856904466556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 900819985864589366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 6124958620587021942796) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3260715) (lf 9445831958406169002064) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 7822176175558769311768) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1062965519932293132) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1098956382189060110) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 3178857) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 918833285130780700) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 122608297689144) (lf 1745107) (lf 1745107)) (node (lf 66528306044981) (lf 765702100364902436) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31337759285257) (lf 100060054863900) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065187498) (lf 918828893258481704) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007691) (lf 7231763262812585050120) (lf 1007691) (lf 1007691)) (node (lf 8389615723) (lf 8781505954281794551846) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074183301) (lf 17249059068) (lf 1099005860212703288) (lf 11074183301)) (node (lf 1035927981128999074) (lf 1116971880478375952) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874309) (lf 1117004865827602496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9445480640251838119948) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11544101008) (lf 1134990677303099416) (lf 11544101008) (lf 11544101008)) (node (lf 8707854107422429315212) (lf 1044951121959649300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 8781713106670514438158) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026940557) (lf 3178869) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 138546787123228) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 1044951124644003900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205941) (lf 936838887815708708) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 4093878293) (lf 138549404860444) (lf 4093878293) (lf 4093878293)) (node (lf 16980091061) (lf 1134999473396121640) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8781388844198808289288) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 846770192461004842) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3293449) (lf 8707800054874742849596) (lf 11208417415)) (node (lf 11342766245) (lf 927820693310537744) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035269) (lf 950340894362599432) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 8707709956493916209164) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3260741) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 92362064068636) (lf 16308920467) (lf 16308920467)) (node (lf 131405532684431) (lf 1062972118612672548) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654017663182) (lf 9445534687845413175316) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136297) (lf 1144030862041055260) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1044951125986181200) (lf 1777815) (lf 1777815)) (node (lf 17114800375) (lf 8560226089090658467876) (lf 17114800375) (lf 17114800375))) (node (node (lf 253981) (lf 13086752814) (lf 253981) (lf 253981)) (node (lf 12819292319) (lf 918834391085056054) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 936823494652919816) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 8707800044979138199594) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 140204310388927) (lf 9002866889763781591090) (lf 1138823)) (node (lf 1351717) (lf 116561319460928) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1117004865827602478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8781587002582412951560) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3309861) (lf 9445777908613570691140) (lf 84122371432581)) (node (lf 12684992683) (lf 1134990677302804504) (lf 12684992683) (lf 12684992683)) (node (lf 15772278987) (lf 950340894631034892) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 6936723447322287325198) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3490135) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299813) (lf 100059182383132) (lf 64325524299813) (lf 64325524299813)) (node (lf 663625) (lf 1044951123436044330) (lf 663625) (lf 663625)) (node (lf 8255348851) (lf 9445804903823055896596) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671562903) (lf 107212584779800) (lf 10671562903) (lf 10671562903)) (node (lf 16845889725) (lf 819741997895434270) (lf 16845889725) (lf 16845889725)) (node (lf 8120901657) (lf 6272523563778688778248) (lf 8120901657) (lf 8120901657)) (node (lf 141303956300009) (lf 1062940778772758566) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483134469) (lf 8658067577) (lf 1153024867290284088) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9150269686876188377104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1116992771199598646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8559928838321111941132) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3440943) (lf 9445804952201567518828) (lf 1006739467)) (node (lf 61026049810471) (lf 918817891967942680) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1153044109549633548) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8781496933888400261134) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3342697) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098977826827436180) (lf 1135006070465789980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 127558314950712) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389300) (lf 801730897383931940) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 84122707067016) (lf 4496818204) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004372394033306) (lf 1144006672784932904) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056413) (lf 8781289765007005958152) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 8781587019075087368230) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1153051255569743928) (lf 1105927)) (node (lf 1384489) (lf 9150296708473952649232) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 1135020364117164096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 801717703244398604) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3309885) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1376400) (lf 86864505847836) (lf 1376400) (lf 1376400)) (node (lf 12322920481182758551622) (lf 950350791846445092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298226494919463764140) (lf 738671706507608084) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 954873077803057180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 1071979319478042684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1098968476816965668) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 89620801241118) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 9150539916047970631720) (lf 35738356211759) (lf 35738356211759)) (node (lf 761885) (lf 7010510420318724866056) (lf 761885) (lf 761885)) (node (lf 114852675792889672658419772) (lf 1062942977796014122) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40134925950981) (lf 3244301) (lf 8707908141265799938108) (lf 40134925950981)) (node (lf 128104447402121) (lf 1143993478645547024) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1004393985495842824) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 9445615748240659480588) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828891447050372) (lf 3457353) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 900812289282998300) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 1099000915631702052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657952877) (lf 1062930883168108564) (lf 8657952877) (lf 8657952877))) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023605) (lf 756691601904173086) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 1153037517043269712) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 532511) (lf 139651063988270) (lf 532511) (lf 532511)) (node (lf 139650796011678) (lf 136350985551936) (lf 139650796011678) (lf 139650796011678)) (node (lf 1056849) (lf 1098953083654176776) (lf 1056849) (lf 1056849)) (node (lf 9445872513900345000124) (lf 9445795908718429044778) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 90117) (lf 14093889002893577470062) (lf 936846584397103154) (lf 90117)) (node (lf 204817) (lf 107214598045750) (lf 204817) (lf 204817)) (node (lf 70922862567481) (lf 98960341893166) (lf 70922862567481) (lf 70922862567481)) (node (lf 827459) (lf 8560136001704948105224) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 9003074060844199149628) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 756688302966538264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 1004406080123928584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 9445777877827245113356) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863553039) (lf 3359055) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299827) (lf 1134999473395925020) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465229) (lf 1004407181648838694) (lf 5436465229) (lf 5436465229)) (node (lf 8657936489) (lf 8560136008302017871892) (lf 8657936489) (lf 8657936489))) (node (node (lf 117110136283269) (lf 79169333723152) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 9371702681051725103134) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 1153049062921994344) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 9445795905419894161444) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 9445777898717966041138) (lf 1335435)) (node (lf 10773348927598900822020) (lf 139648916504640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 954862082686713908) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 9003056017858387312648) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3260711) (lf 9003056057440805912656) (lf 92919001391241)) (node (lf 12684992677) (lf 711652308303462424) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 116007872430092) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 8781415869095107444750) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764490) (lf 3473761) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702859460787) (lf 116553870065692) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 1153037514493132842) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 7010510435711887654948) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 107212987154460) (lf 10671546503) (lf 10671546503)) (node (lf 12819259547) (lf 927828389891932190) (lf 12819259547) (lf 12819259547)) (node (lf 14564270233) (lf 8707493781512778776584) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 7231970444888118886438) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9463472261) (lf 1056889) (lf 1044949469739221048) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 810727101253779472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 918844280247222336) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 6567779557548658819084) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3195187) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 819738699360550936) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960629957) (lf 1004417075643023374) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 8560226076996030562318) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 1116992771199516700) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 140751649374264) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641320629) (lf 8560090981101837107236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118757524668552) (lf 112163272884252) (lf 118757524668552) (lf 118757524668552)) (node (lf 68723570810909) (lf 9150404808059149271080) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 9003056034351061729318) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8781505966376422457404) (lf 9597689991)) (node (lf 57728185999399) (lf 1143993478645399568) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1135043453861691456) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1071933684510556172) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 3408193) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 918821190502694940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967755) (lf 116009483042852) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 9445471637450629873684) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1117004865827602460) (lf 31339772813353) (lf 31339772813353)) (node (lf 581655) (lf 950373883335802942) (lf 581655) (lf 581655)) (node (lf 9298262528114529304756) (lf 8781496945983028166692) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999886538786652302) (lf 107213658521640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956063) (lf 112161729380398) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 6936741458422261956616) (lf 6241755165) (lf 6241755165)) (node (lf 141304224768237) (lf 7674692304856976687146) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 155659) (lf 14093884496544902529086) (lf 1153019369732112434) (lf 155659)) (node (lf 319523) (lf 109962102112320) (lf 319523) (lf 319523)) (node (lf 565315) (lf 109955995140142) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9445579717244617195528) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209028) (lf 3195157) (lf 9002947961154144174142) (lf 79791760605869320014209028)) (node (lf 10994736874783047434250) (lf 819738698689249304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443769480) (lf 1044957718224109576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 7674512145478718750734) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370651179753903570950) (lf 3539279) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286629) (lf 11543248924) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465169) (lf 1071972720931880998) (lf 5436465169) (lf 5436465169)) (node (lf 13577380159482921549904) (lf 9445588731040941719572) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 7822230218758660702340) (lf 89619861864464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94300641436780481776877608) (lf 819741997224280094) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 5973385289) (lf 1153052360651571310) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 6936741474914936373286) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 7158066364012550996100) (lf 8658083965) (lf 855787287454646328) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 7600977391653600460852) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 9445804897225986129928) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3162411) (lf 9445795929609149972560) (lf 6198790635083801870468)) (node (lf 15906349229) (lf 6715371531134182948888) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 950373879980359692) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 846754799298215950) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 819754091852234780) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912791167120) (lf 1099000916571226162) (lf 114912791167120) (lf 114912791167120)) (node (lf 68727329415253) (lf 9002758795676143108132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 13086605340) (lf 1253401) (lf 1253401)) (node (lf 12013887643) (lf 1144001175226941470) (lf 12013887643) (lf 12013887643)) (node (lf 1007709) (lf 6124958618387998687240) (lf 1007709) (lf 1007709)) (node (lf 1153058410315186392) (lf 8781496947082539794470) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10000375941) (lf 141304359002361) (lf 1153035862406725688) (lf 10000375941)) (node (lf 127005875314855) (lf 918813493921284112) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 1135017065582231616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9445471633052583362572) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3522871) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 927825091357048856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 950352989795991572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 8707908115977032499214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 113254932676636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 950367286131720252) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 9445534696641506197540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 116561319460892) (lf 1269907) (lf 1269907)) (node (lf 1423205656064065564) (lf 927833887450071080) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1663131) (lf 7010501413119470108680) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 9445831935316424818726) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 3211529) (lf 8707746011679214305340) (lf 10134610055)) (node (lf 57727112224777) (lf 7527091316375616405520) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 9372081032898448162936) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 7231970430594467725324) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3178821) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 1134993975837704220) (lf 16308936883) (lf 16308936883)) (node (lf 131405666967695) (lf 950373881590972452) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 6936777493816350752788) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 1135020364117164060) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 950373883738456132) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 9002866882067200196644) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 112161730093132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 1116991675178090548) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 7674647250169005228040) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 9445579735936314867754) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 141304358953151) (lf 8781496953679609561138) (lf 1204357)) (node (lf 1368227) (lf 113260637044800) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 136347495432238) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8781532959386884407304) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325703) (lf 3195173) (lf 8707800059272789360708) (lf 92919001325703)) (node (lf 15772000427) (lf 927825091356753944) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 1098994316682887176) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 8560027918612425900046) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 138550008840220) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 950363986388828202) (lf 663629) (lf 663629)) (node (lf 1657395038999347280) (lf 9003056024455457079316) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 3691192343) (lf 107212584632344) (lf 3691192343) (lf 3691192343)) (node (lf 12819341491) (lf 6715425577628246376478) (lf 12819341491) (lf 12819341491)) (node (lf 991321) (lf 5239505895649074839560) (lf 991321) (lf 991321)) (node (lf 113643749955257345633878072) (lf 846767993437749286) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 2483101701) (lf 1056895) (lf 1062952873400696888) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 684626310076760080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 918834384642506806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 6272532573176966791180) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3309867) (lf 9445795942803289505896) (lf 7379454317793767399558)) (node (lf 8707709974640019669132) (lf 9150341748868272947224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1071972719187050508) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 7674692289463813898254) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 3211625) (lf 44531361898505) (lf 44531361898505)) (node (lf 846776247694688404) (lf 927840484519739420) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 116012436029496) (lf 1728707) (lf 1728707)) (node (lf 66528305913909) (lf 6936741473815424745508) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3825410057) (lf 107214597963804) (lf 3825410057) (lf 3825410057)) (node (lf 1126004373065187482) (lf 819747494782418984) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (node (lf 8523833459) (lf 9445615762534310641702) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221666949) (lf 17249059064) (lf 1153049056546455608) (lf 13221666949)) (node (lf 1035920284480454790) (lf 1134986279256293392) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 1135019264605519936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 765688906225369100) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3178813) (lf 1155085) (lf 1155085)) (node (lf 1409192) (lf 1143997876692058136) (lf 1409192) (lf 1409192)) (node (lf 8707854109071898083468) (lf 1062965520469164052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 9445795893325266255886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026940553) (lf 3195253) (lf 14026940553) (lf 14026940553)) (node (lf 135801968418983) (lf 139646432968732) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 1062965523153518652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 1044925280483213348) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 4093878285) (lf 138551552344092) (lf 4093878285) (lf 4093878285)) (node (lf 16980091053) (lf 1144006672785080360) (lf 16980091053) (lf 16980091053)) (node (lf 761941) (lf 9445471630853560107016) (lf 761941) (lf 761941)) (node (lf 68727329235005) (lf 882798990016839722) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 8781587031169715273788) (lf 13356032135)) (node (lf 128104447402149) (lf 954842291477413904) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 950349690455752712) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 9445579719443640451084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 3293509) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 810740295393411100) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297862) (lf 1071972720797663268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017630414) (lf 846758097833099284) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 1135043453861691420) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 1062965524495695952) (lf 1728711) (lf 1728711)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579601) (lf 112163272884270) (lf 2080579601) (lf 2080579601)) (node (lf 17114325175) (lf 109962706092096) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 1044909887320424456) (lf 1826975) (lf 1826975)) (node (lf 139104664527037) (lf 9002947950159027896362) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 9002893911361545863218) (lf 1204359)) (node (lf 10773132748219717271556) (lf 136350381572160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943859833552900) (lf 819754092523339828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 9002947931467330224136) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3326245) (lf 9445795923012080205892) (lf 110510650499205)) (node (lf 11611234445) (lf 1143997876691763224) (lf 11611234445) (lf 11611234445)) (node (lf 13893197963) (lf 950349690724188172) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129196200) (lf 8560036925811680657422) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113810124955787) (lf 3318163) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299797) (lf 4295344156) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436416017) (lf 1062965521945559082) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 9445831925420820168724) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 918841536568459288) (lf 10268893319) (lf 10268893319)) (node (lf 12685041835) (lf 9150404802561591132190) (lf 12685041835) (lf 12685041835)) (node (lf 14564368585) (lf 630578718380752904) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 1071947978161717286) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630618117) (lf 8658067577) (lf 1062953972912341048) (lf 4630618117)) (node (lf 1368103) (lf 711647907975233552) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135007169977516086) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3457327) (lf 9445831973799331790956) (lf 2885787659)) (node (lf 34637770743823) (lf 6715425574329711493144) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724033677) (lf 1004392886386851854) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 9445579720543152078862) (lf 8389501035) (lf 8389501035))) (node (node (lf 5435957261) (lf 3178861) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1144013269854748700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 129756532932664) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 6936777502612443775012) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 972861642219094152) (lf 13086752796) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 810740296198815784) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 9445372551661757775880) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 9002947947960004640806) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 1153052355081388088) (lf 1006706695)) (node (lf 31338833174565) (lf 756683906530738192) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 1144027563506122816) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 9002812825677532119052) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797105876965343236) (lf 3162431) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11544101008) (lf 810734797835190300) (lf 11544101008) (lf 11544101008)) (node (lf 12322785372643846045710) (lf 1004393987374891044) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1135037413527748780) (lf 6936714443421567451156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1117002666804314140) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 1098994320172548156) (lf 729159) (lf 729159)) (node (lf 9298276040563618513108) (lf 1153011673150717988) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 4228112399) (lf 810737553727979550) (lf 4228112399) (lf 4228112399)) (node (lf 35738356211743) (lf 9298275998224501112872) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 1071950177184972842) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40133852274697) (lf 3260685) (lf 8781695117560772362300) (lf 40133852274697)) (node (lf 11342749833) (lf 7527172381168909221904) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 8560226075896518934540) (lf 8121032777) (lf 8121032777))) (node (node (lf 918828891648401540) (lf 3490121) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 918826688060915740) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 1153044111160246308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976913) (lf 1098959680723943444) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638497305) (lf 6715371534432717832222) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 1153044114113036368) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 8781695104366632828964) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946361873) (lf 819754099167117364) (lf 1946361873) (lf 1946361873)) (node (lf 35738356260921) (lf 139649520484416) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585337443753328720) (lf 1152996279987929096) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 9445872513899808129212) (lf 9445804915917683802154) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 14093889002893577470014) (lf 1062947375842525234) (lf 155653)) (node (lf 532505) (lf 918841538581725238) (lf 532505) (lf 532505)) (node (lf 8657575997) (lf 100059853537326) (lf 8657575997) (lf 8657575997)) (node (lf 876647) (lf 8707709954294892953608) (lf 876647) (lf 876647))) (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 9445795918614033694780) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 94568200765464) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 950373879711924232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 9445795892225754628108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863536651) (lf 3408207) (lf 43433863536651) (lf 43433863536651)) (node (lf 29140480991253) (lf 1144006672784883740) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 950373881725190182) (lf 5436465225) (lf 5436465225)) (node (lf 7315726417) (lf 8707709960891962720276) (lf 7315726417) (lf 7315726417))) (node (node (lf 810731505810817156) (lf 107212047613968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524816023577) (lf 94568603566110) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 1099008065611399276) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122617) (lf 9003083054849314373668) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1597579) (lf 2105473) (lf 9003074055346641010738) (lf 1597579)) (node (lf 99517413531813) (lf 139651063988288) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 1116991671687970868) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 9445777875628221857800) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3309863) (lf 9445777915210640457808) (lf 110511187435657)) (node (lf 11611185293) (lf 7526983234382605828120) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 122604942196748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 9445498655749859262478) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394321764486) (lf 3490145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 136347495284764) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 116010422566962) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 7674593222366639472676) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 92369915805724) (lf 12282224791) (lf 12282224791)) (node (lf 16845889715) (lf 954849988058808350) (lf 16845889715) (lf 16845889715)) (node (lf 16711884953) (lf 8781280757807751200776) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315284712) (lf 7674692302657953431590) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000343173) (lf 8658034753) (lf 1062963868517138488) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 819734300642738192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 927851479636181056) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 738667308461096972) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3227955) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 9150404799263056248856) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1153044109683851278) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 8707800029585975410702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 3375473) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 1135007169977434140) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 140752454680632) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 8707664933691781955620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579283) (lf 113260637044764) (lf 10671579283) (lf 10671579283)) (node (lf 1423172670715232284) (lf 9371765736944066543656) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 2056403) (lf 6567779555349635563528) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 9445777892120896274470) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 9445588753031174275132) (lf 10134560903)) (node (lf 57727112241161) (lf 810727102059282448) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1144050653250650176) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1098955282677432332) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 3506497) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405043) (lf 927828389891653660) (lf 12282405043) (lf 12282405043)) (node (lf 114912858300559) (lf 122606552809508) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 747678905762365460) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 1135019264605519900) (lf 31339772813337) (lf 31339772813337)) (node (lf 974871) (lf 1062972120357503038) (lf 974871) (lf 974871)) (node (lf 9298276040562678857908) (lf 9002857874867945439268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552459926) (lf 1144021519011135528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638307647519) (lf 98967589748788) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369885) (lf 7231889363602151653384) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 8560136020396645777450) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985967) (lf 7674692309255023198258) (lf 77978150488493595035746308)) (node (lf 352291) (lf 109964249595968) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 112155286831150) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7674701293364533772296) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3227925) (lf 9445669818923978719294) (lf 84122371432583)) (node (lf 1342130965958639626) (lf 83567178907672) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443753096) (lf 1062965519663857672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 6567779558648170446862) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 112161729380380) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465169) (lf 950357389318963242) (lf 5436465169) (lf 5436465169)) (node (lf 1657395038999380072) (lf 8560226080294565445652) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 954862087049461892) (lf 107212047908880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94300641436780481776877592) (lf 86865713938462) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8120901717) (lf 1153052361456877678) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 9445498668943998795814) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1089541) (lf 70927023841345) (lf 882808885621522488) (lf 1089541)) (node (lf 125906229469349) (lf 1144026468625399884) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311429) (lf 9298077846437966217268) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 9445831918823750402056) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 9003083079038570184784) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 756688304577249304) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947140) (lf 1044951121422778380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 936826793187803150) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 3195235) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460773) (lf 98960341893148) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912656949392) (lf 1153044112099770418) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727597867093) (lf 9445480653445977653284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677893641) (lf 98966985670684) (lf 1677893641) (lf 1677893641)) (node (lf 16845791403) (lf 9150485867354883948574) (lf 16845791403) (lf 16845791403)) (node (lf 680011) (lf 6272532570977943535624) (lf 680011) (lf 680011)) (node (lf 1153058410180968664) (lf 9445579733737291612198) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11074117765) (lf 141304291885304) (lf 1062977062656868408) (lf 11074117765)) (node (lf 127005875298439) (lf 927820693310242832) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 927853678659469376) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 6936723446222775697420) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3178809) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 954846689523925016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 950362885400789012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 8781695092272004923406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 116553870213148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 950373883201585212) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028021) (lf 846766893926121508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 136350381572124) (lf 1269899) (lf 1269899)) (node (lf 11658900736126696718364) (lf 954855485616947240) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 2056347) (lf 7674584199774221926408) (lf 2056347) (lf 2056347)) (node (lf 70926889558077) (lf 801734195918815274) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208351879) (lf 3227913) (lf 9445615774628938547260) (lf 11208351879)) (node (lf 57728185999369) (lf 900799095143661584) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 950336496316022792) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7674692288364302270476) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 3195205) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 1144001175226662940) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 1044951123033391140) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017663206) (lf 7674647256766074994708) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004465157) (lf 3416479) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023607) (lf 1144027563506122780) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 1062965523690389572) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 9445588739837034741796) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080612377) (lf 107214597963822) (lf 2080612377) (lf 2080612377)) (node (lf 11732696719620923899934) (lf 1135006073687605300) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 138553297895628) (lf 9002812823478508863496) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224653533) (lf 9445615764733333897258) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 9002857882564526833714) (lf 1335429)) (node (lf 1400995) (lf 113262784528448) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 138546787123246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3227941) (lf 9002947964452679057476) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 954846689523630104) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 1153037512211431432) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425576) (lf 8781388847497343172622) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87420906365063) (lf 3408215) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 139649520484380) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 950367284923760682) (lf 5436448785) (lf 5436448785)) (node (lf 1657395038865129552) (lf 9445777882225291624468) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 3691241495) (lf 878301993096364056) (lf 3691241495) (lf 3691241495)) (node (lf 12819341483) (lf 810734798640676894) (lf 12819341483) (lf 12819341483)) (node (lf 729113) (lf 6051162634893771505672) (lf 729113) (lf 729113)) (node (lf 141303956300021) (lf 936839987327336486) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 4630585349) (lf 8658083905) (lf 1071960072789655608) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 5829855753602429288464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 927841584031465526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 639588116658765836) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3326251) (lf 9445804950002544263272) (lf 7379454317793767399556)) (node (lf 34637770743847) (lf 94568201060376) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 1071979316256817164) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 8560136005003482988558) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957263) (lf 3260777) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675319574692) (lf 954862082686615580) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990867) (lf 127550328823864) (lf 1990867) (lf 1990867)) (node (lf 68727329300565) (lf 9002776810074652622884) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84122774184073) (lf 4295254044) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004373065121946) (lf 92363272077352) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810643) (lf 8559928836122088685576) (lf 1810643) (lf 1810643)) (node (lf 8523833451) (lf 8560226090190170095654) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221798021) (lf 17249042680) (lf 1071986461069115448) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1143993478645252112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 954876376337989696) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 6936741460621285212172) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3244349) (lf 42333143965709) (lf 42333143965709)) (node (lf 11544101008) (lf 756691601501437980) (lf 11544101008) (lf 11544101008)) (node (lf 1695823) (lf 1071972719723921428) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 9445804900524521013262) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936828446616682632) (lf 3228021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642742935) (lf 918844280247222300) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 1062972120223285308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1062939679261130788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6241361933) (lf 139648916504604) (lf 6241361933) (lf 6241361933)) (node (lf 138551150149804) (lf 9150485872852442087464) (lf 138551150149804) (lf 138551150149804)) (node (lf 761933) (lf 747672308692598792) (lf 761933) (lf 761933)) (node (lf 68726792364093) (lf 936842186350592042) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 9002947960054632546364) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 1116971880478670864) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906181) (lf 1004392885984198664) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 9445588726642895208460) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 819747494782369820) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 1071979317867429924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 936830091722686484) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 1144050653250650140) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 1071972723750453328) (lf 2023635) (lf 2023635)) (node (lf 16712130743) (lf 9002947946860493013028) (lf 16712130743) (lf 16712130743))) (node (node (lf 253977) (lf 138549404860462) (lf 253977) (lf 253977)) (node (lf 17114325151) (lf 112161729380416) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 1062924286098341896) (lf 1056861) (lf 1056861)) (node (lf 9445872513900345131228) (lf 9445669807928862441514) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 9002947954557074407474) (lf 1335431)) (node (lf 10773348927599102173218) (lf 136352529055808) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111747322053) (lf 9150404814656219037748) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 9445669789237164769288) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3162407) (lf 9445804930211334963268) (lf 92919001325701)) (node (lf 15906218155) (lf 6198817661073102192664) (lf 15906218155) (lf 15906218155)) (node (lf 15772246155) (lf 950350790235832332) (lf 15772246155) (lf 15772246155)) (node (lf 1117020815994978472) (lf 6936741461720796839950) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113810124955783) (lf 3375457) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 109955994992668) (lf 64324987297813) (lf 64324987297813)) (node (lf 663569) (lf 1071972721200316458) (lf 663569) (lf 663569)) (node (lf 16577896691) (lf 6567788577942053109796) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 12282175639) (lf 12282175639)) (node (lf 12685041819) (lf 9371765731446508404766) (lf 12685041819) (lf 12685041819)) (node (lf 16711885013) (lf 6936606350433440595976) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 1098969576328593446) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 2483200005) (lf 1056893) (lf 1098982770468175928) (lf 2483200005)) (node (lf 30239724216359) (lf 756683904920027152) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 1144014369366474806) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 8781289767206029213708) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3506479) (lf 9445831974898843418734) (lf 2885804043)) (node (lf 61027123585067) (lf 810731500105793560) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960662733) (lf 1004393985898496014) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 9445588727742406836238) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957257) (lf 3244397) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675319459988) (lf 100059853537308) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 129757338239032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187076642734132) (lf 7010564478907416199204) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118757524684948) (lf 109962102112284) (lf 118757524684948) (lf 118757524684948)) (node (lf 35738221977629) (lf 7379508369780556333096) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827019) (lf 6936642379230459625480) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 9445669805729839185958) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1153055653616320568) (lf 2617319431)) (node (lf 22542605918217) (lf 94567664189456) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 1117009263874179136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 9445534683447366664204) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461066) (lf 3277119) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1466419) (lf 819741997224149020) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 950352990869733412) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1144024264971190300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 1153037515701092412) (lf 974937) (lf 974937)) (node (lf 9298276040563618513076) (lf 7674692301558441803812) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 87421577519247) (lf 89620801388574) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956087) (lf 98967589650478) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 1098971775351849002) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926016521) (lf 3293453) (lf 9003056046445689634876) (lf 40134926016521)) (node (lf 15637749925) (lf 7600959357463881646096) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013001) (lf 1004400582565707784) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032745) (lf 8707800028486463782924) (lf 8121032745) (lf 8121032745))) (node (node (lf 1171471) (lf 3375437) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 927833887449874460) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 950352991003951142) (lf 1712209) (lf 1712209)) (node (lf 8657952873) (lf 1153002877057695764) (lf 8657952873) (lf 8657952873))) (node (node (lf 99516071190661) (lf 3539327) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279119913) (lf 756691603112132638) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826967) (lf 1062977069569114216) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 9003056033251550101540) (lf 17114783927) (lf 17114783927))) (node (node (lf 237593) (lf 98966985769012) (lf 237593) (lf 237593)) (node (lf 4362592317) (lf 927853684967718988) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 7010609499510527197192) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 9445831937515448074282) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90119) (lf 14093889002893577404478) (lf 1071954575231483954) (lf 90119)) (node (lf 532497) (lf 1135014320695902262) (lf 532497) (lf 532497)) (node (lf 8657575993) (lf 918834384642424878) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 8781496930589865377800) (lf 942183) (lf 942183))) (node (node (lf 79791760605869319544422404) (lf 3440913) (lf 9445804925813288452156) (lf 79791760605869319544422404)) (node (lf 1342097980609806346) (lf 83565970948120) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8560226109437932765320) (lf 1004417075240370184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 9445804899425009385484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863667727) (lf 3457359) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 11543101468) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 1044951123167608870) (lf 5436465225) (lf 5436465225)) (node (lf 8657936465) (lf 9002857866071852417044) (lf 8657936465) (lf 8657936465))) (node (node (lf 954846693886673028) (lf 711647910458277904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279021593) (lf 94568603713566) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 1153051261139943532) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 9445804912619148918820) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 70927023841401) (lf 9003083062545895768114) (lf 1335443)) (node (lf 95119098552453) (lf 954873085252239432) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907571875973) (lf 1144013269854847028) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 9003074032256896827400) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3326247) (lf 8781713142954398154832) (lf 110512261177481)) (node (lf 15906218149) (lf 9150296712871999160344) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162573) (lf 950362884863918092) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 7674647253467540111374) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 3514795) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 138546786975772) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912791199944) (lf 1044957721042681906) (lf 114912791199944) (lf 114912791199944)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 107213658325020) (lf 12282159239) (lf 12282159239)) (node (lf 12819194011) (lf 1116979577060065310) (lf 12819194011) (lf 12819194011)) (node (lf 761939) (lf 9445363544462503018504) (lf 761939) (lf 761939)) (node (lf 1153058410315284696) (lf 8560136018197622521894) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11074084997) (lf 8658034753) (lf 1071971067906097208) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 79169132396560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893165191) (lf 954873077803057216) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 6936714439023520940044) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3359031) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 900803493190172696) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629901) (lf 950349691261059092) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 8781587005880947834894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956873) (lf 3408241) (lf 9731956873) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 109955995140124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 950363987596787772) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 8781451909986754379812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671579275) (lf 113262784528412) (lf 10671579275) (lf 10671579275)) (node (lf 1423205656265465908) (lf 900812289283194920) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1728667) (lf 738665109437841416) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9445795906519405789222) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 7674728343549600366652) (lf 11208302727)) (node (lf 31338833158153) (lf 819734301314039824) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 1144052852273938496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1152998479011184652) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 3522881) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 954849988058529820) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967751) (lf 1004406082002976804) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 9445480644649884631060) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 954876376337989660) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557378146326) (lf 1071979319612260414) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2023543) (lf 9445579732637779984420) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 11544059968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 918833291573428276) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 7674611221371986198536) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 8707709972986590625834) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 141304358985919) (lf 8560136024794692288562) (lf 1106053)) (node (lf 417827) (lf 112161125400640) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 113254932676654) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8560145008904202862600) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454791) (lf 3277077) (lf 9445795919713545322558) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 900803493189877784) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663051) (lf 1062972116733624328) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 738668407972724750) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370723245044522893318) (lf 3424597) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 64325524332597) (lf 113261241024540) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436448841) (lf 116009885696042) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 9002947938064399990804) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954862087250813060) (lf 89620398440472) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94300641405253634983526424) (lf 927828389891784734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385241) (lf 1153055659186454644) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 801731996895559718) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 872488965) (lf 8658083961) (lf 936852081955274808) (lf 872488965)) (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 9298276004821570879540) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 6051171644292049518604) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3244331) (lf 9445804936808404729936) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 7527028270378879615000) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1044957718492545036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 1044913185855307790) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 900818886352863260) (lf 134702859460757) (lf 134702859460757)) (node (lf 696403) (lf 122608163455032) (lf 696403) (lf 696403)) (node (lf 68727597867061) (lf 6567806592340562624548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3825410069) (lf 100066497314844) (lf 3825410069) (lf 3825410069)) (node (lf 855787295240175770) (lf 94569274802216) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007699) (lf 6936615357632695353352) (lf 1007699) (lf 1007699)) (node (lf 8523849851) (lf 8560145025396877279270) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221601413) (lf 141304291885304) (lf 1071984262045827128) (lf 13221601413)) (node (lf 819747502366670982) (lf 954842291477118992) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259986953) (lf 954875276826345536) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 7674593209172499939340) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3211577) (lf 13624500363) (lf 13624500363)) (node (lf 11611218065) (lf 1116976278525181976) (lf 11611218065) (lf 11611218065)) (node (lf 8707854109071898132620) (lf 950373880517230612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9445777878926756741134) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 3506545) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 136347495432220) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 1004417078730031164) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 855774093315080228) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946329101) (lf 136352529055772) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 1116985074618204200) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889492541) (lf 9002812842170206535722) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3260681) (lf 8560226102284798001212) (lf 13355835527)) (node (lf 10920940896786378440740) (lf 918813493921579024) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311039013061) (lf 1004379691844468744) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 8560136003903971360780) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3227973) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 94569274605596) (lf 16308953267) (lf 16308953267)) (node (lf 131405532717199) (lf 1044957720103157796) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 9002812830075578630164) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772715033) (lf 1135023662652096540) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 1098994320709419076) (lf 2023641) (lf 2023641)) (node (lf 16712130803) (lf 9445615761434799013924) (lf 16712130803) (lf 16712130803))) (node (node (lf 4362330141) (lf 10939269166) (lf 4362330141) (lf 4362330141)) (node (lf 11732696719620923834398) (lf 100067101376566) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1827023) (lf 846751500763332616) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 8560226092389193351210) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 9445579740334361378866) (lf 1597573)) (node (lf 1466531) (lf 116559171977280) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 139646432968750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 3260709) (lf 9445669822222513602628) (lf 110512261111943)) (node (lf 11611234469) (lf 1116976278524887064) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 1153044109281198088) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 747675607227482126) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 3473751) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661720085) (lf 98959536537628) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 950373881993625642) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 9445795896623801139220) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 89620398735384) (lf 10268893331) (lf 10268893331)) (node (lf 12819341467) (lf 9150395795362336374814) (lf 12819341467) (lf 12819341467)) (node (lf 8120901705) (lf 6124949611188743929864) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 1044926379994841126) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1409392645) (lf 8658083905) (lf 1098981670956531768) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 684626312492679184) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 954863182198341686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 6936615359831718608908) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3359023) (lf 9445831971600308535400) (lf 1138699)) (node (lf 25841409253391) (lf 83567179055128) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1098994316951322636) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 8707709957593427836942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 1098981675319574676) (lf 1116991671687872540) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728659) (lf 127557509644344) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 9445498667844487168036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280490633) (lf 10939269148) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126003272882405530) (lf 927833887449923624) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810635) (lf 8707502788712033533960) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 8707800042780114944038) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 1099008059235991608) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 711647910256951312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 1117005965339246656) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 7674611223571009454092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887580933094851559428) (lf 3277117) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1409168) (lf 94568603435036) (lf 1409168) (lf 1409168)) (node (lf 61028331806735) (lf 1098994317488193556) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930401964) (lf 6567779561946705330196) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 927851479636181020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 1071972722408276028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 1071946878650089508) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537050976269) (lf 139651063988252) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 9371873823335123632168) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 6936723444023752441864) (lf 1024093) (lf 1024093)) (node (lf 114852675792889672658419804) (lf 1044928579018096682) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1122313) (lf 3195149) (lf 9445669817824467091516) (lf 1122313)) (node (lf 15637749927) (lf 1134986279256588304) (lf 15637749927) (lf 15637749927)) (node (lf 119310502109321) (lf 950350789967396872) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274537) (lf 7674728317161321299980) (lf 7047274537) (lf 7047274537))) (node (node (lf 918828891648401546) (lf 3424585) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538930286643) (lf 92363272028188) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125297806) (lf 1098994318561935396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976937) (lf 1044916484390191124) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 1144052852273938460) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 1098994321514725456) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 9445669804630327558180) (lf 17114783987) (lf 17114783987))) (node (node (lf 253969) (lf 138551552344110) (lf 253969) (lf 253969)) (node (lf 140200551833759) (lf 116559775957056) (lf 140200551833759) (lf 140200551833759)) (node (lf 729169) (lf 1071931485487300616) (lf 729169) (lf 729169)) (node (lf 9445872513900345131196) (lf 9445777894319919530026) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 9445669812326908952626) (lf 1597575)) (node (lf 10773348921001831055364) (lf 138549404860480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840344261) (lf 900818886352961588) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3211559) (lf 8707908152260916215888) (lf 110511187370117)) (node (lf 130303739125925) (lf 6641539518842936737816) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 950352989259120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 7674611224670521081870) (lf 1925227) (lf 1925227))) (node (node (lf 711647915559436422) (lf 3408225) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996995749) (lf 112155286683676) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858317001) (lf 1071979318270083114) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 747687701855387684) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 16845873331) (lf 900806791725056030) (lf 16845873331) (lf 16845873331)) (node (lf 14564368537) (lf 7674476113383164837896) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238745) (lf 1153012772662345766) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630683653) (lf 8658067521) (lf 1153025966801928248) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 94567663894544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 9298077847537477845046) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 6936642381429482881036) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3522863) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 7379508360984463310872) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510062301325) (lf 950352989393338382) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 7674728318260832927758) (lf 8389501005) (lf 8389501005))) (node (node (lf 10035389073414974177288) (lf 3309933) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 918834384642424860) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 130856849883192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028083) (lf 7231925407792333471780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972861642219094152) (lf 109964249595932) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311925) (lf 9150395800859894513704) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056415) (lf 7674512142180183867400) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 8707908129171172032550) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 7674701321951836094524) (lf 2617368583)) (node (lf 57727112241189) (lf 819734300642885648) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1135023662652096576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 846753699786588172) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797112474035109892) (lf 3350935) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289650596080848748562) (lf 86865713807388) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12322920481182758518798) (lf 950357388916310052) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735119) (lf 8560027921910960783380) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 927853678659469340) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 1153044112770859068) (lf 729111) (lf 729111)) (node (lf 9298276040563618382004) (lf 8560136017098110894116) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014032031887) (lf 107212987432990) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 100067101294638) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820701) (lf 8781397851398063046664) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792886373586534460) (lf 1153014971685601322) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 9445777904215524180028) (lf 40134926082057)) (node (lf 128104447385737) (lf 7600977371862391160848) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 122604673761288) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 8781587004781436207116) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603766799) (lf 3391821) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834789) (lf 954855485616750620) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 116009617260582) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 7231970434992514236436) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108257235077) (lf 878285499884830736) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279119897) (lf 7379454321087469649950) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023623) (lf 1062977070374420584) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 9445777891021384646692) (lf 16577781943) (lf 16577781943))) (node (node (lf 237585) (lf 107214463828020) (lf 237585) (lf 237585)) (node (lf 4362592313) (lf 1117004869317623884) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 7231970428395444469768) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 846774590507515954) (lf 9445872510601273245884) (lf 9445872510601273245884)))))))
set_option maxRecDepth 524288 in
private def p41091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38525eecdf10686082c38d81ef1b7e056417188c110b2233412c827d1c2a1e1c116d0c7071d07be49e8df1042201440f78e170c9e08d411c825904e209f417a83250662376c70a8deb1c36082c32e83430c621c6c11687c90da61a9c3568e191bce0ae412082e109a7227c4b488c283df014449e8df1042207bc17a832b064a0cc47008deb1c361f44107871b0c6e08b411a860d0c9238543c3873912a2216444e88c109a6376c1708bb1867e0942269c20f04c60d0c5d8422d8e36083c5f88df083df08b46cf8051127a37c4108823904621844324865304e2385470d8ddb09a6379c0f782fd1bd6057c860818d030a067449fc59f038107be32e893f04b203c409481431b6602f415b805f220a2c5c60188a103de21844418108927f02fc6d982b717b9134e49e8211218a08b46cf80c3052908b6269893f1bce014449e8df105ea0cac19283311c0237ac70d87d1041e1c6c31b822d17fa2fc612c827104fa376c70a83430f0e1ce44a88859113a23045d8c48d00120b8a116ce1b1bd6034c35c893d1be2084470884cd095608b411a827104fa376c70a83430f0e2fc45ff877506ba15c43d4422d927a37c4108860d0c1e19241168e151762098c6ed911384a62fb600c8294927f02ec269911f06563802269c0d30d72014449e8df1042208e411886110c92195432982711c2a384470d84ab0f0e24fc70084cd17ce2ffc17e8deb21821dd41c987a90ae20d7a266c4d30b6e133249fc6b90fa20c3c5f68be70bd6134a49ec211054e0a8c15282971c2e38046cf8de70d4602ec88c91131c22195449f823704b209c413e8ddb1be2385432e91171b7e44940c6862f081a14e42a78e1b0fa20c3c3c3873d12a6255442e8861126624f434186c1089a128421a5125841a055c0af8deb06860a34457895905ee231416f5123892e133a890c5a30915445e6f8840d1b3e38040b381d7006e0c3488b84a1086a10e42cd848b0b0243948638a88a22f02ec351820d222d24fe8898e110caa0a9c70b82a31c020a946cf82971bce446405d86a305ea447c6df91211bd60c9c70d86371c361f446f88dbf006e075c05d86a3190a448c36080df127e21f648d887ca247075c20684a1086a10e42cd85550bd210045a85121806e075c20680bb041a056414688ab10b221d444480df02ea128429c8438a23f0bd4351820d064a0cc46f88deb1c3618dc3e8871b051a22ac457885910c2234c4a888c5078e1ce41b682e0a2270a946cf82971bce02ec1538e170d4608341518e010c7212ac01d9113051a22ac42c88751276037c36081d70fa236fc1988e1aa23b00ec2058325064e36fc70d81d70a76037c20d911b90f223be4ac88eea2270a946cf82a71c2e12ac31c82a31c020a5c6f3911901761a8c1068211222608dc3298e1b0fa21b0488a893aa2270a946cf803b054e385c255863908160a8c70082971bce446405d86a304b209f46f88e152226216443a88cd11d624ec06f841b082e1b040eb853907820f0c33d8dbf072206ac0c751139c2e367c05d86a3041a444a88cc0bb0d460834016805500a238446df84ab03ae445e06f8875222b2164889c8ab051944460288dbf009a367c016801108160844307862d0c9e194c70b8e1b095614ec20d88eb10b222ac14a8de7221f08343518c0181760a325fec21100aa195411a4be3817a36cc05d8d9f028602dc5c4c2a5009a03c24f5cbe30572379c3598e1917c627ac6ed82c31c1a0e846f58bfd17122fc25fec3431be12fd64ac889497130fc45fa8b8903de2c324f5c6b30d6a2f8c5fe8e190d5a385c30b89eb00da094c13b86f71c292ff670c8c871b6613dc1638bfd1c1a1b940838c0107ea2e22886c63b007a088a885d10d1b7e37c418682fb2215443602882390ca637c470d830f05fa442e7009109873637aa883cdb31c32032435982948daf1b5c30786daa20b083402f82b70485440e3238692824b19343fa41238246006409250fb8e420c9c3b04a7d94fa146c28890fa94fb440c87d850314f9440e28b850d18d144061c1836d070a2aaa87fc371070e2b0a87ece011c3a100c6f850fb94fe141c53d4edfa1f63b7c18d8f5ea1f70c6418e8f02a1f3017432e82429c27033c2e74de58e4219143ad4bad8ad615a40638b7f8196173a34ec69d16fe19f45d648f9929a23e25c0cb81057238642288e129703379c2288de48d3b19fc33d8b808d371a74306869a903f17bc40f50f781860a6c07850f588ea11942c250f38d661bba878c3b721df1f1c3e2862aa1db071c015448d8cba0912243c48d0ada121a875c40d0a9e194421c50e99026214a357c6b10d5e173a873c4990b9e1abc27d50e58b4606fa871c5a30381438648f90df92da243286ec96d123d242624d84fa90cf219c48450db830206fa86cc5ef087e124c28f84f4903f10fc27c46f38f86207a378c7bd0ff90ec637986170de1070e2d281c08373070c2b881b8875f0ec42e683aea1af067c0e281eaa1ab1b9c09050d38c8a1a4a361c6c30d9218aa868c6c50d9618aa867c1c903c9433620585190a26105a865c6ff0df641e2864d0c9174e07d45674c1da196307461c83651849432e5678ac506c22b0260ec37706d63072864c20503f22a9a863cdbf035e37c2060c0c1018a173a862c6230c1e014411c50c3841a0af414450c182be0bca85fc209043d) (ReplayFast.packedGroup 6 0x259c46047ff8b92133a3fbc7f70b721ffa5f4c1d307892f9e206843897c701cc2c24bb1902a1bb24f5c6610d2d255e330869492a723c44a1895692a301b412949418cce3852496c60b113e25a4496486590ca250249ec967113924d610880550caa08da461c637081600ec255841b0e6e1b02450c6610f361a52444c8611141216e207806f09e219ac22548598d460a2239dc6a90d56173a36dc84d1c391566315802b049a18ac015877f034e0d7a269c2110ca61c8411c801305e50c7e390875c83df1fac3cd875c82e7084449e8df103de36fc0b982f505f6442c1868315063e37ac6f38e011c360964138827d0e4208343298ddb1c2a08e432e8013009a0bcc6cf8393067e3834304824110b60f2644f822d92d222b20b9c93d045a0e346f3827102e6383410884d3046a003c129866d1c321a94127834f1bd601346cf80bb067e0f240f78dbf126a231443088af051905ce11683c904e205cc18f44d3845a09c4306821104a20cfc0f78dbf0ca6386c49e822d04e22ff432484870db637c470a87870c5a0f2418f81731c1a0d3c2ac438d84e208441c682350c1a183c88943c984e20c7c49e8211041a083c6f38deb071a08d430682e504a10e36007801104a6185c14a431f927a2ff4708821104664444118417383de36fc49e822d04e22ff470884d31c3614ec31e8df1042205cc02682350c92193c70a8e170f0e0f241c68e01063e15666f5871b126a1cec460896712a10e366df853b0c7a37c41fd87d10e7a254c42e88cf218e0e321e4c60d045a09c41088bb082e707bc49e822d04e22ff46f8821102e60cfc1a08deb063e38045f8864f046a003c12741739b3e07bc6df893d045a09c45fe8e1109a6386c29d863d1be205cc18f8e0107f62fc40eb864f0ab20f2446a886112aa1cf43c187871c2a199c34a41739b7e386c29d803f1bd6056449a88c110b222240b944d3845a09c40f78dbf127a37c41088653046a08cc0268327065a367c6f58e0103ae05641a083fb05be230442c88d3078912363568294845b07bc6df893d1be208446ed820b045a386c329848d1c1a0d142698e01065a08cc11c825904fa013470a8d9f0cba1824120889f10ba22b4461885b1bce442449ac15905bd216e05d828f0d3e1a8c70b87f30da5182615a885b1bcd134e49e8ddb091a134c6f381ef1b7e18246cf81d704223834583885b85860b0488346099bb624f46f8848d1c1a0d141168e1b0ca6082c0f78dbf0422013406182350472096413e83271c2a37ac32e815905be230c42e889f04820b0c14a86b31c31134e49e8df1091a38341fd8ddb068a08b470d8653041607bc6df8211056a18246cf804d046a08e412c827d064e38546f5865d02b2090426982de8c13075c05d83c5050e2ffc469448d845a386c6ed820b03de36fc49e8df1126a385c5f48e01091a379c304802d009a01546cf8e11099a075c05d863909562f9c88e80df1bd621d40ac834310b2230416f4609845a386c49a8e17091a379c35186531bb6082c0f78dbf127a37c41088239064e37ac0ac834305be231443088af17c60a32246c22d1c3624d43298ddb041607bc6df893d1be208444f582350472096413e83271c2a37ac0ac834317d602dc06480c31b66367c02f8037091a227c42e885b1186003430482e297d736fc6f581590cba082c6428c87052a188435a86b3074e386416f88c310ba227c120848d058a01646d9802b02ca16040f084f3024d27ae70b82110022013402a82951b3e384426686b3095627ac70c4be99c2e194c49e8211065a08e402680551b3e384426684ab17cd24d61168e1b127a24d4700832d0fe60f5249ac1ef127a2332116cddb126a08b25eec27d05a52e065ff8874926b24f45ee8deb1be20d1470683931c0207bc466cdf11117431c0dc84011569218e20680550caa10d2407c81510a51b6e29c853b1c220f0620680550caa10da116cddb03de36fc6f890c504b209f470a86310f0e19741e085390a76384420680550caa10dc2268683126a218c468822c8783376c862827d1c2a197449e8df10f0e18c412c8bdd1bd61ca410581ef1b7e084464286db1c22103402a865504720c7c70083c10d06113421b84350bce15542b6856f0b3a203c1c588cd119e216442e889d11161234000800902e5203e700840d1bb6385432e8df10f0e18c4394820b190e43f41fd885510a638343e4880f102a1cf43fe8e190ce6254425986c310b213cc173889d18821b8c12043c18f0e18c41058931126624d442c885d10c62274445895311a2123439e838b000200241e081748db707bc6df803f0826102c862827d1c2a197449e8df10f0e18c412c820b0db6216444e8241045a233c42e88ed12a610645c0873c845b08b46f84b81927a37c43c38bdd1bd61ca40f78c850f922e0470b87d11c020c7c5f58be90b3a155a5c0c64f0da61a9c3568b808db7102c31888eb12a2106c39e84a10d7e1f2436d50c5927a0b4a36dc6d71c2d05ce86381728ab307bc6df8d9f03ae193c708853b0c7a1ca449e8c850f921f3470e85590db6379c25080bb22392fc66cf8dbf03ae2fc47084bff92ce22aa2acc6ad0da61fb4172855916812fc670b84cd09562c325eec20b03de36fc49e8df102b21c6c1a182e311822164475895117ba2ff4708840b0c7a00fc29d873b08321e0c3c3844d0d36)) (q (ReplayFast.packedGroup 6 0x384470b840d0c8e1f44888862a915b07cc6ed88f31bce37c40b98dcd04120aac154838b1c2e367c1a7863b0d4600e414588af12b22254111821f06ea0d8c60241f391e6379c6f881731b9a096c12381f31b6602f415b805f10c20bd41888313061636fc70d8e010e4244ca430c05f056e082443082430bfa181410e915b22952186104889d113e259c4b48891115a08742ff914a848f05cc6e6825b0412383415a834507163804185824712ce224421cc21d10c2086c31d8e1b0872385a1c5c1731b9a082415582a91c2e45346cf41f39be205cc6e6825b04761b6c4798de7190a321c0f990c71c321fb41c98e1d0db637c40b98dcd0412380487e830b22ce385433086ed07160ab470b863b0f9e45c410e438b82e637346f88e010616459c70a86db11e6085c6cf82b30072190c300889312d2233c1c587830f0a1a5470d82cf0e4218ac00f802514060fdc08f47eda22e205414183b105b213bc1c983a50746050c2e782b30fda2142863cdf102e6373412d82090d4a0ae432f91270482259c44f889112d222b41458003017618046cf830b055238020f9c23b0db605cc19f916f03e6431c70c9117102a0a0c1d8811905b1431e6f881731b9a096c4798de704121a9415c912712ce22448638ab708020d84700821d055618ec70b50c79be205cc6e6820906ca0dac863821d18060ca48ab41f39be205cc6e6825b11e6379c1fc8393102a380470c840105722adc5c68bb503e60b3c530517380d616128b7ce1d067e37c40b98dcd04b6085c203916f06ca431c1c98e0122e6386c3908329218145ce43087cd22e3225c1e388d79286235a8b7cdf1080e05cc6e6825b155a0b3c51b916d83fe2a328b5c6610dd9459e10486350f1208741c5889312d2233a8a5c0bd056e0a2a36dc8f31bce1a7c36d8ddb1be205cc6e6825b0412459c6cf82ad1c2e18ec1548e010616087444889671156225c4a1888f112a256446a8df1080205cc6e6830b04120a341e383c500161f448a88e1b0652452a893c2b9224d45a60ab815f22a1449e32f9126a2a305cc6e68dbf007a37c418590c722a143563e783c68db737c40b98dcd22ce367c1548e0106160ab470b863b0d3e185c4798de704121b6c111910d043a00b40018dbf04b2057c8618e0d07f60a34455896711a60f1c3e88e1b06520612861c217069e094236dc69f02e63734104889112ce22ac146889512b223544498969119e22444b388ab1be205cc6e682a91c020c2c1568e170c2e085c05b80bd1b6601b40a1825304ae096419f834f1c1a0fec86183c7071638643e487cf0f06435436d51678d3e23cc6f38df102e6373410480390176459c70b82ab1c020c2c3009115a22a2242300cdf102e637341048223043618d412d8e150c02376a8b3c8f31bce02ec0b98dcd0072034c34f8617042e082435c863b05660e4c1468e0d115e22ac4ac8967112a0d0410f82bb056a09646d989511bb545962d086910f5123ce14c829d0536380470b88f31b3d457e104825b05860902479c1731b9a082431d80391be20c2c1118899123623cc44a895911aa0e8470683fb078e0f143e881d71c3636fc194815f030a0624029915ea2c7032414a4247913a22ac123516180a606328afce110a72457620584ab0835456e5ff8890a2b3246c47951418f921b44306864b0dda386c40a9140a2af18fc70d5155927a22428a9c1d301ad131e25a84c70b9d45460e88170a29f097c6ed514d8d4602ec1a08bff0515452e0e881d31b7e367c8a4c15f228f012c0c24247856a0a241438605000e091a8a2c4430055450e05d80dea2831f3470e513f881614ec20c51378a96063289ace191c1a430e35290c2a267085c0b98dcd0412430419f839b047e379c44f822d050d44be0b98dcd005a010401e8e111b7e153c0af818c8873192c0b98dcd005a010401e80391c2236fc6cf840d0a9e10e2430c2090c7e0c6410e485d9156227414482870c0a001c1214341817605cc6e68209050e22bc43088c50682376c456885d113e22440b98dcd007238340b98dcd041244bc85f85fd04820d146f8512f82e6373412d8df09277166c2c2434191d622440b98dcd00723834109912f1c2a199c1a08deb0c020bd489990bf226a384449d8e17226e384412c87210c86102c34a86970f3e11342428419081e14e486887629277102c0b98dcd112200e485f8259127623ac35184ab1186105c70d844d227b191434b513585ea05cc6e691351c3637c41888dbf2277057c89cc0530a9e063289ac173226a373289bce1b226b0c4c6f8513385ea05cc6e6862d0c7618fc3208e171c363844390840d21a21d8c2a78df1062236fa300c667042605cc6e68209190a321c111821b0c5a18fc32082591c36384434a86970f2e43d41a8807104a90d0644881731b9a00e410491310446180417083411be144c60b98dcd05f237c2897c89102e6373401c8635217e09a46f8512d80e609523d6c05321d51e963d2856f0f5944ae35386d2a25307340e5802aa24f083444e88ab0486001c145487792d221da892c5eb0ff1447e45788892209447630f86ec90af215c006511983960eca88bc6611761444e105834305c144463908e1aa217193c369510983c2047a883c40d0873131421c50c5881618f429d841a98830844028832b04712fc62cd855497d7130c25985ce9183) (q (ReplayFast.packedGroup 6 0x1610482df000a088a1a9c14301e107ce1a2865f22bd03e66f881731b9a0d4c07c830b229903e60b98dcd01f2367c01c88ad06a607cc10483a10726379c700821b0176224444a896712b222ac43c88d5051a1a7c35186a51c2e386426384a103a6037a263ce0122821b541e3860d176243f221cc66d0dd903e6456835303e637c40b98dcd04120e841c98de71c020c2c21c889112ce22ac07c8e170d460a3405e8db3074b050c16b40f986a60e846f381731b9a0e4c7008df1061622b421c889112ce22ac1d183a503e608246428c87098e03e414380b7017a222c6d948ad86a637c40b98dcd04b609a46ed83411c2903e66438c8506a60e941d184c70742379c1c981f3042e03e400c80bf1b660afc15b8e191bb619b41a7825681f303e4700488b9be2050c07a804b1115217632587f881f303e402588cc81f7074454240f781ee004407d47ed83560e42304c5a10b090fb60cc839f8b4a06fa1a9c35303e60b4a1a9ce0d03e637c410b81731b9a08246428c8704b20fb46f383531bb60d14304885d12ce22443f682e5115a0c44189830b1b7e386c700912f073e0e7410f86410c76384470b805317d643aa456c1731b9a082410e821b0c7e44bc70d47ed9be20ffc5f7435384b209dc0b98dcd1c2a18d41f68de71c1a07cc6f88c870fda0b941a8835307fe2f945f083130616386c700839f115a20745fd83eb219e2e1a456c7eb07a91fb67068df1042e05cc6e682090fda095c3368e190d4a0af41448be117be22bc1b08959112a08723f6ce0d1be2321c03680711b660aec5f08bdf07f60f6c7008b85073a07aa1f6ce0d03e637c410b81731b9a321c1cd83ad1c020c2c1fd8be505ca2fbc1a28ddb17c20f9c5fd86011c32208c163866f07d9180633686b317da095a1f6cdb300da095a1c5c6430cce09dc34a42478b4a1dc43d441f39be205cc6e6820903e60a6415582a91bce385c6cf863b0d4600e405d82471c2a09a488a424783e60e4c1234341842e0d3c333827704a1091e0f982991bce37c410b8e0d048e0e2c6ed82bb22ae36ca0f9c1f31bce37c470083a11c1a0fec70081f31bce0a7470b829b1b3e37c40b98dcd04120c2c31d8039044622544ac88d517d107ce6f881731b9a380418581f30356321464383411bb6096c1238861087236cc448889312ce25a446783ed05061fb470c86610c02387487e83910f061e141d18e1b115a1a7c35186ed0dde385c40b84ef11a6173a456c34102e6376c6f88dcd04b6380418584391122259c3f68e190c02387487e889512b223544558209115a30046cf48d38c8a1fc436885e71bc922b66f881731b9a0c2c15690d51c2d1fb635291268c0338046f881731b9a0c2c1a08ddb04b610e44498969119e091c0f981ab080220541c8878310a50fb67008df102e6373418583411bb6096c21c889312d2233c12388611b660a140f981ab190a321c1f682b91c32180470e82d90fda050c36dc6a7056518060b98dcd0616100c1c887830f0a1e2470d8e150c8a255a1f6c1731b9a08246f8825b1c020c2c21c889112ce21721a0cdf102e63734700830b042e082436d83ed04d238543339157218636cc70680bd05760fec14388af115625644b3889511a60d0430083c71b3e010401e87c9055a38446df8e170c8e1f3c3e88e1d1c361e6c39083290eb90fb66f881731b9a0c2c0f981ab08722244449896712d222ac46783ed042e05cc6e68209226a0944036866d11591b6e6f881731b9a3804185820904b210e4448896711561b6c3369151115b38646d9828b8d4a0afc05e828a8db707cc0d58e0104b237c40b98dcd061610e44498969119e0fb444889671156085c1048c8704ae01b40398db3017a1b6c70688ad057e3864146869f0d461bb43778e17102a13d470e8493222d22b605e81731b9a082414346db817a0f5c15d911087db37c40b98dcd06160cfc1a7838907f638320f9c21711e6379c0f98ddb218e01b41f68e010db6454412b43ed87da23cc6f382a9115a02ec6cf46db87da07cc6ed88f31bce37c40b98dcd069e38341c58e0106160fec1728c0287db085c0f98ddb218e01b44a086db11e6379c6f881731b9a44cc700830b08722244449889512ce25a44ac88db119e23548a88257067e0d3c70683fb057a0e241e28e190dda20040f683eca2a301b44a08df102e637341858439112e250c447889112ce22ac30d866d1c321a948b4821702e63734104828d016e002c05d802b1b3e012c8a85135928237c40b98dcd061610e444889671156085c129824f0cda0d3c89a51578cce09dc4a849419be2085c0b98dcd04b209a44a08252a26723cc6f382a91b3e02ec0b98dcd00720aac70b86a30c76082488ad115043d431e0f98ddb0db623cc6f38217190e36cc86382bb057e383470c834f0cda430c12b825904ee01cc37686ef1c2a13d440a8493226645361c98e00a267387488b87031c2d445e6f881731b9a0c2c21c889512b223542019141078d431e4798de7017a37c40b98dcd041222b4700830b218e10e4448896711560a1a21cc1731b9a082421c511182e637341048287115e22ac4ac8967112a0d0410e8d9f0c760ab470b50c79be205cc6e688ad1c020c2c0f98ddb0db623cc6f38217041209641348e150cce430c70683fb050e22bc455895912ce225446983410c020f1c6cf8041055a) (ReplayFast.packedGroup 6 0x24542b3400d90be003292fc65d048b082c12241ef8c8a07ba8afc59b0bce457a92ec19903c9473e2f491ce9c1b17c470652098b4a4822907c5a3241d431601f90c4851708341455163842a458a4a8c21312a143ee32990fa89a70c9c269525b8cda43ca379c5f10de524262f789088473084411c4237842208da218c40d086110de20684368e4f14d439341658a6e0592119c211046508d610882348463084411842558426095212bc21304ad094e109825284a3084c128424f8426093a2a9c5310aa5155e2988556893f104424f4433881a10ca21ac40d086913d62f784f48897103c2254295842a0a5227bc5ef09ed13ce2f784f289f317bc27c44fb8bde13ea411c5f11045206e2f8881a9b9b05cc6e642f3842e0bca860c217218149660ce81c283d317cc0f441e38be6078a0f2c5f303c920762f8881c904317c441051bb87e246ea8e6c7b7239945d63bb9174a2af084c8ab438d852e0e3286bc5f321ad495e0cb81ba83d717cc0f552558882161222dc41508b5494e28986bf2155494621f85230915493e24884ac8317006c0c5524d8926133a925cbaf0055079e2f981e6a493466c3c75247808602aa922c7e70999490e2928484a48319143ad86190d29473e2988755239d38363bd8e0ca47f160c0de523d8bde10fc2c2523b862a0c747a65239837a07040bc919e975f17cc5d752378826121291ac46d0b0948ce1f881a506b5243e39b890ea3f302940cc90e291ef47e447b490f8a5e17941e1890ea463192434b522f833a06fa487c7db02de243a916c23d1f5948ae0888115005548a624384850c8a199434a52278b02122a912c769104e1ebc2f283c30e5e0d643ed5223830246b2910c50523f5487e28c8712a2ff08448bf521d91ce102290dcc87081148663dd87b90c55485e29084c8a42b16ec2e687fca427258447b52118c56376c3b787a2a41f066405281ba92e325cc4b88804918b2564462520d9b7e1e42905c7750e9a1e9a904c7750f55481e3a687a4a40b14dc2c2520383e22e1a8b7c5f3087e148c8b7520186e247fe3b587908aab167c2aa48d38be60fdc46951fd847a3e522a8c0eb005514fe297853e884715448af84230da947ee21e845ea3f325844a4517d8b3a45f28fbc84b23eb1dc43d351f3882a116246dc5f11096236a8e8c3f323a115563ac8554a3e3073424b85cea3df0c647a851ed8be2236a8f5c26d1ba547a62c081baa3b347644b151e79c42374412f8dde920725cc48151e58f7a0f443a687f8a3c71ef41e89130a3bf1da48ef448d842a12328f0c3e72389477e3708713101244544a2517d8a6245f22afc55f0aba0d328eec52f0b1a05bc39985df0a81457e298915e970b14c45c251db883e13328ecc713129725344a551d78ae2160c3d351d583fe29728e9c67d0f2147461728c00a39f108c2a851cd8be2212c3b8881c97e314c42f4875917e12fb61fa85f117d945f63a5917ca39717cc5f650cf8be6433a8e4cfa9094e39322aac5310bd21552474c1990be6078c0e081bd022223a28e3c5eb0ff523a60bb919e917f23a445f51c5847a0d328e1c9791177253445d4ab583fa2ad28e0c285076d25ae298855486b31e3c1ac896aa37f25bc47151bda3421e3a0bdc18302f600aa8ddc5f3034a07240f551b98bd21ff28dbc4930b9d46d62e584d0a36705e401551b18d721ff21acc96d12b90d5e1ab858306b146be8c1878aa35b06748d5c59f037946a6297872d0a81236e1f988daa34f13ac09151a58b3e45a28d1c0a521c5468686f895ca33f0264046802a9c3317cc70c4bfb8ed22fea8cec52f082a14f2463c973118d466e88a895a922725cc4898566a3331ddc3bd862a91cf23a4473519792f2241e4a6890686971d642f487f885bb0b740c9834aa32b16342f2852f0e5a1f6c0e88540a32717cc1fa90ce8aab06042aa51918b2e463e33d8790a31b164428c85faa317046486c51898a6a173a8c3c6670d2d4616060802aa307158422f51818eea1e9a8bfc649046545f62f48554a2f717343fc48c992c223228bcc7730ede18aa643cc8712e125564ac8954a2ef1f043df862aa2eb14d43df8726a2e317c43e183f5104545be08c84f4a2d314c42f38554a2cf14c42aa515f883a15428a8c5210926132a8a6c6430da524962988550898f249c49240b58d4e131a059c0b3001e02d28a0c6610c861a5a89ac7430ea218aa899c2e5075d44c617283b2a25f16940de512d8dc2201a893c5a51bd52ebe0e3811103c5232e47488ca921b2ebc4865117923a44564b98970a2231dd40d290fd85ca0d6a875c76d07ba201286ec1c90be6433c1d9819f034a0bca86ac76d07d22012863c43f0915386e6f887da92df25b44b5490f92de243c2a04e118b4a3842487c961121d38661f881a5219d2fee3d7882d17f6201470bc96b175f25b44ba4aef975e08045774e11833206f2706c661103537c686e896a9bd706740de4de78a621d3c357862a9bb71cfc3a4862a9b7f24944938964990f25cc4704c01833a1df41ad4bfb905a2fbe3d787da97db06648674be18ea62f7e2ce87a6843f010410f4b858bce10742a94941810a227644e896710d119c6338866f0b0923ce35986ec91b71f0c469c77d1039233e10986712259233607c91311bd522b64608890915719442a78764912b190c34a488b8c8a1a52263c6430da9)))) (q (q (ReplayFast.packedGroup 6 0x79c0d190eca70702fc090460b8c1610629c0c5c909914dfe0e481e6a6fb15c42c08488a6f714942435379888e045c27a5377a2aa090a9bac61f0ec14dce0e2819f03c94dc698b840aa4c70714931536f8bd64db636787faa6d721c449b5369838a173a9b3c4eb0a514d9628093638922137293dc1a324f525b62888491087a25b2983d3070f214d8630f86d48f831f04411535f97ea21e20d4c15b03514d7630c87608317003c0c5535b80a208e63298238928719ec4a1535980a62f9a9abc76d26ab202423dd1170bf511a623d84690b094d4e33286630b094d462e98540a69f46842a0534da4324ce63229338831f063c2fd534b8232078a553c5d3237929665538a58a693105429f52498f5e4924402478f8f1e4d1e6df85fa954f080c0fb8aa694b328e40fa8a5885430a842465345852618aa465c8cb12f94d0e0548971833a438a0c7c971123906260c7801303114d0696884dea67f0bbc1728762a67b1b84404533b819200aa99cc6430fed4cde275852aa66b1ebc487460b8c1623aa885c6ad22154cce0618294a48f019c92353318822173a997c49309a14cb63309176a65745dc40d51e38392478a994c04d04714c9e344868f0c554c96353862aa6471a3c20f8482a6430b9498fc7c307651f5e3d787690fae1e2c37b8802a63b0e1c33e8792a6371a443d5531984464c5e47a889aa62b1ba4373862aa627459c49287f502fe4c463268434a61f071c08d81e2a61b1b7c3d792c7a22a4b1c40380fd07ae07a2985c44b0b094c2629e91a10f154c1e48a8964a60b191486993038c321d72980c0d50d7e3a1297fc49709a14bf638f875c81e302fc07852fb86ce1e3a97cc7c310454bde03b81c0a5eb10fc27951e1833a07028eacbaf12b12e1e049819b03752c2e2f391690aa61ca420991e0956b246490991e093cf2ad44f3859f16160b4c0f88b87033247540e052f38126066c1cf52f18ede1c9a8eac0a323a94bbe2e584cea5db013c975c651086d4ba621e914aa5c3174c2c4850f082a4a0a901c11700552fe621b864d099d2fde036825697e71a049004be5a56e1ff252ec7bd07a21ff24f4c7710f55279e52e8bf724062fcc9708bf9108614642c48ab513ce27a4974816724ce2c2c5f2817702fa07c45c38199175e00ac08a9274a5d32ad40dc80a305a54b9e05181b8a5c34b8452eca5d03fe2c2a970cab50b4a4b845c3819925b60b4a972c84b0f6e4b8e3b8881aa5c307c458552dfa35e059c96ec07703714b6e05181c0a5b30bbc39351e98ada47a293bc76d24ed4b5e346862aa35f484c48c91aea5ab19545f34de58666379419e52d38b060702968c90712454b3e0cc81c0a59b14048a55203956a168c58582d3015207040cc9202a59710fc29452c9890a104c29f52c7a22a240c3d786df1006158426f52c588261ca449252c387ee0792960c5c90ff94afe4838979101146f68de8540a57b013c21a52bb8bba05ac39b8540a57306943be83f706b54ade2e484d0a56b1df41fb8822a567018c05652b187ea4abe3e1881ca55b48642e752ab8d221e92954c57f0f554a9e024804309994a9624a862aa5471b0c24a84c885cf1de41738726a54316c4401529f8f5e1da4401529d875a173a42fc52f0916121c21d841310be437c29e529b808a02b294cc02103094a5e30c875aa52b1acc14a529388261332948c6af09de127a8ffc37323fd4a3e21f84f4a51b48643fc528b892e132a944c049086546be396867b235d4a1e32586d2a50b12542e741a1834e0682922d15f083a4912488d0e10a7924062568901122137d60d68df4a4cf174c3999266a50714fc86f891f0bf54a0626c870b24ff219c4a7527d82ba078a93dc19f005549e63b492778f5e201293ac1c903c549ce35f8710a4e3194421a526f892613ca936c43d09bd1d9637184de8ebf1d94308875ea4d718d485f52698ba620ec39692678bf649968708540956b2ad45855263833e05928c7c843231d05ce07c8173066949863238434a3c347843c5523b8d7e1c2a91cc0550caa08e28f0c56108b1477e33d88430f2545763db881aa297124426c510d864a09cc1ae50ff85ca0d5a87cc5b10fb9439e02984349bcf124c27a49738dc20f9c404496d8dbe13624b4c7750f51259e02280490aa501a60348584885310a449249618c9619343d1857f090506860d0802a91fb12b426c890311f9257e3a08de692b3167c91c44238a62108a4a6c6a70da9250e41791de92731db48f0492f8bde439a495c31b2475087e320821e924f082c8a5491b8c724572300c2150c0121661c190fe882f099487c420d841a2162171c209221908fe105823e841f083c17142e1841e0b8216fc20f05bd090e10582428483082c1204287841a0a1a146c20d05190a261068288851f0834147440b8816105a20cc40b0831106e205841a843b082410e42238412088a2a0c52f0a8114f6297853c84430824110421b8412086a48ac927122923ee49388fa801b2564006488d92b22232436c95910d923b64b488ec912725a44494901929a2402454c961115124664b0895e91ff25b447f48b792e622da46fc8df127123d646f88f4910b246c4424871923621c246ec94311b923464a188d0911f250c447460b92ce182a42bc96710ad22064b388808c1724ac3054917925e182a2b3c9170acd245648c856690bf) (q (ReplayFast.packedGroup 6 0x15f45c78c7528420e841ae9423058e34fc14e8d3d0df250e46a242c798ea508414b82e118ea50845c7857d0af60e841ae9423042a0a4c163941d066a33d414e8cf10e2e31bc33386f719dd31be12c82532896019c3228c8a8e2f17c43a38743109e352467d42e1971e15f42bd8c7528420e841ae821505260a4419f941d04b20bd410c826904ce0ccc19a829d053632946458c8f18fa31bc33386450c7600e4a2582230e2e0b82652c067008a094c30d8667005635fc6578d2702ae18ec01c88ad85be22b41114c75a2622e3e163941d05ea17042df85f10be60fe46b28ce9076a0a7414d8ce707fa2e3c1e3946d11aa2fd463a8ce51a7a329431d8039044531d665e8cbb287a505c63a826119b532f612c825b04d2099ca308cbd287a31e2673c2591a5e339c12d826904ce51846804ce984b234c4674825b04d2099c6814d658b8216fc14b83b49a9317c46a48847106e31aa6a4c5f118ce20c46314d1f8cda0942662c3cd01ae236643e88d8997301b41274cb585d61c9a5c7c5f10be6305c898946a858f0b1ca0e8259171e17bc2f883b10f92214416c883d198a36346af81431972074c37085ef0be230263718b6c971f1f242f785f10be6214416c8cb5198a30240a58b8f0a1235ea604ccc51abe050c65c81d317af07e458d42c797ae0b1c2e085bf18120ed265ac84128c530266a4829d1aca1f3ca1c8d68858f17bc2f88c09058e0aec1d88d1f053632d2a36c5f328da0f841f583e722622e62a36c5f10be651b45d583d922622e72a36c5ef0be20f7c0838c5a98132f5c2f885f3226251ac5c88c0907b6305aa35d469171a0f745c5546987c60fa46024d03a8c2340aa31c5f128c544c62e085bf2261518e4158c1697af2f5ca108297053a50e4a314c8b991609b41338cee9917322c1348c74a8cf01140575463a842507414e85f30be20fe4172857d0af60d7412c946304d2099c41e946697af508414e943917ad518ea318cfaa8cf360ca2e8c96a8cb019c1294bd797ae34baa31cce70f9e33c2a30c251049e199c0338c8aa8bf019c127545d80ce516e333825297af34f43e78d44976f17bc2f88bb7177217bc2f88bb70dc62f5a5dbc6e10dbe2edaa2cc12d01ad2f16095805b01012e0ea2c8b8307ca2f12a2cc3eb07ce2deaa2bc9a7233e28f2a2ac79b0eb5514e2268526a89f4554a1a541da89e15f42b5941d28a607c40fa81f7151a4b6c52354538afa17cc2b58adf03fa07fc55192db14ad513ea2782cf040207e42f99451840e28eaa27c5f303f2511aa26d35f01ad0b8644888c105c1512e129801f0c555126126835ca88f080456a544583f22b52a21c05d2859510613a8067287f19b4129543d8bde17cc0a38122a877017412254398b7e17c42d9885110a61d343fe5437825203caa1ac05f058a50b2a10c5f10be650841fc54338bde17c41d854318cc217bc2f886a70dd550be0d98080a85b197c121542b83e22d4aa14c6c70c55509e52b81ed148d50960f88b7ca84717bc2f886b30cda1bd2a10c5c10b7e0b941db541f835e2a0aa0ec5f316fa506e0f88af6a83319b44a84d598072086a65acd59196a17cc0ed81d307fa2b7aa0bc5ef0be6032403681268acb16943d54349861a0c447b24347869215941a35415836a06a2a09c03b0816446c06c5411806642faa07c07300da13d2a06c6ad053a458aa05c6a70cda13ac3775409807242faa03c47310c5501647a88729dd3501477483171e71501618082ff1db1500e372880689b710f428284daa8031b8c9ffc50909b94ff62c1881b103a19b41aa8256a7f71c841794eed9dda3bd47a8830520054e8e021814127453bb69fd8eed06223d029fdc2f905f63b72634c5130a12146463453f98d4e1b42929c83d24a54f2603281b527914fde2ce85e90e96249293cc82724f14ab62f592aca7eb11e43238049086d4fce321864b0f454fc62c885050bf54fbe0ae80c700554fb62c893eb8bae17ea9f4cac722be2b229ccc06d27314f9e2cb867b15694f9628486df27c2200c2ae85610bf64f8e96884d8a7c325e44bd8907098e13642ad85faa7bf167c04c817f03754f762c88519031d4f6e38d9112a7b31ea40df93d78092191c23c8434a7ab1ab4327829f0da93c9e33d89be9b9f37747a98f2704c2373a6eed3d504b6099c6ee53d59be609747cb53d39296248a9e8c5e90bd62f9a79ecf3d03b63a329e7c64d0ca21fda9e6c67d15f12ef633d8bbca79717ac36487faa793011405853c78286054427a53c5802200840c353c3801e006c0c353c18b26144c9dd53bf8c9e08d29ded04320961c0c82253bb90861e3a119c65304654ee699c8694824b17a43aa812512494d1e9a38790a76f09ec11853b580420632777d3b51dde3d2418a8ed69ddf0c4c1888eeea76b4024774831d1e714ece3278232a763012c0c64bf78cda2fda9d7c05300554eb62ea85faa757175428985faa753175428785faa74f047408d802aa74b013c9d1c0bf01e54e86394915ea73f014402a8552a73b186c31086eea737183c377539984ae1dec33688228b5b16b426c5393924a4e4c8b35397a1a21fea9cad167124a057c9c9c05303094e462dc85bb07694e3e21f84eb09154e363388256a71716040d184f52713126c0154b858b362e129c3c04b009e154a915d37324554e1690c87faa45748ac876d37303d2) (ReplayFast.packedGroup 6 0x16349845541911221e28f9c51123e554fe33e878caa7b1ad424f553ba0ce12ac73651ff8cf647faa9cc60d0ddd4516207914498370dfc1b98c1aaa534864a9452c590ee21aa3c9c91924261e4c9628458aa6f1df440d55358c861a4a4a0c41700ba2502a99c72d0fb5023e047802aaa630edc89883b4aa5f1dec411552d8eaa1b2c3fe552b8a06041ca63408f834209240478117088e01d2a94c7fb0ff21d1486855278c4e1d72a92c04d29cd4c0e3069302aa4740dc18b8f589dd33ba47a68fff060a3bcaa90c67104a953fe30694fe8f03186c31287812981547e9a98692a903186c207862108225202a8ec6150c3a1a52a8dc58d2379546605f951780c6047a96ac05525a954569e78430a77338349dc551380a208daa88c47f0d35543e112833caa1b02fc08f550b8efe1de486855098e3a1d743068780a6c3093c12880710ce137d630893608ab3085c17685589b8337046fa55078cf642925dec67d177949862389260aa0b057c1d951a98b1a46a2a81c4e50b9d540632686ab0da153fe30b86d0a9fb1f4485954fb8ade15c41ad54f98c1e187c3ae54f780c602aa6a4c653054a35226e0c1af03663702a7ac2a70dad03d614d80f4a9e719440278be68ad715ac2e754d18e42534277cc6110c3e1b426facdf51df153c624885010dca53be9f08808a9db14049d640f5818603d2a75c113240553a614883b4a9cf194c11b54e58c961d6aa71c44709f553863db87faa9bf17bc21f893aa9bb164c2ea87331221536e3968910a59712249658486a9b31ebc0c754d78c9a4d62a6ac43f28c14bee3b592faa9a709d403380ae9223143c20a89110bf55346329875c8f834fe43e086d0a99f17c43e18e1307694dd63079374a99b084419944238b36108aa65c967037546fe20491bf0fb1532637194c724fe1c42a63c6e326c553160078011023d530e3b587691879530620785330b0952fe0fc89a2a97b038c074802aa4af167c0bc9256a97707e44d054b9912a52de3218cf0a8a307e4a2854b5a08241642558e66a9670ba40b254b18ad215dc0dd4165832e0592a57c5690aee06f291fc56f247d52b60cd8074a957085c109835ca953122c24289cb8c8e2f9a4e4c9c9139600aa4d9c9b3135e00aa9e6c67b2799022e0c092e681130224000808a8f1b1e342ae8792a5b7067496d54a7833602540dd54a58a464a3aa51c77d0eee0bca2d7d115122616bc40253498bb64d2251ac1f9040e28d2a25c21328954f9641993e4a63b166498e518f8b22463a948c5b72521499e2c9926692c3190c4b051df8b22477aa31c6ad28c551a61f594689143191445053db85fa4f6a4b9c76d12e552860cf81e286930c541a4532187e64c828ffc59923fd523e2f8948ea873174ca1c54238ca2508a96bc7af25ad35fe13a8d7ea82b198444a53fd80e24ff29dbc06528294b0e02393b6a577069496151e387e2478a2c7c58f2575087e104821e923700ec48d47238e46187c30c86ef0e4a208a9adc33126b5473e2cd91cea93f0f441a5549d85d645d2402c76910094e2627c84f7088e4e22a4dd18d0a32248c4a58714927714c449d54998a0a10f426c54978b9e4a46065929086b31da41ac8bee91fb124447e5495867a0ccc390875aa92707242f987bd0bd6173aa48c19903822ebc8cf548f8a66103c2d2948d8ee21612816d0331cbe12ac81651e7881a103c30d86130b36479aa45c74d0fed415e82b948b061e0c647aa548ba066420c1898f60a0af415c7c0830b210552260518696a3cf120c24280a70d2938868f38e2104da09ac7ab54778a4a51daa43c40d0c4a184c2cf8553124a06043ae5485836a1612a41ceef1df60be477054818dda13eaa3fc27b04693f062e687fa9ef71b8c36f89f89c4338847e0825d1ef551f63b58367278317549e04ddd9bba3d4aa3dc1f113090e9e1d385cea8f31ef43fd54718efa51c2a3bc40d081e02942d18484945f51dc4238837145d51de50e88311449359613e8d64a8df20cc424862b108651baa3ac59d0aa551ce2d28533081e1dd4a38c19d0b0951be50e8a2528da17c42998771081e16942c28199197951b64cc81fd137551ae0d2835ea8c70a7436a50138e9a16948fb5007a00e404c7ab82ff2069404e17c82f71ec5401e7a390070616404aa30c113093613d2a1ed3f90da21aa440d54398b1217ea939c51724e5508e2a78436a5af20b487547df8d0e4b5a3ecc7d90b561f7a934c59324d150860649294a22f17ec88b8806a20f013c326910693ef07dc51b49f593ea27dc315541d8cce09c43249417846a003c1294d3f8afa15ac96d42c79a7e0b1c4f342a181860a829dfc217042a0eda923c6b70c55105e1058416a2630b941fc4d7f829a491a6bdc06701552a761028a9c9ad301349df4d658c923526026823498f3099c12d8c789a7f0b1c2f98d3d840234e60fc8ad69a63199c1284d2f807232ba645c6491915339643b80da991709fc023823498eb09e463a4c7f991631fc6724d279132340e438808098ff31fc1358d389a03021467ac871113133c630b86d499df0a0416d4ce98be22142673c1f715bd336e23f80ae997b277c0f889ba997700e405c8cafa89a088a652c66704a9323e0fe8aa298fb2e9420a8b9e98eb199c033825498df1a8c14742c7879e0b1a5c7c1f117191c5e0f88b5085c307f456842c78af6))) (q (ReplayFast.packedGroup 6 0x14245a552298a1231128dec49317f2050427a5185965a2cf45a6873306ce1dac2c685d32b5246f2500d5a5033a468cacf49fdab4a01840fc885f0f0615542cf91852b3e0294a3b852522be10749148729090a4a8c21f89fd1402284c4db85930ed60d9c28485d927754616ad2859f00c21e0c96d95672b3d43560f889b68f6715dc0cd91848a7f11142c2406183f2569c29f87b300c207e4a6e929a925b1a041be87908f6707e4ad385930baa018428785fb0a7e07e43d9892103e2246459e876b06ce463a29fc1f90a7e564a3dad5d916791ece0fc95a70baa07e4ad280610b3e4b6c29f87b30f6a50ac3b4850f125a0df4a0d492d8b2617ec49089192b1e1e423dac1f92b251ece2cf819d0a6217c43be8585087619ecad385930a1e17542fd89212426167c97b845e8e631b7c95f914a80c348f4030959e8b5f014c242406183f2569c0fc95590a7e567412c81f10baa530c2c985130bf6247449088c7222a24645a98b3d165a26e44da819507d20d9c4b990d525f616bc1a688090f6a1ecc3988061285a197c496559daab25672a78c5d529e1567e0fc937aaab3567cad2523d83f2569491e80a526f548f691e95caa69f164c2e98733269e5562ae5c1f92b4d48f691e95cb03e214fc0fc85132ba2059caea8b4caba34b9cad255cb83f2569429f923d2b964dec0f895a50b3e17542c9853f03f22cf459685130ed60d9c2fd891d1242240c48c87910cea4944ae855cba6864b6c9738c1f0b3e059cae59267188d48f691e959d83f207c42ea85932b3948f691e853f03e2144cad281b902ce07e4ae795d5a4ce2cb2ae7c1f9169948f6ad2819d0b3e1df429881f926f648f40f885d50b262d2c28985fb123a240cae7453f8a7e07e4ad395a510be57540fc81f10b2e175428785fb1242484c05180770aaa2d3420a95d708c15756ad2885f0aaa07e40dc81f12ba957665f98af6abaf1a0457b55d582ce2d249708b4ca403065c0bb81ba8a7f07c4ad2885f03f25734297858d16922d1c2ed8513014a168c9d691e1123a247c4908b3d1206437c48c81950ed6244c21d853f2401574e36f8b4a8a7f168c052858d0a7d48060fc885f2b4a02942d191e1167a2d242aa920115ee55fcaa695d19696573ea958b1a8a7f19d4ad5848925ce104c0b3853ea7831ca49e055cd8aaa2d32951c5eb0a4a029c8af841d0e8a121c34492a3264d0b2e16588bf1251572e28c8513188557262878c0aab8f19345f355c5ab8a2ab41be8abcab8b0dfc1c38bbaab8700cc31d8220ab83057cadfc051031955ee49e8242a407480c27a408faaf6023aa11c053284556f61248074870b0db41c28a8aab7715b427a52d38ade4b4aadcc5370b9d487e33d921eab6f154c9389166ab6b240c96655b38bd603b43679578ab631b0c3fe55af86f20e0c1c28aa8a96705dca595527aa9a044c86c54db8cfa4802984c36d06f22caa4b3c5a302fe259a97ed3d30e254b7e3a292d8a46f19f438951b9842e08541d74b0b8eb246e24b8c8f91245217e0fc871703e2536cad28b0b0b1a17740fc885f168e14648c6926925be248242fc58d0e5a177429280a50b4625c459e81950ed6217c33a91a32612160491b4b0b83f25694585929b83e22d32585c1f10f06536c94d859f03f2164c2eb92fd124224649099527167a1dac5a3867b0a32463c585836703022cb294dc5252535549e2cf922325b62cb457b872f2ab14bf62fd918d09fa2d1c94dcb8502fe06048af929b25fa1914a9352fd8b3e179c2988b85083a029497e8179090a15e48a280c1092e561aad6c97521be25bc8ca55ab8cfa2bdaad1c37d2449567e0ce91a2a9b707e4ad381f52b3e568c0fc81f1169a536c052851324d256a60b381b8ab4f07c45a454db8bae164c5a694db168d56960fa95a383f207c4546559fab3e07e43c1859303e2175c5a48b2d0e5e215428985fb123a247c490911512de24643eb92fb16a647b459e55a1a4ae00aaacfc1f103ea07e45468b490b26175c04592232b3b144c57b8b3d0bf6483633e876b06e248328e2c19507ca4712acdc64d0c962492ab1c43d020e1b8cab155998096061aacbc59906e61dac98355958a42379aac9c1f11659564616789e6ab1f1a04a0d558d83ea2b229bdc1f1168d46a61be937a921b49e448691a8ab1724d426855898dc60b2a3b2c43d0ec9561e292841d099545ce0379172aabb557429f558580c600aaac1c5a30a4a122a5f9c59717e556060198220a967072ca594bf997f2132aabfc09d2afb05f40dc557b8a425182abcc4930a42133aabbc635044555d62c081c0aae72a141128a82aae3190411143db87be0f6c58c556f80da047a974d38701e5259e2128967270e4e7c02b44ff89fe4ba28d4c5dd23514dee340878ca5371074052937a8317062c94d556d8a0e1c4aab5c41d0b3645140488484aad312c42e75567a2be1074052852524514bf62e485b922be107497e864b09914f8e21e850527c555962eb878f8b261e3aab1c71324fe137a273c4e70b0912b62f087dd0b6212b2ab0c85b0b09557e2558458aabb104c243555b90aa47b255dc36d06f20e1455d555986fa54faaabc67d0cf62f1aaaacc3106e22f1aaa9c77f24a955463be83f325f1553e3268430aa9b10fc29194a8aa97467c0dc554981524392aa3c6b9095d55163ab87470c55550e8e182caa613) (q (ReplayFast.packedGroup 6 0x5906b20964383f207c40fb8a46ac83590410081ff14ad5906a288adeac7f006400880ae8837053402190f682eb106c0ba563d8c7e0c7401e8220ac2300d4b088084ac7702f4145810d110a22cab1cc635044158361a1960cac6f096c11056358486001c14756338b9a07aa34cc6470d3158c6b158bceac5f06640e094912c5b05240e281e2ac5708045805629833604540f1528b814a168c2f3841d170a14944b3848502f24514072928a91e307fc1008a36883723c420d4ef19de20c44182900a9de33bf417c8ef0ac4f05640b84a35ac3e4b2c29649f7946a27dc55156259c161154836562388821222b10c3292181587e2d0852cac3b19143cb875cac37126427d561980360084090561797ee19b4091939d07621bbc469860f22ed4cc642493308e63140c39856158dbe57a2b09c5d30baa17645b0556590765592b08ccf5043d4d1e2c99346aacb1cbcab2560f87ea072495786f30b0650840f5560d927a2304a1d8607041d501631984550112501420553efa7de0792b05c5930cf646346df878aa7df07040de8063008a4fbab04c0472c0f192411b434d8ac60d32b02c5370a620632a65c59f02fe532aa89c3312a25580e02d802f02560212b00c633082e57fe20595fd91da227a80ac063015a4026008812092d7167c4b54f659eca3d2480a830b20113d96afe8f6505f240daafec2f705fe3d62af4c903222a57a2afdc23d059957e62d287a6abef00dc0eb80d69db302e406d43099db20c247ac55f58ce24c2a55dcabb183957ce3b68837031d3c6e78d905d06223e22af8c15d030957be29885350ec557b61f0933cabd7066493a55e989be13742b092a0a32f20248cb84e0abcf06640f44fb187ce08f47d855e58f86206aaf1cb2d03e22e52af0c02f0c5e12acaefc4550815577609491de9df73bcc77d83191db123a647481c529211ad635a8294abb7019c13a8252abb3069c1ad55d790663182aeac83d1829574641e8c3aab9b06743ba94aaab571a2c3429176aa030074011811e88531d3c2ce8428a98f140ca6352918b964a424b0c5a112c14d462c49350a36f072c8db495d8b12257296cc77925b112ce2599500a693162c9a454a78b46529aad4c1c529411f5e41387d6a8af2694a2b530d90524c328d7c58b235d4c4e2f49312a7bb20cc9ee538b833e4e2a553c58d154d2ad62cb8ab4a1bb46e486e55a7892a1adaacfc74b22bd56763908762a55315b49545593909229d2ac7c849106629e2ab3c27705b1558e3428441090555664248c5eaa4f194c3b154e38cfe526aa6ac7730f55533634287aa8ab30bbc2ac54c38f5e1f72a0dc5370a6a0bca8edc52523b54eee22a949aa69f20f4631533190663192991c833107a319a983c44509e931ae41e883318d548a624994e2a3f72ed40838bcaa2d31464914510d8b3a45a248bc775066a1e943d386490ae216841ae910d230d1cd62c491fa8e571cac39a89169837306c55e836715854bde29194d4a59303f426d52c1892e034295fc53326614a8e2eb87dca4070e0ca9f51fb8e524d428efc5190a3a29b28dec66b0ddd46de1768164a343085ca66518994ee155453951858a423ed624984f69a7f1b3c3fe4d358e664bea4b2c4cd099e153c96048f1911e23c24aec5d30a7924fe2f791b6926710ac2a94915a0ee1f44855485fa1b21a4a3dac57f00e91e4e47689328b4f124c28f92f4832318ac8779188811f1ccc8ee91a10f19018604781f92b2607c40fc895d2b4a0644051867b089a1e0c34d806115ee0df428c90430a4205245a58eaf020e2c6a0c8c08f12ba07e42d387b52ba206422d3c9150322023c4ae885f00c217acad281f90b3e495c973817f0a3207c44dd89b70b4e148424993790056039449f45a78b2e2cf45968b4b032a1dac33d8367087a1e4c98389210b4e463249fc11302a924560c8808f12ba56940fc92db25ce167c3dac16703e22cb45a6851924cd0646047895d00c256940fc893f0372059c0f88d3f0b3e07040c887830cf6113434d8597167a1ed4596876b06ce259428c90431a6a2454290843d169524fead281f912ba023c0f88af7033a24fc5968b4d0a320df439994391b7e477a489ce151ee209747da408f83e2023c42f95a500c215544ae859703f226ec59e8b4d136e06543b5852f0ba6463448e89211226246421d843d0f6a2d2c973957f0a42124ca3081772405023e0f895a5011e028c04c807710be01842aa895d0b2e11342f581f9169a2bdc2e986810a324634490921323f6117c5a5843b0a4246f2047c1f1011d27f633d949a811f56940dc817d02ee059c0ce92d323c215b442f80610aaa25742cb85eb03f21e0c5a685d30cf614648c6891f21be1504394808f230a27f28d8c6e3163546162908b4b0a322802047c9bb2956023c5a58a01aac62c6a4fec519089a1a6c57b90a52086385442982670f6e3dc4a4d832b23612576500895d2b3e569405289fd03f207c48c24d3f965a2d349a78af692bb07c4ad2959f014a168c90091e110be0184292947713fa07e4ae68b3d136e174c0ca92a302ce05f44ae8d3f234615dc2c0819b09164c8c0158689092e039495680c702a925763b5858d0a5e2bdcad5837129b64c1c4ae843b21be4b22951c58d136e02942d191e1167a4804292947725ce529c8f48af7090a536c21089650056131ca939439247b) (ReplayFast.packedGroup 6 0x4afa50ac7531eb1271e50a8201138d520e2cf8552a57f17cc0e492be9eb3167cb8843059dde520c17d83051eb1582613f9608ae731dd42f981a529815cde2e285bf0b0948862c892209f8316ec7e0573598b61b8c60b573383e22eaab97d72f18d54d369a687faae5f211cb9757318bd22492b97c83b18cd5cb63ba877d10a50cae39d914c846301441958230ae570c4cac05729827a115c0445227a1c6168c9135727852e51fab92c4bb01e540260c6800f201146ae0c091aaa4931cdc9a84ef3904e49226ded7251de606cc6de5725835e06b46f757238e460bcab90c67d0a124d1ab8fc199262d4d062f5893e961f4fc421e9340960f2c544f38b0f07c22c1a587ce1916125bdc58389730dc225e44838205150a57ac07e8119161e142426f84dd0ab616c42d495f2ae3b142436f9662ae370f5c9bf571987ce53c2b8bc1e30b9645bab8ac74b0ff14516245848708424512173c74705cd250e1f08942ae27172c26457118302155ab87d66f05da29ca589cb1313cd5c363b696b496270804589570b80a6498293fd27f22955c260c096c4ae0f03f48dd57058152070a8aad155282157d63539539129908e69cf823897c72f8cafa570383fe293a9b4c53726d15c063ba8584adff09e4a2e4f8f9f3a3c7c1838f8eac431c84b1046b78b721adab7ec19d28ca0702196c19b038108ce1968232adf7478412851258f7244946fa53af814a468c04a81b9032e4ebaaefc0352bbd56ae3b885a12b561eaab7cc58b0a815bde42489e6adeb59f46eb56f38a4a133a996c7712caa4cb440e56f184a2347c3bd915caddf0adc02f91050212221445252878d4e4a1ab76c86d01015bae25d9260add3054425d80f6adcf191c95e56e590d20202b71c59f12495b8691f856481e3010c0a680f0adbf24f449b887328761a0c1b98086ac1b0564b06518784ee461ab6ec44d09764af21a9c0bf06a55b6e2f88852a8ff011ca3f56d980924c42b6bc4a5027229ea9b5c68326d6021a98bc0a3038527a642589e8a57716843ba931a8833190420c9317043d4ad695d85cd25695b5693d8584acc7598ca1c48058eda5b4226dc8310b261414b6a84db1206241c48e89790bf616ac40256d58b261da42d885a9031d5b4e3b496d0a4931cb43b4924885cf1ee417356d1a7e21b9448e8903222a4a869509498ad9f17ac367965cad9b17a4298917d0e964fdc3fa805317d64c42b65c5a123e95b263b892aea53b0eac94e56c78ee24ac2b62c75322195b0e3b89164ad8305ec8b356bf8bd2173ab5ec5a511d15aee04e81bead731d4c4b556b7a6a61a5ab16c199175e58b48cf56b5906e0f84a7856698b421eaaac3c5d50a0259a2ab5c197225d2e16b5a85cb0b7614945c2958725160574af880e52ad605eab5ac5cb0b76149421080eb09952f962f586cf17c95ace2d0848aad6312ec9d256af89d60ec2a89c6532a255ab62c2846d03815aae10b821306ad577e31995dead5307243e183f50769083e00580070686083c3038244ad4f04dca175153826e454ab1ac65f0d4a0ae4b1a4605927a2ffc8828605124d5a967f28fa7056e3ad2792d6a51e4a099448956a5843209ac4894db39b663b0a75fce2b216a115484e4db39b66115475f552f84a2347ca9756a387ea4732b50c6430da1546e8438feb05723eb2399c7332a352fee2ee872d17f51c96a0d90c10e4a173ab4fc0a921c55a7637182ccad37065c0bb912ea69f210c9a756998a52457c295502585f24092b4bc01d00460482b4ac28103715a4e0cc81e286370c6c20440cb81960482b48d11b01bd5a3e22a9412a8e317c4a38568d833601a2657c0b9025a32bab45c4ab282532be31d8caeab0318fcac051bd8b0a1abc8de47b3832e1ecaa81c1df2a055a261f89110ad0f198c9a990f5086e167434d46098d2e1a543ba8608ad0b5a14865d0cb20de1bdc8385685a0e641ec3829080ad07050c0f1565f8b3a17a4b2f5681a0723d9c12d8faca4fb06640e09491028e49f2b3fc1c703c553f6a7e90b68f0b59fc3c4878520f959fe844878720fd59f613382611e41548e33086a728dd4ee67d2825b1eb94c66020931908153bee3db93b892573bec4959522acf70c6479c430386063d927ffcfff05fa0c4c79d4fff9e9a0c1c7ff567984fa45faa74c27d0d2d2316015912929d122b62d2931a8e8718ac34a90ef0e860bac9784793806218c422a853b08321e4c3414005800a22bc1468003001622b2002cbf5118a0012b3bc0332876455485f52c385464b0ab3ac63b281159ce481911522961584401567190661da4b054a738eea0d6a527ca4f14e559be8939259008a0632b36c60d0cce1d8c3d451c586c64712b35c27728b544b63d7912cacd31b9424893e12805599e46985cd2575579e942862aa7df4fbcaf350fd8eea43f2b32c07304a5293e1008a4eacc757a448e5661877e0d84204565f8ff21e943d38663243102560cd809521c559763de83d30ff5596e32187a4acb31ebc4148802acaf039c077802aa23f447c49356558ee22082b29c815076159463338950a48f14cc29a85c30b8a491a39ec63d0e7944fe323843692a711c4218473d8a7644fc4a9873cac9f11a434d564d82a203da998c8432661592e0ce85a32aa55926351828c84ab233c12a80710b091a6623c8698a89f513c1105647a4ea0fe2b22c847268d))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c6658d2129de58f468d889922b2431411f82c1197e0b5c09481472ea231ea862c53100be017465f8c7b27ea561468a8c9f09564312ba9c5c70b8a0eec1da5585808614cc29b80bf2b0927ee1a189fa8ad715a42b5575184ba00cc18881b11a4e58daba7c5e7099d5d36b068868ae97135ca1a88a5110a0432812c31320495d262558d6a96f70e0c1b68b7aae8f192caf7573d87022efab9dc60d0c1e1bb2b9cc4a71ad95cbe3c188312e5d5cae1a48393060946762c5919cadaf059c9a44ee18a26147453d4e799dc239e484b84a721353ffe22996d689db17bc2b984ed0b9d3d962e184f29e0f412c83b830f21613b8677090ab094a3a12770c4a309563a02495c0c9023d0d264958ee106923b6c1898f0686070c0c7ff8f64acf706741ae4303860659ea36dc6ed11e61b6a770c92b06920c2c1878ee0acef00cc10d8cf5010d59ce32f9676ac7717fc1464c8f843e323c83543c989564772106c23f07920832b0ec6a50572510c1e4828e874f0ea41d35617805e585609c8084ac17214c428879b0ff958060af818691e308144788207146557ce22891dcabdb3acc7f18fa510c23d7298fc1c9263d27c698a92e488f7175c2c9847b104d27b64f689f0ab8b02fc0a284eb00da048239ec03f0e7956be15f963a995f00e465755a5806a5802a02c035280954f61099616aa33210cb0551dd808247725e2c02f178910660208418a21720d4af643098baa0c2214fc29f221553c6133972aa9df1a9c8a654ed828a5ac294fc1412a310b8e18b82e2904f209c94f54818e3a587296fc7c525bd4a46a4086ea9ad3170c9484d65854a3592158c2b11ad15326067953c8d6b033c35a44298bce10a24b2c5e912c94c4e28194c8a35f20e48d752378b3e4c4a496c597125927f642189fc908b211491b54cf839a533a901c845240534d62c68d34a5bf1de496f5487ab5e5712a3bc71327a650e2a3ac7730cce159296cc7c525b14dc60d88086a6c71a8c05d88eb25a32ffc14651dd8c824dc410f512da1663e0c1358e289ef7169442a4c8f8c7642fa517ca2f26be59d2517c039094e04bc06d4a2d902a5aba515cf5304ca3c7a513c425084217b2499c5e7126528262f985cf0aee0792502c2150022009406490ec940718eca0849f9910221d24fac1af07112796579823d1655275e5d489c7974a1cb45d349abab4a26ac56f8205150126ae1008c8e933720fc1f0912c921f16244874781a14a42ac37b90ae8dd726cc37546f580c25902375c9d70dd617cc3c1899b0dea26ac3c0946c93571bd44cd85f30dd61e0cacb87818332167c70c8780932717a47ac46f59336264c3758783138e005c31086250052009430d8613003e27d4427875b13ca27e410089d313921cb44d586e50dea42f24ffc6e507c220224fcc9c70dd6264c4cd89f513ca18943c186130eb6213c310861b1432288439686f513e21b9485e49f59336264c3758593138e1044299949313ea28444dd8a19144a53b43b4891f21be47744ff91e314065c644f849f5882214cca49899b2e7a521c3758769138e5ad44f6c20113552796b9e8a2493371bac3c1899b133f464c2c188552561266e20885332926266ca438a1093370fd49bf8993138e1bac2c994ed123a240c28080fd26c61b74401c80322e1264e3758783104a28bc4bfd2b11007160c8c946eb943a4a84503880313ea25fc4e386210c361bac7bd89f90c36007c70c8a0904ae08144cf971f13ca0da411e8f9a92ff27d45124803943a25fc503899b138e267428085d50922264c401876d132b1b7ca774803900638644f6499387ae200c28085d526fe472c4c980fd0b2a17ecb0a891c900714042ea86e510061ebc4f994f12da20f5c1f3937f01fa57a4b31891d144e53b42d085952e72472c4ca49f38a0217542ae85610bf64b448a5499b938e51d470c8a0513ea27cc51686e507ce1db4a3b8a2b101225e44bd8907098e17ec2ad859509be266ca3dc0fd2bd551de41b8a10a8eb14244e353e581fa57a2515c5d10b56175c7ac8a2aa7c3029487248038baa12449f09673100624742ae85faa5434a844c8539d8b4212224c8c98d040226124c4c5d509221ebc9f2497f943a4a844c8897f28f626224bfc991004a007cb9d897ea54307fc10389ba94631db436f92a09453179ca3a49919322281e4d989d7934608044ef49b383e207e44dd499d8c4a18a631486130c42186ca374991938e1044299949313ea5d1c70c8991140626444dd8a2513e21db4b9f96d103fa2664a3b8a0c93233864b9f84110a66524c00b8029004a007c4ce82010a12275c4d989ab07ba1db43d796d12be626fc2ca9477132127d63b8939d22e12676b9f86210c4a186c30989d3140e27d40fe899d2e2251dc518880514515d1eba38837108228c2ba3ca211056289250ec9cf04022872b9dc1212bd5561e26393aa945728acac38a30ac67168ca385597840a5cea27fd3ab25a213fa0c9c1932b2d521e10089c29ddf179ca4349118a66103c2cf947091a70fdc46981a52c650c262c48910860b0c1477782fd060e0c224bfc97f03fa2612b3dcf652e8a59ec7ff57459eca0c3c7ff4a27881a289c9fb8a28ae7f175cb9f574386d21022ba0c207149d5cfe2ec85d3257d5cf610089d6ae7708044c857118332523a95fc40d002e00a4012801f13924fdc4e94f598f7a) (q (ReplayFast.packedGroup 6 0x10048fd4603848207640d78d110012000467e825904ea09dc63d8d19006658e444c86ff0dee21f44388d171a36180c65f805b072306cc1c8460382960b5cab782ad016e454c64f4241800233f42b985c30dba090427d91571a3213cc0a581af1a2215dc2b4838904ea31ec37b8d1b05ae070415684010366327c09b8a368713052c16c4241848206bc68884012e6a0e24b548b8c87131b8cb548ba284831b740d78d11000233f42e185730aee15a412084fb09e6052c16c840104ea31ec0e081b30dc22ada120c6e10dbe06bc6888401181d06be0d7824100960aa42988537030e0b5c2bb8569029a0702120c1af0b8e15dca5782412d0626aa120c1af05520b5a0d7c1af001215dc2b48c9f0072090463d826707123464b1c889910e2181c66581bf0362327c5e28cbf1996073c09b97290c0628ca303cd1918f615d42bb8569065e34843d48787079232fc0e0813703665ca451c86038296345a1c4c24118f6099c64f8039035e00240008cfd22ae32fc02d80b907120f260d98bc487130824434886b11260884ac086031a42215c191832f1a1a05646654241800233f403382750712000467e81af04ea019c10985c70b8614cc29b8241065e011401583c922ae03421e4cd210aea15a468c87a90f0e58c2120cc9f199652bc0e7941e847f11545ea41af847e332c0d7823f295e000467e824118f6019c004827515520e26134945b1a31090611f8ccb0012000467e85770ad201dc13381b1037e2aa412082771a4215d42b48d190f521e1c5604241801215a411f857700ee06fc66581b104ce00f40008cfd03de346cae1889910e2090464f8389197e016c1c8c13101010e2603b82130a6614dc2b9856900da02fc015804f1a2a455c68c848908aa2afa120c00904ce07bc68d95c3113221c411f8ccb0362000467e80d3178a32fc12091570ca2346438195ef0fd6348a120cd150c82002464f803904ce088444c9159000233f468d95e122ae346211fc531031215dc2b48537031a01140e0400985ea0c2c188831305f234446658d211a1a002468c82690482327c29b91391412345411f8c7a8483012cb02423f83de346c0048d1908aa0f220f7c7f32e8d002629a864503de57bc69183d32ded0006000800906160be468883931a19002612d85310482226443880090c8218ec31f86351a2a346c6908d19220e4fd464f8c7b0072017409b8085010211340d8942319950026120889910e2225c46b88d10002096c10c85350a6e15dc2b4823f1a2a01043038c9f00120cfc1a18d0d042e0bcc1c98d110712561463d805d038210040d98087072211543c18d190a6214dc1e387c92b3237921c4c607193e0e240a6838904b6090411f8d15008232fca278d1d000200241a18d0d067e0e4c688889711a210042e3857703c627d44518d230aea15a468c87ab0f121fb452c49f5902a591a451c28105b10e26120823f1a2a010465f805f113221c463d813104b650ba004c607193e090411f8d15008222644388891118224f412d83891a2200244518c7b00ba0aa416b812902a202142298d1691470aa40a68cee8013346432e925f2876002402f8c7b197e561410b82df1a190e263038c9f0482225c468825b0a6214dc20089f50712332c0d595988c0f00041208891118208fc68a80410c0e225c44788a311ae10045f449f5880227d2504c5310a6e0114194818c914734444518d21072634345048ccb035e073cb134a09808a0cbcb0248a39a220e4c9ed8d0c8c0f090411f8d1500822264438825b222631ea11fc89b11be2264438825b043214c429b8607193e00e450488a3225631ec02e81372ea2020411f8ccaa25714d429893f51a3219748958d17218a113434187090e0a1e0c3c38d231a3634843f394e4a18b170c29885b5218944ae68885c50a6216d4239843325d612e46908d1b05662ec63fe87d11625228e44c88710c0e327c50480010a62228c8958c7b27ea11cc9448d19086e12e4306860f1a361c0c69186f717623472895c03904b6444e02e96a6941301240298c7b1996017409b97509147181c64f803904b6345c451804900a631ec665805d02725d42451cd17193e226c46f889910e2170c29885b51146346432e8a09089a43165fc843294131a0c38487050dfe1e1c6918d1b1a3a34843f5864b055644aa451c53127ea44fc63d844d00ba5852303c89b11be2264438825b0a62013c4518d170c0e34649fa913f18f61134019805d0366021a451c04f0a625bac25d8d1929e610cc32e8d21089a1e1c34146078a62441c3828d1a8483096c10e825b0a62228a000c25b047614c42ba857706be0904000889f1126181c451c6410c76345468d91071ab2327a303c0011146234444f88930aea15dc11d835f0482344c1a2825b0a6214dcb1b802d007a332c1ff8389047f06ac0c340018aea15dc11d835f0482344c1a2825b0a6208fc46088910002497c1228d190bfa58dc02080331a2a4fd463d400184b614c4000805d2c6e58e463d8641064334649fa8d1484830bd417c941b1a1908fe68981f31a3a0d142ba857704760d7c12d85c70b8a170c2da823f048250ec1608c7b197e051c504929f234e0ffc64f8d170276299a11fd7531a22181c11f91131a1908fe32e8d190bfa344c0f98d1d068a15d42bb823b06be096c29a8537042e0bcc190832307a2) (ReplayFast.packedGroup 6 0x4f449fc4cfd8c8e43d42c286930b3a10dcaa794c503be2faa66ec5e72499332e32494e8998b01ac8844cbf8c9209f434a4c9f908621246094c8b9d0204dc70e4c7b8b421212635c7fb0bd603ca620c25d2c2130fe42495d4985b4e4c0c447cb9c12382c3e58e04953f07c40fe8a9e93b707c44ed4be981da133a5ecc52109e52f569af80da97733d6c17d8f4a976305fc0dc49319262375a5c0c24b06bd05a60b7816915992de6008929896c707c45d34b3f833258a49254abf8dea2b7a558c16b16992aa63238645124929660fc8ada9473080456d493192623e9a519d19f037526c649a892492ab0144b034953856e0afc7d54937840e294a498c26b1e412356663825d199108fe11f97491ae521ee5dc83e916f11fce29a853128a91e4e32389528e73334c6c2853b1ad91c6e2e185310b6a4b541e08471099d18c60d589aa8c071f446c74533879e279a269d15b18dd0f3601c8037198d0c8629885730ad2571caa78049091508fe2529738846735cc3e88d7684632e0406d420b84022cfa0acc1c11411003629885730ad2122424584bb25a900060068c7b00023374105827119fa017413e8d1902b2089412c82a5193e00bc1538d1b0546171c2e285350a6214dc1db813705e60cfc92f889f114a23b443895e1010a345422683c08417000466e8159054e346c1518d110b8a16d4687820b1a421ff43e8823108022f42118c00119ba05641518d11054e346c1058d210fa2343c187800d18f60a9464f802f0422170c2ba85770ad209841368cfd1a32455c3338649197e491c09580b9230e1a543d38d3104a6003c11b82311a260d6c1fd8325198a075c665423185b22054a5283b08417343c0068c7b000233740ac82a5193e00bc1518d110aee15a4a898ccb037e0c340eb81b1151255cc193826104da343467e8d192c4e455c4478cbf10f604ac3f94159801a31ec0008cdd0aee15a4105935b199608c41198d491a22327c0eb8d0f037e06c40ac8a828463003463d800119ba082c9ad8ccb00620964138827d19fa343c68c805d0cba08c468a845526e221a449e8245067e0d0c2698d0c846301740008cdd26b6332c0188531078248e422682f5064e4dc4ba68d0c841700340008cdd0b8a14c42b985750b6a15a4690820b04620964138827d19fa343c68c87a90c621e1c11f92d5078219542458c41097234445d88d1a847f346432e8c7b00ba000466e85730ad23454244803508aa1a0c4988937127a21c4122808706ca0d0c61483251a1908c60008cdd00a2348463d85730aea15a45fe82351a2a343c3248d190f5212243c3826d047d082e687800d18f6332c018800119ba14c42bb8569036206fc105825904e209f467e8d1900ba197431887870f2634541e0844d26d5082e0068c7b0362000466e853117fa345429d8ab102b309841368cfd283a3462006c00d00c6000466e804704f6051c05594af00023374023800d00c609ec0a380af0422561464f8d0f0b8a16d4a898d2102b20a8c1538d110ffa346c18787d10802074cb028637079a294c19288d5027634344aa8d170e3611fc301873882b3000466e827b001a544c69082112b0a327c68785c30aea16d42b4947f19162ff4118864f1a321ea468a84d11a22346c3c384ab03a62d8a006cd0f0002337413d85c50aea16d42b4800d2a2634840ac947f191608c4306864f1a321ea468887fd1a361e1c3e88bdb04c6519467e41598002337413d800d2a26348468780470422171c2e285c30a6614c429b85b5054a0a8c15380d11a221ff468d802b061e1f440338a3319fa346c64f8d0f000233742e185750aee16d468a84d1095630b4192835d1a1a0d0c61f400d997e343c0008cdd008e09ec10885c70b8614cc29885370aea15dc6658a39054a0a8c1538c9f01a2344468d80b9006e075c015805900ce33f4105832129ce0c9c1ae8d0d0686056457a89b1001a098c43c8d1901be4fd42558d148643346c68885c50a6216d469087fd0fa22c0c5b782630a760c8251ccccb1a1e000466e804704f614c42ba856928fe322c5fe86531a32345469087a90a761e1c5ec826319fa52bc1204a33a5aa0f0423984ce941314c429b818693eb0124ae347f3817257da3f5c44d0165181e0a593368013198400440018002343a120c5330a6e084c033802b0b8e170c6bf80ab028e034210cd72f18d506be22a95a4801314d42998643264900060d78d110802000467e82411a3a510463d866d042614d429985730aea15a400486a70c56190c325864d1a3234843d48d1509121e1c22a8c488013000467e82411a3a510463d8267006606bc68880090436225c46b8219078d100e0988084843315cc2e18403043206bc68889e705664f1c0008cfd04823474a208c7b04ce559c68c80330012086c44c91591a361f4469085310e0a1afc68b95df1a2a12eca794403800233f41208d1d288231ec133866d035e34442e285b50c0e348c20187ed1a361fecb7b87cf17a20b3c3f547ed8d4e1bba3f5cd231a2217142da8d1b0ff61f3c60a8c5914ee040ca9e8cbe8c0f090468e81af0b8e17141d888150769180e3c38d188483000467e86030482455c68c83890dfe345a120c60304821b740d78d11000233f42e18573197e13ec3f58d190cce519463d82670c0d1fae2b985c30dba13ec65f8603048206bc68882690c0f))) (q (ReplayFast.packedGroup 6 0x16ec152958a97070944129877d2bb121ee5c1887b176533ae2e4881709f5333e2f3859d1249332629286cf0999331e73d81cf1e1932ce1b39224995b07e457b4cab83ee07fc56a4ca38b464942650c5230ddd3276b0c90089937172c2dd80eb0a420464265804902a9324e24992169923144c91d4c8d8f6e212c3fd4c898f860ee25f1cbe306b9321633d851b0e2527de17c82fd1f1112a64fb8203095131de0c49601066931c614a86b5039a173a636caf507062d0a562c0fb22020e041b48ac497ab525c0f54a098402081c51f48d58d92134244ec375081112a64fb8205284d0f361fa931e8647018c275814902b10c8619394e683df18e401d840a82b3032409040fb81f62ab48808ab281f703ec5e08373179d03ee1b59101178500b632782a728fe12e446a40098b0a170c29885b50296051c0a184a9005a002464d92d511aa133a004c143028e31b40a585c30a6214dc2da81590012431468480fb089a122c26782ab22ae329c64e818700ba097464c81ad062e59da004c143028e31b40a58129002a014c64c81ad03de0024658832119561c1465643218c76455c64e805d2ea2328a004c009064107be0a1814718da014c64c81ad0b6a00540a58cab0252170c2678421001232b422b8a8f04022b1a004d40d000200cc8ab8009193a32cc02e825d0572020444e944281f7050c0a38c6d0066052c09485c30b6a4314684844d0916133c8ab8c9d00ba0974042886910d6224c5048c99035a58f465b81ef01f6329a0f7c1ef19460bd4191960d194105660a381c0805b12a42c28147005a0f340298158879b14c40a581470286170c2da84cf11aa06ec1e648d5854e0f045fe827d09150f362da81430296170c267940d000202ec250814702520f3446a9157091631c463b8cc717aa334263bc3cd017631dc6428bd597aa31ca642cceb1a3a06b46464c779ae206b40e78519151d31ce31a826b217d31c61e680bb18e631c464480db10f22fd4abb82f5062e0c7464081ef192523561e685b50286052c2e184cf281a000405d84a1028e04a446a8c7318e231dc0e780db10f221d45fa8bff1a9232446428c890c6a097c85f4c85801219844c787ed03ea04644d048d58b6a050c0a585c3099e503400081470252321446a90c5091619843f68119135523561e6940d000202ec250801508420024664805d19e60f3405d8ccf11aa334422b80db258a585a679c1ad039e2a3c06c851910f23c94b764cc99992341468381ad039e323622b8a8e990b12849378c851a1633246b981ad1a45321602e83cd0176036c43c887510da2ffc6a48cf319aa09740d68080805b12a42c2814b0286051c684801500a606ec016853125aa051c0a58c8d0002321419091570012144c6904d739a3a073c6388cd51bca3322642c14702963212646c14702965034642cc85191a06b40e7814b0b8e26ac0f28119151a348c28988491aea594c6bc4c8d99a6129c6674c85990a129c6464d23950e1b8c549402d8b0a00b42544cd996922c361028a90805b050c0a581471a12014c0dd802d02523364586887901c2171c4d581cf03a607941ca8ccc9a3b073c6634b0d99b250340a1814b028e342402981bb005a14c496a812917ea21b45868d7308621834307864722c60b3c4a88d231c1234726b9c53125aa113424591571a4601747048d72961b31cc6468c7105c6073c6408299161933660a1814b028e34240168129000202ec06d887517fe3362684c5312952431266cc1290296051c0008d8501763364b248c8c99b304a40a3853125aa00040a58d85017600bc06d887917ea21b46848d1d22ae191c66c843126b201742268d73998e06b40414d1d99d6122c68e8cec9a13052c0a381290a6259246b98e091a12455c2458d7d1a3b115c68e4e0980ba097404290bf089a18b42184d85817614c496a95c72a9e535c1908015005a11340dd91570012036c43c887510da2ffc6918d49192233cc6b5c05d04ba02126a4c6a505720a3a691cc77199206b40e78a909a4332146758d751bca3412678c60d19e12abe13282b9128112a60a3814b0b0a348c6428d6b1a42050c2e185b5099612142548d1b08aa35c40a3814b190a455c682805d1ad600ec0a185c30b6a132c24281291b0a35d47048d73155e096413e8d4919d52abe64281c11a6606cc1308aae9c13455c682940d0002379467582a7296e332a6f2c0bb04ba58726c2c05d025219846658ceb04ba35246b98643129a35de16786969a9359d444c887d10e2038458ec1fd010112a60a3814b0b0a348c6b58d210286170c2da84cb090a5cdc11f84a90956051c0a58c850a6a14c458e8455082a526c6b888251092575c3218a172a46206a58ec14b0b8e35dc0f281191a922c745054d779ada07e4570c20115c135b69bd8b9e9a93051c0a58c850b8e079408c8b1d181631143718d752bea1fb400482cf054e19b47928bc6963b21241008d792ca635d45ab86e31639348e2c281430296170c2da84cb028e121428c8d1c9a43050c0a585c30b6a132c0a38485195631b465484531a3b144c68dcc4304022d5268cc73f0e4d345e36789f49a2b17ac2674941805e2502689c1432705344632390f50b0a1a4c687c59d086d34360f88b1a99fb179c49f4cc58b3a1612063c6610d4e1bb440c88172862191c67e81e1198a531406385cf17d6) (q (ReplayFast.packedGroup 6 0x14fab07d1cf0c5513a62748584946706645d78a32a3ab06648ea52eb881e104497555d7a06a3f4415f8eaa913b0f64416889d25ad4006894959a973b40f47a7830720012aa62ce85e90e961dd43d48aa92b9a4fdc206917d25be0f4c1de86f121ce1a148684b9197162e745c84a158b4a1d4c0c09709142a06e491f95d6abb31d4caec55f782fe24ca11cc5e72b4e50a411c556d8dc655b2aecd1d72bb157a621f8c7aabcf586486b55e18b3a1d4cb605577839217ccabb55d98ea6060450a9709073e4f5c3d253d98b3a1d4c0c093d91429575e9eb87a8a7b35c249ec55778eea55da037c06f09e20562ae1c6712b3714c421485e7250b43bcaf34a5d8ee645e48779284901719ac2c24557884a155a3fac99307a21d4c0e485310be61ef452e85e927ee2fac378473b8dca27ccb5a44238e9617a429885f303921ef4ae187f90fea0f4c39d8422893f06645d785f303921ef4a3496290b9e202c24f4a5d8f7a07241e893bf0be617a40e4853122fa4fdc029874b0b3a556452e93110e76566c8bc862b2bab1a143d44959ab9a51cc4ac4c2b8a1230aaae7c4f50dd54aae35f92aaab8717cc0e487bd2d9956962ce874b23ed2f863ba8be0aac71494ab155998e761b4aa24c293052218ac015877f28912e2e1f08b8a94bf0f841ee8a5eaa9f06642f9930f2322553c015558b8b6a170c26849ff8eda27faac2d06f1eba097c7d25577a376032c2c25469823257aa9a5c3e1106a51a2454c1990be61694a4888a9038a4d2aa34c97306c2486a5cec3df07b22e725c5c3dd28d22e2a0dfc775033a06faab9c0ed17c9557e0cd808d038155663de876f05d634628a8c5eb22a1553ea0f968ca54b50a426684cf083e4a925f1c5850ce25992454c1990b4a1dd445491272cde47e429b815f17c544f63238696990f1e9c89e87aa913b321c44e553d847a3f22a79ce19135553a632191868d8717ac361842d099150a63669428a9cb051c9bf54c5852a004411a54b784ee51ae3be83f728d5525e3be83f710415156330939b12ad3c1ea2a9170904320847838822a9130fd43795485a56251561fa858303d150c61fa81c907710ce6021963f01e5061e0c38338a6e318649b85427a2ee4b8aa0fc5c703c550767d387031f514ffe1e982d2a7b7054c26653b58ee22094958537b8b421e8a9b8c61f0ddd461608c9184a6db0464aca536b8cfe1c4a99bc5ed292d4c963719498a63f144c38952ab8a261c428c8d30f023a00aa87cc76922153c1e3db88549a0b0fd49bf4c5d8ac2557a2d6c711128a251c481896f21f213720c9c76b06e619ec2839191087a256c0c989030b59313e33e900a988f187431186ee98474fcca1e4a198eda5c6249cc5c90b960eca45ec5b70b921fe245cc205152922a62f995cd28e65af20dfc5a50f5206fcb7f835e90cf16e42e484ca9017188c01545638a421332270c0a5291109be1378f0709c2573c2b144e1969a13841038b23169a212452781f915ce57ac5f6811916e2214c5b383b10dc21f76284814b215d13865a6974116462d045a684e107b21b841a38979117607e457395eb2e3e03f4afd8afe8ac7386457344e196e22fb40fc8ae6868f20cc4b9426f9e0e07c413782011c322e92137c26f068d0ef61e98d04868f08046088ba5068e2fb463043478bb25c0c62e8831186e1dacaf5811918aa5b448fc8c4684df09bc1008a1714322e94b5e970284df138410085d9186e30445d28c23077a2fb462f8c4f18c221441f3876d24ee1ebc4ba897712f64f744b788a91192131c6238bef0fba1ca413792ab179909be11e83630abe0d1c2fd83070e0a09ba270c201186e30445d28c232d463184b81876d07ce5c7caf58bcd01fa04641b1823d18aa1b9416688bd117222ec43388c912f224e440585630b6213821dec3bd0786317a975c4fb0dd543f60ce90fd2e1d4ad641291ed26614a7e28495e8a5331dc4411455181ca154294bc57703d13c1e7839297040a2d3294bc1fd1e0f2a541008acc9bab1b7c9ff4ca3ac1e5aa2627c83d2ab12ac65588c4e96c33c1c83b904b06160c347bb95131e212ac61008b6093f7029465144ed84be3752065c06f0ae6173c27680ca815b0be44fd401d802a00742d285a1015905a60b48ab11519492e7058f6704d641fa91dcddb0fed3e767e882b71d5530966128ac09bf337e41328f9c955748ec1bb8361155548ee5e0836515593096a43837706ea2aca560d48715825cf461252258b760eda805c76b268d27de4fb900b1e960c4c81449f793ee3d6c183905ca42f1ef41db51fb8b6e16ec068519d861621828c0c40f082213cc375511985d244628b5d1630c55176e2ed919ca2c717a43dc87450ff1456e00a8027030e46828a9c5312d7d44fe0db9605290944ae00d800f0319441e2cf9106a23b45e43d3511390664eaa884c5930bf5441e2f4923904725cc2778c6a722d5134e05d84d32ce92ee67788bb91dc5440600893b499bf0bf466f5009808a061278dcf1b20120c4c18a8ee2a0133bf418e8f5a9f1316948c04e098c1a4a5a6bac66728ca35d26c2c7712cd135f623894229aeb067492c90e30d3535ce4388bc49a7f34fc1ab4d71a1fe55441728d3f8cda2e0a690c77d034a0d7c95a941903d134760c081b89a17210cb184d098b9a16ec9b64d078c324472682c7bd19e717ac69f4bb38b96) (ReplayFast.packedGroup 6 0x145466d907f018a39cc842977f089a5dc4239978b20d914567058afb0a2a18e69d1907e8a2b0314739887f02963aec05c8129210a1454226847120da18e4b45451590fe052c75d8515018a39cc84288630a4e41b426a84ab24592bee0628e7310fe052c75d80b902521454705802f210a2bec83f968f20da218c226976295f70314739908504fa2bec255906d2ef311c4431487f818a39cc70590850a5a113443f8ebb0256292c255906d08e241fc9d1802f2ec7580c43588772ebd4e8e136903890ff421443f979120fd21fe70580c51ce64214bbc84712ec514560628e731c1600bc8428f6706725de40a5850b9d765d7c43c8bf52eb259d219cc0c51ce64214226978d10fe41b2062d085018a05440a69077218e359495e40f58df6421a062d08501ee0a6c1528f6708064e8c021976101e60ce406280f520ee1454285907f04be5d34bd1450ba0ee4f5c236906d09ea128c5af850b1495145651e851515f5100e07b82a51ece382c863803320ee5e54501889910e25e9c75d805b0a5a113420157a781ee0a947b38a0311222ffc49e829b1fd65a3484396351f5a455cbd2c6f720fd5e8e83b97a18dfe421abcfc86d01055e769e993aa81eb010c0a680f51fd6336c83f977f08e641b4bc4978e99b711fcbbf414f8086053c66d4a7b8a3a29eabcdc70520ed5e660d98088af2f016c20157959ece5d6470550c79ece382cbca906d2eb213f4705803314062264438851d218e191c95ec70520fd431e0278e0b257a2f9c226859b010a016402d805d1d763eb48ab90c71a255e567b38e0b08a6128cbac91dcaf27035c28a80de9ad73d9c7398e0b005e11346b5813920ee5d94238863520fd35ae73997571ece00bc06b887917ea21b4639907f2f263aec8ab8d6b1f595e4e7b38e732eb2580abc6cf671c1600bcbc6907708e241fc639889910fa5d7c75d9791ad1a5e3e37b9086af1b3d9c31d8e0b005e04e425386fb01c2421c43c8bf52e5e42faa3fc64f054e51fabc5c6392d221bdc05c90872d1a3aeaa10c6392d221bec05d80b9210e3fac75d8671852e50821aad76f0d4a35746af821f112224f45ff9635051e3eb415e827512a232e483283550ce15e26b4694411d763eb4bc3c25f2f0b1814448821ead2300ecb48840aa97304ec83b463d854e5d5c7058413089a41dc243978304fa59e431e94f529721d34844576b826e0382bb2d7572ed641fc639976511315daebab864328c63facbb580d710f22fd4bac9410aed704a409585291d7613ac8ab976aaf0704e4252941290ff3d9c705803b095607bc8ee88f52496097443f8fad2ebe455c75d5781829202ba918c451081509fe330827f246129ee2898a7aaefb1144bbe577f82a614b2bbec4a50c66504ab47c62f09565a3abbdc26120715d5e05d80b92eae3faa916c0b91c16016c094802f01b221e443a886d1102043408581f903ea2f1412c869b04b235746af8ac90b4a49649b0922d18655de629690770272129c53dc51914f55b9e22b845320fe5b9c8365777894e129484296d920d95dd60968ebaaee704ec5255771894e12ac83b847320d95d4eba98e72aedf09a481c576d826e39cabb5d0872ed337947d657679c163d9c925825d0c86461c7d6407b947a2a0c03d8af8aeb722bc5fa975aaecb21f409b80d6aec741b4255813714955d868428feb0d460964140827b04ea41fc1598fad2746197488f8ebaaebf02e409580d6aebb0d1492f575b94065d661339038ae9309ec13e9748a6cf52249b39484aeaf503475d575589d643caba9c1371c15574eae98b52aea3040c5a55749ac4a41fa604cc090dbe1b84590410185b20a9415682591ece421450186f7112241fc49e8bff2ace5d2207fc0ff02022c82604cc0916515d36a208facae9358d47d64c238ee2587c61157478bc2530aba0cba10d7e2ea2b9ec2771f595ce652a86e114815cbe81c8f672d02099ca208e0aae53184430f86d298fb31f45d0572596fa0dc45cc5505830a57c4a82571987ce49dab87cf6105f24042b81c15f27615bbe2f3957891971db44b988cb23891bd60ec86f4818314c4060435b872e0e741ad56ada75e1212ae1c6e10dbe303a3bcd0ef2d590bbe1af82ef0a62570a177c77905de48ca399c3670e655bb635f8ac897031dfc5c056eb8342537a5eac5f317a91e463b5836d0f21466e3b4933d2336536ab66ccf518e55b063758119252156869ef95a09ae735cc44c56b580225ad294fc6df253d5afe4bf89aa8bbf177c2f18ab0ad6b125c5fc47338bbe05bc399510ba2160f8490d5543a2161b84aa156ada68a0ed28a5c90722954a4e9498458ad4f013cb925389a3024e22690c3f71a4123562f588d4999303b46644a2f817228ba23dc83b08f55a360a59366ac1b0becb064ef38b1a3bcab43c849264552ee10094baa8631f0ca184c73806631ca0f7c4ab03dd32d63e28cb49a331dbc68c47f38c8a1fcaa68c32729a157de2cf95f6acef013cb754d698b7a35a2b36c14b234d59a62d196acaccb1864b36565f8c1a5a1ab1ec74b2cbd28c64198a30a75f10349d747b38afa1ecaa81c5ef2a05548e321952289ff164427f560d84c25832b1bc0bd2ddd449689287f69e4b01dc79252e99e06073c73740c181824ba2b0cc1cd092e06428d5c199235524ce0c18932a36f05e48db5615a4c628ca29fc5ef0efe)))) (q (q (ReplayFast.packedGroup 6 0xa7c7f586a507163eb4a8d822d113e5deca21422d845a0a3a1c5c51501660a9c327827d046a0144784947f1c163594739802f2eae03142509157230e3aec226805b025a40e406c81b12f3e21e214fc51501660a9c327827d046a005c6b28e7322fe51fc70580c5094250341c5829f1d763eb42f591e5025a1a6c226903904c20d2a577c63509421304262907720da01049184aaf89822c3243fd07f018a1284705924b02560d2c22b9625097241da354c6410082097402e84532bfe50b231ec05b026604321c5c38b0cce09dc10986430d5a4534a258d311bb64b6228acf670166031425086a920fe18d443f8feb0a2a3eb412f863d1ce627e620d935f281118f625084c1098a18f483b4515816627e4705851504ea5dbc57749f9818a1284639889910fa456420d95df13f121fe7b386a90a2a21fc05949f9a0da1314739487f9ece41fc31a80c509420a842468e73016e00e406f887917ea5dbc85f46a99ece145405980c50d523fac43f96810166190c84380c50942455c8c38ebb089a0a2c45788b311de21f420d8e73098a41b40208641081521fe7f5908715de0a0413b8e0b1f5a546c6f294431ce6227c2628893043e41b2354cf670a2a1aa4b7f82812d022bba354c0c501663d9c28a86ad229a17aca068ebb042a190c8438d5f1c1600cc3548e732ebe21e4444887f04ba5d9c7d685a70cce1bacb0c848c90ff2bbca1a973c8d5302cca068ebb00b6031426084c50d5241dc8368fad0266114c62045158166421c06284a1055a0a747398feb2eae1a9420d887910ea2fd45ff828f0516546c75d91570a291b563508fac875b4214bd2908681870bd40618d5d1abe40e418982f90622422480b8f090c8a1c8486083ab075a085435a829513da173c30b92ad0bce4cfa059d087210a02ccbd246a184c640e2285c3a720c9106e01c9142829f0a6c99940b3a10a421c06284a1029e3594324827d1ce6106c70596092e4e3fac05d945d1f5a3524459887d01be037401b803b02523c24836951327ea11e42f3896b0165106e6b28e73210e0314250802f0d4209f41c682971f5a5dec577414fa10a421c06284a11ece142c705814f1ce600e420d86a19fd602ec06f887517fe0a2c6378ebb22ae546a20dcf67018a421c842850b1c16053c739803909425bfc20d8ebb0172037c43c8bf52d0259d220dc281028e018c064951702b2169ca3380af01664a9c7089510829f0a04350841b1fd621fc7d6865f029e3aecb40911e829f018c0a786d490ff09e436ac6fb20ed142e7b3863b0daa39cc43f850b1f5921fe01980c509420974a08889910fa5daa285cf670066455c28546d58c76421c36a8feb10ba3eb4a8d805d04ba197c8aa824290bb455c75d975b05151b5631d80c51aba357c14d86a91f5a0974a088891127a40e437d81f320ee419435a84bf074d1aa614d82772eb22bba31ed5f320d911f6a1a954101b111ae031978086ab11fc13f427980ce09e40a7434b805e02e4b018339a58a0362062c0c5067251fc1aa907708d611347b380c506720d2c73980392eae5e4c43c8bf508fa41b49eb8515a0fe18d4bb7940888fb1904252969088d7031419c834b1ce65ddc43f43559ece0ce40a98515147e3d9c28a8339018a5dfc239906d08fa11ac66d907f02a614a41a58e732eae0d54b46977486ab1b5c843835509f6586c2db85c910ba1b521aad40d06aa3faa28ac339018a5dfc239906d19b641fc23e834b1ce600e4bab829d1fd65e2484383551d760a2c459887d28b10d2e156814d01ed0ce60628e0b13f2193c153894d210e35ac739834b20ee460409c8515089a18f483692d517fa166c13e8271091641fc7d68441155e0ce43568fea869703144fc8d6b1ce6193c153894d210e382ca7a93d519e21b547f586a90e7a41fc8b5844d0696482c0948aaf1f5a09c4a0b434ba5aa0d2c91c520b818a27e432782a7129a45aca7a8cf10e7a421c965856f22ba5ce406289f91ad65d4a8b5c9f9018a193c15394f519e21cf483f86d50d564f547f58d6b1ce625348438e0b1aba357c43185270a5a5894094814b155e13ec7d6856d0afe09c412a93b3279a482c5ad473d8f9209f46659679197e08d45fe844d05ea1e0c3a6805120da422439e8f089ad7193c153894d210e359436c907f161b1bfc83b49f99c1603147b389f920ee2c347399757245a41fc8b5844d1ad641b43209782a45b382c4fc9077161a39cc09c80c52eae2bec7b3516b8c86461ca318a7b1f5a3fac6f29087016a0b3c8a04b0d93f241dc06282ad01ee050c586916b20fe121c326894d2f4145ae75d9077018a02d4843881f09ae144c5af4b0d93f241dc70596e70a262d524fcce0b1ece00cc06286d91ce627e46b5906d0c825d924fcc0c50db239ccbab8e0b1ece00cc296812902963aec02d89f920fe2bee019944d18e527e6062852d02963aec29384d502521b6473997570c86461ca318fad1fd60adc08689f901ad1b660a882ad01ed1456431906d094a114c5aa43398c9e08448b586d8818b0ce484280c51ce6145483b84a715f6336428c80a516a92bee06290851ce6145483b84a72ee50ce6842851520ee4af457d8339089a145483b80c51ce64214253864904fa48b483692d5126a2d2437d908712ae5764586522d894e508257dd085018a39cc28a9077094e21fe28c8b548a2b) (q (ReplayFast.packedGroup 6 0x3e847d18ccd1f51128e25190711d7239c27d1cfa108fa099483c84ab1cdd24c64988fa304be09946e44fa7a2f21eaa7d1cf5f1c0609747d34cc58a6233127d0d0691bfe09947d142bd9f420af47d582b51fd13e867f0906305723e827c5cfa71e4209a47c942bd85860af47c54eb9894a41aa735c2b32ded128ea9d84a7094639aa4a9c9531f563e2c15f8e9892a745544a982b91d7145567f482c51d3945365a89143840a2a6289ec849107a314a88fcaf7106e2c1277fc18916922cb40b484c29c7f1d34a734e11842a1acc91d4d7b907a2d42677c86319ba0f02666c4ab1c9931be33086690f5531ae424934e988319244ab46398c7240b2577c5f32da923d693d81ea91d7006414a4601a3da180243fc0471af521ce56c80ff1481205e49a85eb0fee1feca9292b681c317ac9c240dd809a0154268400381ba000c070473d805e021236ac56d0ade19cc99546b58f5a1e8a205c40b108220dc5bb4639898606c423e44c39e0a38fc2558efe891b3bec998447d9b3a38142558dfe88172d444158b528657356c6a5853b19990a7e5ff9634823f000c08640f1889a10d2062c129023d02ce90c8c6a80f706cc7554035816601ec35380f128fe0a9c3278e0b0da60cac83f803504b2099411a8fad001e50fa01ac0b300f603c4153864f0d4e1b4c195907f28fe382c06284a1006a39ccbab802f053e3eb402e840b097241dc09c845701b24b14042440b818a1284059807b01e20a9ca3f8e0b0c9e1a9c369832b20fe00d4739975720da5894319813728250cae330873c806b51fc70584a1098a3594158906d20fe09c4ba48633006a577c7d6903911d6456447a805d0cba5b7a078c0b32e5e03c2150cf670d4e01dc12e924b2ece3eb4330915721b21bba078cf6700f602cc06284a10656382c205907705423fac0788e730072106c43c8bf5217e087c31a906d20fe0a0423c914081e351047d68f67055a05340788ebb19de41fc32e8aef2bfa4412078c2ad01e10a8603d80b3018a35746af829d281a0a84246834b1d7639cc05b85eb098604bca77906d2efa41fa205c07b016603142508d5d1abe12e426084bd20da39cc1a58feb08364d7c10f434b8d4e0a7463887bd0f865cec369432b9ece01ec06284a100ee00cc1a58fad065641dc31c8feb081639cc20d887910da11f481c440b80ba00cc25084c520da1904229840b11ea21cc09e80848c7301ec05980c51aba357c10a829d281a0a8424686b51d7639cc01280cd10fe190c33092ad29dd0cae03b8f6700f6031425084b9098241b4739864106563fac20d935f28210cae03d80c5098239cc25e80b30d4e35746af829d281a12346388ebb019a1ef4195887e869701dc059807b0d4e031433687ed0dda124c1a5940f23da095a1a5c07b016619b43f680c50982502c28f8e731d7653a443f407b816601ec83f834b0daa0d2c03d863886973104842807b20fe0d2c705979b04f6142a338c6a3223d142e0a982d88697421403d907f2f3601ec83f834b1f5a197406280b3210a0b54739802f094235746af86711d7602e4095968f01b241b443c84b1096e222420b91050582142c7f5467181660314842807b20fe0b54739802f188212846ae8d5f2cda5abc3388feb228621e444488ef082e577c15a906d20ca12c425b81df102e173a1a5c0c50166421403d907f05aa39cc62084a104e2506468f838d1d763fac05e812b2d1e0d2c836844d126a0f045f0867b2c61310603d907f01663d9c620924b04be5d32620c0c50166421403d907f05aa39cc01c84a12cea226443e841b01be03847f580b91d7652e4557d66d2eaa5abc33492b085ab0b549d186d59c16510436a42d5955e3d9c1528c411c16053413d82d498832abc7b382a5009a128414f8fad2f36053c7f584a1097641b40d782b706a63aea14fc0770cda09c41298bfd00b241b4b1295df006a23d4439829f01092abe3528e0b28823eb412f94411f5a19740a78feb0d46447c75d80631a2613acbcd46a5894231cc44c91592bbe41b438284bb20ed01ee05980c50cc201ec7d6822d0d4a2abc665977b18dd2abe352972f01651a9606280b300f63eb41168e730cc242143528f670c9209f46658c411fd62abc637ce0b06aa11e42664aaf818a128402e802f155e21e48a14c41852e1acca624aaf889a23bc43681ef2c2e41b423890768d4b0314059807b1f5a08b47398661210a128401c9675113221f420d80e101be3fac05c90f31d7613ac66e9077099a04e49fa8e0a845b42146b2972f1aca3d9c0a78feb0c7619841168ebb0c0a2244501821f1c1641b41408479227908b66b28f67028608b483b90390a2a228c70545158066504444c887108fb01741c5c13d285d08b60a18d651ece19842508d5d1abe12ecb5784bf09d659b483686eb2d2e1bbc8ee860f0d5e11340ef932d0d25053e359814e80f702cc33080c51aba357ca20915704ee382c68f825300e601c4304860f0c925cec377877d0926503c86c8be32c9e14842d2972f00f502ce06284a1210e02cc28a947f1c1608b483f838b1f5a09945578e732eae00bc23e8ebb281a546c0d7944320da227c25c887720ee04e406c447d805e04ac23e438b845a41fc059851528fe0a9c06284a104e20ac45fe8e7320da5894bab863328260a7e09482d4845b02cc28a947f1c16421c6b28e732eae) (ReplayFast.packedGroup 6 0xadc82b8891193e30fc3a58c8f0d224bb21c8c8710721021e07a828104fa0964b7b82cf0e0e1be46208e6b1a0601746e480871bfe3d8cb7b8dff00ba0b3c1408e4c9bff1984baa408784b209f414096f7059e1c1c37c8e6b1a0601740434dc99cd61be407a82591b92336c03d8f630cc223cc682964080f7280c44c887110fa00cc693808500f6113429684a11db206cc72f4dc98e0e021a681cdc91b3a380470396750cc243cc448975509aa22046d7805f0172336cb2081d90215310637c870701ea5bdc167828104fa096414d8d031bfe017462080b31ec6393612c8e9d1c9902ce05f82cf0cc25a3427580ef0dd614acb4b86910d1e02cc6354e9dac8240d40d9840722da4b4c0cc81c3266245746354e4d9406226443880331a4e0214226852b09d606cc81a4c4180ba1c1cb7b82cf050209f4043d02f1eba0964501889910e200cc8f286612c82101c0d98d27010e11348b68199038631046354dff9b92380470396772d1a13ac6ff8de3894214ac22691dc9a071c1c07a82591a06378a693c0331a4e280a681c2590e0e393402e8d0304b204c47488e9d00f618ec0198a030d46226444d887110ca021c226852d094220f43604eb994c208045204d0380ba3d340198a031d72226403d8d029e9b3d34831840714c13ae602e80331406224444c860510e250bc7e84e4d9fc63acc7ae8e478c0a22445014de39b9236bc6f18e010c0a59dc448821f1bfd33966728e6d02563aca672c139026638da620d0d30fed2c7675982b71fc501a6032806894d7011ca734a69a236036a350c1ff14ed0c862dd971281eb45641908fad1ce603d416c90850d423d9c09480350402279c14b8feb176a02ec15b8ebb028e052c7059077005e0d54253891799ca21aa350c0392cea226443883551c16051c0a98ebb145e41da1aac129006a017458e427f80ba1cf207ad159064239cc7d69085006a03d4bbd8e0b1c8e0d540a99077039e1bec78490872a26054c0a387a504fe5b2c9474355aef6382c81c826320fe0d54739908520ee129cb048035039e04ec7849513064a405c48b834314d61464266847914d103d61908fad210a5dec7058e470d42544462080f520ed391e19096808d431a8483f4e3f839e3c2266dceb91c6e04c46ce435586aa336a235ce3f0fed0d56023835508fe14ac057846b24513336130903297c3128c3fd49e39f521c1c7d24639926a1d6496a44c39c8e393223ec13d1b390c868ac89e309865a1c635877108fa0b6431c8bfd052e205c3d58c3f17c21954108840d00aa1dc440b87ab265a1c6c2f892ef0ffe479470689eb21ea11e4190815503c226aa190c21121e20c84afc4be18a4a052c9ea8952902f16742d083c08fff16e43ff463985b211f42618c6b2d0e278c8ac84cd094614940a592e305a60a5c9ea93a3187d128e2dc92b688fb130cb438c6b0ee250444f1915909460b640a9814b102e323489e8201199a5bdc3248297187e254c4f585a123ea11f4a8981b9205a18e41308ad10d7e3ea240bd77925aa218c2cd87aa8947130c635941113c6456489e84a3126a4b545f08c3f282e08f48e48fa48987278c8ac87f70ca6544c99f874d0e96205c49a8237008e130a77fc1e31355130e0dc8eff0402504c261863902d22af277fc8491dfd53164198c16a82736f4564533f93c63bec90582d902960b4c64f829727453f060dc89aa9af7198487949e385b2278c99f9410991b21246bd49e3a2b239ac10a87f71f820b64a09933f223e1edc9728c8d0d6617aca5c820113c6376c706920b03e207f4b468b7d2d262ab2a5cc84915ed4cfe9188153267d504e16c8efb2826342a977c5bb25dd519e0a39230a8b306640f5544b9c9a375c09c8fa4a2b3456414d82d2a2b30b648ac8fad1fd6050c75d82b7006a08040a68e0b28963d9c15289e6a89709745da515985b205340a882d3054a03a40769159223e50443db87f71f821fec2f4920b2822447c0a681511df64ce43cf92e513d652a42c0968321c626aa88fd11f040220cc5e94efba6623bec635542180e21822a0bc8492ba1504e498815324155046424883d17a1503e8f68d1ea7ab19244f546b5ac3e1ad451a53a3a74650729e6d34f277341e437c907aa7475a943818fe7056e3ada9c2d0330e0640c29a7c6fd0e06420299fd22d0e0e3d847d4933384b640ca916d3b9205d45668ac870724594a3e33083b10dda5cec358928f13d545668ac8e00a6573e947f182b920e54ace2b292b305054b2e424883d143d4af615b8fe6a4730c4c83a4ee18a363b82918d2312dea3e4a918d23104ba59f47a652319b92096c6f7522d9ec23ea412e8e04a417482c838870320dd482e383870920f147968f290730df241c28f2c7010e0e42020acc06d02b145fe249940e9bfb378c15a8dfc9f4317cc2544f8b9f163e84818825b1ebd45ae7a6825d1f2545667ae825d1f4945567008d9d025e36ba689c06d1a25114e229906908ae37fa229c45108a6380a7cecf9d1f253cee75a825f1d21391e723825f1cdd18be31786351ec13b6e8378f5d04d6380217dceeb1e760bec76d4eeb85f20c4477550639e663c8415b8e909f433e847c54fe19fc23d7c6e4826d1e993f867f0826704d2380a7f4d487184a0dec5674fe1a06209ac6f74fa3a0f63f9415f8eb49f43098c12f8f4c9d7304b409b8dae999b))) (q (ReplayFast.packedGroup 6 0x1ea16ac08705aa03d2235cce522a911a689592f285cf199ca2d80732841091670c964081eb021c06180f5048719b4a0788f281eb4f3404382130cce455cb7f945b1a624bac007807300e247b477d96870eea1fdc99c934d048a1d2c3cf91870b6616d423494a881c3183430788eb04a5030e04380c31cd609c41738243191e5104a0c8d1f1c0a03d4043866d04a601c400f800f1a3e41e46a98d5504261fdc23595130ca6539caa293311e0a038481986e70efa1e2413681b117c6482c55985a30a4d21fe023806710fe592c057424385ce354c6aa8087018639ac1388667197e332c2d082431a3e516c3ba807117c51826136903285cf021c0618e6b04e2323c33694191a3e094c039807113c650cc30482e701eb31acb43920901e90b9e0618e6b010e09c4647866d2832347c129807300e2278ca198609003e003c10987f708d6194ca73933124320384173931511a61fec90585b50a4e58cc4d54a6984e20b62304cccb0c12113438d8cc1194e352c0f780b9025600bc2558a6893c7021c0618e6b04e2323c336825300e201cc68f9441190632044f186098c921822647d3cd018639ac04382438426199c324924704e2516c698800f00e601c4b0382c70c11030e061815123ca05440a682432415030e06180872dee0a947b082d904b209dc13a90791c0a31cc019889910e24f3490595c51d6e5e5c22684550a5a12ec8354aaf84d240ca1c8c77d2de10b5613b93cc848b17ac9a640c38186021c122839105aa5714905439182a2482a16ac087048a510406182d904b209c438193851ebe380c75a80331406016c1c88898848b030c9e6422da41251d412b40c3810e09dc3339465010e09dc8ab8efb045a47940a880c28487021c13b91571df608b668f82d902a24a3c92c80f591a626aa061d567010f021c84280c320fe3eb432e8035040203d412c822d1ce60b5413d8f67207259d44f38891056624f437b8705210e41dc1918ebb00be090c12282c1191d0b560438fad018641fc32e908501ea096470582d50dee1c148439077155e3fac3388ebb2cda5aa4b574aaf806a080414b89e685ab021c1168e73018641fc01a8201210a03d412c8f6713ce0b3c15981010e0a3aec83b8aaf2f1d08b604380c320fe00d4100908501ea08b40a6804321ee279cbb082d52f1d08b683f8283054a1bdc382908720ee0b54b2640c3810e3eb401a8201210a03d412c827d05023d9c70590390c7601740618e732cea279c4488899059e0acc49e887102023aec11690771bfe421cb3981f3191f0d0c83283a1202d08b628c9616820359d444c887110fa00cc51789ed20ed030e0438fad01ea030c0a181011fd60a6c16b410181ea021c7d680c30286421413e8f670c7640e41408e0b006a080412c89e70a2a41dc080822d2f4d030e13e8f670502382c01990850c76096475d8e471fd6053c14d90870df60b14a2780c32c9a41da116c22d210d1ed62c187b48cb31074881410f83fa28da043c087021e5072317c2a52651043e04380f5021e0b3c905815102a618bc9c2865926b64b9c64787031ce23c146e08407039e2a32647ce0325d206cc2038a8c8cb31fdc3d28c6a8c5f0a0c07a410f821e021c07a920b279a2abc9e682d7052e053c12c8659191e41e47388eb71ec218bc02f82c128124184448893d24be40cc681c34307424042647d3cd05ae0a5c0a7920b04b21c0c75a8e6f1ebe02e4b3a8039113221f443889ed1c06323c09680da991f1284255977f08e641a24f6c0b90256580c06d844d094214b232cd3cd13da327c61f8e110cb2323c83c8e711d6e3d84317805f26ee5022647c7031d6a39bc7af805f26ee59d2087c087021e482c9e684eb2d1a14ac1d88d8505ae31ac476c7b726dd1c1e38382b51caa04e47f14707a0be04e4734410f81ea043c735827b010e09649d1870720f23f9c7388eb71c0a197409596432c6d1c1e735827b0e06278c75a8e6f02563ae2087c10f017e2e2404380f504b21c1c7b0920b279a229ea7684eb2d1a378c835470781ea021c0878703017e2e2412c8f5f24164f34a76968d09d6378c834410f810e03d43838eb704b23f9c83c865d220a227c476810f04f60a9470280f70942577c83596e92415043e12c8fe720f2197488288a711be229444282b700be18bc905810f089a1a0c3c18c9e821f3f9c05e852b09aa590c08747078e0e0a9416b49e38e06380a383c08701ea0964383870313c5298e226852c93c73f9475a8e471ebd1c1e38182591c063f9475a96a51ebe010c430903105ea0c4418982f9193e3c0c83e900f187e057c3a5818c81670b3cb7b4087810e1c1c0598a631bfe278a059c0f5010e1c1c13e8e6b2dee298c05989e294c7021c5318fa88e0f03d4043870694c71be47d547078502375c74c805b04fa3c847c98fa904b204c40d98d26810f03d4140827d010e38143838e6b1ce25bdc1678a63191e37fc2fc9070991f03d404382811c0a1c1c7388137010e03d414096f7059e40cc7028407036628dc41e958f25a6457453b4a63842a3adc0958a630cc223cc4bf964094c73adc9759081058a327c53186870d1a509a1e4c8710791298e4198a628e0f03d414080871c0a017413e8f6100660964b7b829b1fce1c1c75b85f920e259dc0598c8f2102224432f82b92af5310609e90708e0f3d8412c88610c0a) (q (ReplayFast.packedGroup 6 0xaf4061801d18d601ec056808719061dc405ac56503bd021e4248086815b1a9c1678c22803b01ec00e82ad074a01ec00e82ad015a053416b40ad80f6007415682d700f60af400e86d9029e02d425084c5015a17e47d2906f163a38040d79066815b030c3db801d016a17ac3fc807b096a1b2415e86d912a60ab413e86610fda43649e395350b0215fc47589f10e9a52ac2fc82171f4a3d7481780ad201902d603d82bd0db20ab40a7894d2bea02d432588bd278e15b42bf93f314f9007606182bd00f61c1c0c5864f05ae0a9c36786cb2d1a0a0c00e8cbf187e41bc736902f0f12101c62880d5169d00763b889e90f4a36142b2801d0e7e4acc80a801713e11ad665f847d98e204ec23e464f8316051c167870701861edc15e807b0506193c4a685eb0ff24d6c97396be83171c1c12c80c3057a01ec3f882d7053a0a9c36786cb0d6a2fe40c58a7d991e327a0c5c9530ee227a43d28d850aca00742ce873f0e9a4c540c58a7d1e023d74af68c81862240ba5fcc6b500f61fc416b829d0e0e11ac6478eb88d6b01ec3f882d70d9e1c1c061852d0d6a02a46c281df197d1ad615e807b0fe20b5c367852901861ba43838ce50d9e14b436587710d6a28d4352917d081a2f9c39f801521a11fc606182cf0fe2028c66547f18fe20552469c8bd2b751fc616781290e0e030c3db82590be201ec15e81530fe257d425085eb09721fe44698c9f17f20d2c6a88c811a96328c318940497f30b3cb5282831f3a4d6c203878925ce36f456748d38e0e0af403d87f10d4e1bbc33480c30aca5afa3f8c153059e1c1c15e807b0a42253432782828e0f0af403d82810cc21fb45fc940d09d602cc3f88c9f197e512c383828111a659040ef8569259d234e33095350fda13bc27884eb018e234c2d181de8fe301ec05982d70d9e0af433087ed17f213ac140864301861edc35387710d221fc43fc879f0e7e37040ef8dc9a59e59026e0cdc128de4b3ca8047f180f61fc4afc81df1b8329ec700902f036633c64788a3697f301ec15e86610fda0a0432180c30f6e2fe416b86cf19e2030c03d82bd0d4e11ac4a98cbf1a4e100c424898a9a4f16dc3f884f50ada47d2678c52d0d22339666d8cbe97f3198432186a7059e02d42f5849321b214843fc953512a61d2c201801517f1332e65189aa99830fd44d54cbf9086564a647d6a50e122c7658e8fa498471b5c36985212a712eb6353866122821bbc2788c7a8d4b1dc49bd41019bb64472061d331018601ec15e86a70d4a3bc41d886ed2e7619a408082cf028e050c3698cf122a21eac40b828283bf23c4101916c82035a1c03d82bd0d4a0b5c36782a72b1e1a9c3768669076213bcb578ef1281a4cc406187a50f560a0c3f287f10b422eb42b5951703be04047708c228d4b0af403d86a70dda19a433583b11de24cc406196870d4a0a9c16786cf0f5615942b885a105065dfc27a85cb13c51a9635282d699070a0466d4c719cda04dc7004c3f82761c2473747078e0e37f2611cfa51fc60ad482f4bdda0de380422a906692c31a9c2d089612d6619ac1d64727a4321c9c86844c38dd6149c8bc937a875b0eb43d1873f28dd030e03d84c301860b640a3911f05a60a9c49846a5ab2a33c2061c4c3266201ecb4386a50186447c49881532b0a0b4c14e87092d4a0402061d11f05b6563c15682a70185130e03d8ef10579030e061812d0985278e0f184a892a7103c20895ce8dab1ab436a47bf90ba1b4a15ec07b057a0a74b7b477788f2012434b90c52792597a36ac7bd18e11a9690382a727650eb63b7946e857b0eb415e824312a6052c35242bd80f60af41538bdc8d4b2acc99543ad857a01ec15382d6857b0eb405982bd075a01ec16b82430d4a1ddc9658c6b18464b8c36686c70f7e51bc30d86870da91dde16b824312a61a9415e807b22ba1b3c36286cb0eee1deca3793672a010af61d6807b05ae090cb4393310d9e254c15e86a50a5a4aec1fc81e12e0a278a559c7090e0241ea4f1c8f12b1e20cc0ff8b5291d71cfc89248d385021214a9a46d58ee20a0c42e87ab003a1b5242ec64b2cb51b6626086d8875b0eb416c824302961a962fc932a85a30ab40a182d08807376c94643ad92a6090e64f8c3f25ca040642494c481873cec74c4087907a29da03dc08708060e3403d8f67018601ec84284030486053c73980870cda09d47058259006a08044f388f3059e234c0808eba848701ec04382770759030e0438403048601ec8438087006a080484280c3176a1bdc370907f17a647b4698410983da0422201c40300f6421404386a5210e1e161388d5d1abe0b5483f94411c1600d410082d3054a39cc0e78f092a2640e43d2826d0f0a2f3a352c2711abe357437b82d520fd100e03d8f67010e217413a8e0b210a09dc83f80350402279c15982cf0d4a100a061c07b1ece030c043485d80f63fac8428f67006a080404389e705662174843944105b203b40a890c720ed217637b86fb20fe41dc13c885d1c150b5632480f585ce34c2061d03904ce09a4705945d20fd01ee04380c3071a03d413b827505aa053c92d866d09aa23cc30082cf11a601ec7b090791c0a59047388eb718e6016c0ec80b902562244440810a91a747b45fb407b81ea021c06182d50cda23cc30082cf029e09d413b8259071a1c0c9058e6f1c063ad47af805b0256) (ReplayFast.packedGroup 6 0x29c436785ad14ed020600e80811f5a09dc83f80b3210e2c3400e80811f5a09dc83f82711ece18d40438eba816700740408fad04ee41fc1388f670c6a382c01990391d76016c12c807b0d4e19b408086ef09aa02cc7f580bd010e41dc22b808510d221ac4408893021a58e4a7882bb06220be484490651e12405c1a7962081670a743004087803a00d412c8e0b0402564411a4081803a382c75d805b04b2021c83f80b3210e50d404082c5114a41dc438888508ae135c08f80848167007475d8e0b00f6042483b80b31fd60a740a7815505ad02ce22b865d00b6007403d82b7220a250405988a51ce635ac4388f6700660212084c01d1d7600d4100807b0db239ccbab8109056e3fac14e89e6810f00747058ebb00b6096413e90391ece00cc1739077010e421ca1a88a5057b21c41c54087803a3aec1738d5f1aba01ec3538661057a3fac14e834b29de021c7788d270ddd0af600e82bd00690b9e00e807b0c86096470580351abe35740409087057a3fac1a584bd28c50af610082b713ce0b3c75c40e18d5a0a7407094630da617ac36a42b1826604ac83b86d91ce508d6019801d00f61b647399409113221f443889ec845b099402e801d286a0204452907710e204cc22b818a82130074705812b04ca017403d8417128222942269625110a12e408684d50a4d03de83b8109003a01ec0a182b1055a0d4c07b8f67009e1284354906c821339cc6f28f67054e08d40288e3e8103007403d80350db239cc017812b2eae0b1402e9443114a21c44428109010106be33087ec8317007403d9617010a39cc01982b11ecd02ce250845700ba007403d8417035e22948368871098a585c73940878c862534330885f0fd9007600e80b3010e051c1734087857a062c00e80b322ae021c7f09410810f0af463596870ee217c400e80b322ae01b403d87ab10ba08b42b4839125c616e42e69599059e077c043439180f60af4635801d0166455c3d2940b250e0b3c156847d010d0af60c5801d0166455c1d6941905b20e440a582bd223d0eb6059807b003a0eb420393310f6e54dca0596f7059e0ab435a4407803a0eb412580b300f6455c10987a510ba1cfca3786c52ded0eb600e80b300f6455c0368bf704ae19bc8ae93310f565bdc99882cf055a1b3cac7961f08f9062e00e807b04e2062a1d2c45317b90406353843881670074059810105cf09d416c4101820202cc16c410185ce040463542e7803a09dc954807b10ba0b9c97581010166084c1d283ad1b0a4b8cb2a861719d61b4c29582ad08d6021a1d2c1012d0d0b9e0808c6b00f61a9c08080b310ba1b4c1568cdb010d0406059807b05ce04040598ce4820302cc03d810105cf0ab416b410181660074109807b074a0b9c4a9846b2b1e4b94353866d0dde101c121810085cf0e94059801d042601ec17382d6874b02ccab3801c85cf1b3c36586c5146a587c2068fa6857b2acc76d42439bb622f2080c2bd09e902ce17380b3003a01ec08082d304860e4414e82a7074a31aca0892e325d6084caeb95ab10ba09a48c38fa282030b9c97580b3003a01ec9989687223e21741698243053a0a9c36295d702023e8c13483a5874a3d8a080c2130cce1a5c2d08100874b3a4415f8f3287230e448ae42e7803a19b403d80b30fda094c173852122fd0b9e03d801d05a60a9ca2086a705ce5044b508fe085cf01ec00e82d3054e19b4129801f0d4e1bb468f877d2866510410987b70d96434440e853521860b9c1d28fe11a150eb642e9426874b45e46ed8726857b15b42bf93f281875724606401d8186007416c40c3857a0074061941100f60b4c15383a4857b030c00e941100f60af435386612d424504a7782a70fda519c86c40c3803a0b6403d801d0316030c2468d0b074b24c40a985f883170a9c16940c3803a01ec15e86dd0d720b4c15386cf0316052c0a384b512620e944b080c3297231a4100906f1c022f1c5e48bcb089e11542fa88fc818700741d2807b0d96030c15e86a70dd204641d685a5135512d60a3814b00f6007406182d30d961b3c3db82bd0d4e19848a08bad0dde168425a80152a9a4f44b8a44b5881a0af403d801d2282168433080c30d4e376c8fa4403840250920c5c07b003a0b4c153818b080612d42fc83a4896b100c0c5807b003a030c16986cb0d9e0a9c14e82bd0d4e101c33586e90986177c25a85f98bf256122efc5a10d4a120c3a58d1689870af4061807b0d4e007416986cb080e1ba436782a7053a24c44b084b5a97231a41008b1d1769101e4a986ef2422376c46944038316254c03d801d05a61b2c15382bd0d4e19848a086ef294a16dc20183a50bf248b20c5c07b003a0b4c15382bd02a602d4498818b074b21244f0418b80f6007406182d3054e054c15e80b5126213f436586cf0d4e1ae40c586e90a4e130c2d096230e521d2c20994b90402177c5e68bc9179625742488900831701ec00e82d3057a02d436586a7075a15c42d2946f0c4a100c2dd8efe816b1a9c3308ca1228102b61008a5a803b01ec15e86a7003a31ac05682ad0f7d02b6061801d18d61dc403d82bd015a062c1d28087016a11f21d2c07b18d61a9c16787be83171a9c0a584eb0dde14ac3308d84815b030c00e8c6b0ee201ec15e80ad0316021c23580b5850202d20c5c6a7059e1b5c369860d27e61fb42b68de6815b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42422981ff12ea2d3c0638b4c85c331242828c568213042453a418b8b7646d2059c18b016612340fc8716831717e4059818b0543319c1008b76831702cc1dd85f92d0e0a8417084b50ed20cbc1008b2722160db40c5432f816617e4b4382a116a21a848d595eb28d203f419742e185c208044e889d32d7a24da170ca21143e0b845a842a181660a84059914c865f317cb8e8c5885c35af435042a184020b82059c2a101660cbca7982a0865f17e4893832f10a23e22059c3cf10560a841dd94f3033a17d410081f924461cf429983e107fe02cc591473d9c322ba22fac2a1079e53cc911819d1056175c2fa86f51c3259044e391a32ce22e7a2facb4f1c322d8a299c5d7040e08043d7876917f64f7452791a316b10f3e15085f90a6608040fc8e1915d90a8629988490f7e080439e88290f5e08041dd820521d60f744be82070542239cba185f50b4a5a6c9678785079e28fa39ec2010e7a2e2c1508b430dea2b72150c7af04020eec875897d11ce5d0c0fc945115aa0b3c150473d8fe2080439e8829879e2c2239ec7af0402175c1dd876d21d60f749ee897d040e239c39e836d08111fc63d782010fe2081454547f184020eec10290eb07ba2a5c4be836d24391efe29982010bf20f3c58a4789840a2a6a3c2c1992e3e2ebca2b473d96b647e45284733a22a0d1c58d46a995921aa45634615870e474a2fcc5f90a660f3c69e45f98bf214cc1008733191a1dc40cc93d92e22169410082072d3644bc0e0817d065e1ea433a86151302293caa78a410c9e293230ad71f0c291cce2998201040a17d2383c513152117e629985f904020f3c58846d9840a2a5a36bd0d513b91b565cc823d17191b4e10b821528611856b5e91f90c2a187434b46c987e635c235ac5310b3a2f8a337c5190a1219bc56346a983fe17ec51b85090cdf462c565464f8a121b8ca3b46018ea616744b445f98bf20f3c58945f9907614cc10085f90dea0f3c56b45f98a6608141008bed0beb0f3c54245df859e2ab2087c1df021e291a2eec1f11751155e2cd85568b1b1dac39941fb83f62af2277c60d26b91316636836906da2c0211ac82904690dae1b58a8906c22a2a261c25f1bc10dae1b58377165512f63ba967a896b2dcc1008c62895b2dac1008c58891b2ea41008aea88d719fc5414453a4f249dc61c4439941e08044e04417974a0804573440794ae080451d43e395c22e7a1d6ca6d040229221c8c55109990dbe60d8c1c86b306ac42c836f18710d565e7806116f90d4e6f9904f1cc23f5c7a98de51f2d0d2e371819285cf570cb9a42dbadda2b4216bce172985031e4b780c685a34bdcb7542bb84024c22158c42118f50a861008ad6848723fc4b784ac846b1afcba3422d92921c520c5ce191689047e42c80fa821329dc52787af24f2385c063410187c62b6207bc58109f1031e2ee9532816b2c945ba86e516d102ce2ee872d0b1a0d62040c0811c7a04e4763408788ae34046394081826604ac73f407b80f6395c0998e3280f704ac09c8e9e806b007403d9087006a41fc04380810dfe0e2483b407b803a00d483f80870102382c03d94191f5a0b4c16c82d104ca0a9c7398f67005e5b341aa4035803a01ec043940d1fd60204705803522ae190c7d680b3210e546c07b801d0166421c04391571f5a01eca068feb0102382c36c814b1ce60b6c6f282a71ecd02ce00e808722ae3eb40408e0b006a080403d86a70cc20b4c16c86ef054e04647b3825d2849021e04082d3003a382c0599077016a41fc22b8ebb010e016c040807b054e3d9c9258c7319ea062a05ac01d018e421c705808105a6007403d82ad016a39ca063c01d016641dc7058ebb010e020401a820100f60b4c15380c714b60a84070c51314dd031e330807b22825054353864312a6007475d80350402357c6ae829d1fd64a3c07a86ef0ee23eb4a5290d9287a0adc4f78242816700747058ebb0102357c6ae807b016641fc0639087045a3eb40708feb057e007401a820113ce020400e8035040201ec153924b1769031e00e80b320fe020401a820100f604247d681011a3e1e14b33924b284902ce00e8e0b1d76021c059908700f61b64739808105a602d603d8643003a357c6ae829d054e3fac07a97691ecd02ce040801d006a080403d80b505b6296c1539794810300747058035040201ec0408129010e3aec05980c720ee577409c84871ce613149d240c7803a01ec70580810db25db2059c01d1c160204059813d20ed02ce00e827d1ece382c0438ebb22ae3eb403d940d1fd61b647398de5210e13ac0d74087803a0ac403d408184b20074705807b010209dc138907f1ece40e401980b305ae0ab46398e7311325d5c43e887101b6128428990770a5a1134bcc4081803a3eb40439077018e421c0408f6704fa1bfc83f4081803a382c12c807b010250347d680c72a36421ca2188a510e2021c83b805d0066146404240c7803a021c83b8e0b00ba020412c807b018e41fc22b811f05ae144c1568e732eae00bc06d92c50e79047e00e80b2818f01ec353801d04b200d41008d5d0c8609f43308ef11ece1bbc27884ef016626344c5919922ee1464289881d23ba031c83640b3806a0804ac84087803a382c03d8081281a3fac12c803504021b6473997570bb2021cb0e9086810f052c27e80fd0d721b74275968d05ae) (q (ReplayFast.packedGroup 6 0x114c53882e114ca32cc70c8a6685c3080453081830b3e14c40cc85f307a20604aa48a5b05c2299c9b0823d1f5a074477342e18b3e14c40cc91bb07e214fc1704453840229d4372850908f504261008b110306031c0c791d514ea29dc0848a6085c3254487f4109a3be1b8423d40c7831e08640c1819904022c440638c6514f231840e48baf1c3258a461e858d184e52cc8cf8108818f031c0c1820104de0b848fc8a7685c3060c100845312ea437c4b787af030608042fc40c783060804170946914ee08040c1946914ea293c0c18201018e472c0e883d712190b862ec820105c212d460a8c4b2da63162170c20103061ebc22982e104dd114e8e58e1907ae114a170c20112ea25ec86f896f098e50e48ca82e08bf3465458945f7a8d229e226fc50f27d90bbe2d281990be646ec3ba83f1236e047408d835f00561ad40bf96ba85af17cc0e485e7085227042d2819907e20bba0c7c1ff04024c8c0c785d91622137c53b8a7914ca29843d783c3121e293c70c8a6707ce49dc3b682d712ea4f7435f896f14da29bc9d087da89bf07240c7885104024c8c0c185a503325c7c45495eb239651a4b1486a101fa0f5c1d88ab709be305c5e982e72a79137e1d8818303322ebc42882012646570c3b688091f9225e448385f90ab616242fb90af09be58b4ad08c548bf31db410095c3030606645d793230bb24d548b480a52b4217e411e8bcd17764cd45e84ab784024c8c0c185d9187630f461a82e713122aec55b8c33251609ba0c7c1ff0402060c47488512bb24c8c2ec8a4f14ee29e42c48eb92d12299c3b694b30f5e26340cc83e7031e44bc93a850902fa464453848e98b4a5b044744b13a3f229d2585ca4f040229942c68a6695db144c2848a1325163132568c2011842163461a40e18a3a0382566c5cb09ed0fde0cc948f0b4a0fdcae68532958f085c1088334957b1e6491a4ab7978230c4513d18d0a3219fc97e495982325c5a454c199175e17cc4ac9473115126669e98ae6926750e487093508d5f074c73f46a18be632e4a0f93608cdf07440e98e408bbf1dcc92a41838402060c08745ad8a6233f226ed5e72e450b6e35a835e830719bc0c1882512fd060e0fe81831c320b6c1b789330cde08045678ac30b1a1dac56683f509ba04640f4948521ae15c42c0936d10aa2b242f485de89bb080456581c91266386456182db159e1634566876b03060dbc33787c30be617642ab8509158e55943c7859b15a21ca42f49153272a457ca64943085b707f433782db0232341216dc66f0ee208044cb89990d4245c436e83f503922b2c28489332b4a2b441e187c30be617649bf922b01fa137416d85ac89bb1b7456585090a62179c21586af0b9e1bbc2478a7d09ba2b1c481891d23191a86499866f0bb208040b48acd0b125a8c568873724ca1a82499c201030607f455e466f83fa19ba354c5232bd119be1008b0b15a6060c55e85d9156e1b84a798aed158625cc4ba897912f607244b78907098e1a848c685870b262b1c567866f15a217a4acf874b15924e4c58e94a08cdf08041e18bef046a1ca49f445dfa7824e4a2abc5190cf64d1a0c1c1fd03060804354818304024ed4585418383fa0804087820103062b3c2c98b090bb2155c8f18ac30d42248448c94db0bbd155e0c1899f04022b44569820103062b3c2c985d929e62adc56183e7162649e20c1c2010aae060c0874557ad121fd4b518aec8307080456885d9156e19bc2ce87532d122b0c4cc8997144e2b4c1fa880326fe48ac36e8119030624cc5658557159213fc5634a278ea61db43d7834707ce1b844bc93dd129620a49f4466f84022b342c48ab72d1226644cb81c907a217cc2ec8aed0d420fd43e196a91006464c48e937f24561b742bb890301fa046499b8acb21e619bca0084df091e10f42e78ac7144e29f258ec0fd02324d945654b1392f6131c350d18d0d412c46b60898c961b16ec8bd4b0b90662b4a576c5d904022adc5618ad3159a0d1c3b686e107ce16245764b098402279a16bc2d7068d2bb64bd9355098e146435042d596f65c92139c27305a92bae12c8fe88b17162c8f94ae79086487a570c3e12a8520d641a910a92a7254c9c5417387a205ca55dc8332e390f6e10083da86d708041b5435987020d621b7cabb06dd2ace12e8e4683bf04a40ef4aad86163baa0d3c1a72b792a561e8950e94fb1684ab14a5d87a2456a52bc201297d29062aa9106947f0f445854a3b87a244ca51bc3d126410cee1e8833a866f0f4419b433d87a20cf219ac3d106690cce1e8833287ab0f441ea4a358f7234624f8c3d1258527b61e891a08473185c11c49e9842a51224e3c1a52aed127e7ac849e938315d452e46c38c1a1b0a4b0c3d12a6125660ce895891535734454494190924c7a49bc045227d24066ba8d3091d71dccb3240b38166525244ec3bf1139032e2bc80ca805b00b496a48d3854e2eca45ec83d1921090613a8240898b0804262485f996a1f7c3d4485987ce466a414c83d25551fc68e195fa803b209400e43d187a202ca3dfc4930a424de449f81c7038a326c01547858b12165454a473d8206562238bc83317551aa64218ace8d434eac35445f9982e3044b8e8c0e8beb124c290957926f21542299c19927dd0f3e121891e865f2bb41008baa821355f401540c78f5e20ac8e58e1907ae) (ReplayFast.packedGroup 6 0x14c421a96e327ee1f84b6d8a9f0b0a0acc22494bc961717a43f386cf086a5b8a578cba703e22d3a568c0e5092e345255bccfb1b0609ac64b435d86be0e4c1ae4aada88e2df2550cbb504022bc254fc59f0a62067429f94c90efe187430d95530b0a173cadb8449019a46ca53ed65d2aa2214a489cf251226453c6e6449d9b4e392c1358e82889717a40ce94ca86b75aac96f87bd0a6253041ad858506be454c039802b09361274b07844a94eb0dd41bc8b0087d72c6c5a983eb15bd29be3a58f8894db2cbc5738b3686e30dc4595837d16850dc61b18371166d29ae8c693ab16a9299e0e68291242d12d607685e7096929962f396e294c316549f54a5b8e824b62526c41d14f928963a98cce9447148c8f3487389262f62081cee9155a0c3417b8ed681ff21cc07f810315c9285e8d38672941f17a4a944a0b82122cea4f7d219272d1f762cf87dc938f042452249b182122a2a4c9c10914a11856a3a82508b33166430a498d8dc220a24c5cf9f1bc2099c79649899bf241424bbc97706fa0d8c5cd497797260dc45cb49758d0e53523bcd0ef225200ac1d982f10ef10cb6049832c922314c4488859f005651c404e817f23d117962f2816f0e6e5be24b3c33d02be0cd2487cb170b1e2a1a486d16b1bdd177e2d085de91d31dcc2d094cc9193096c6e948c59efe414c1338e2488a70f9c37084528563169415887a50f4e58249694805957a5ada3f8d6690d351f7615889b08fb715b4aba47d783e22a822abc8430aad1f3e3e78e268e5b2b7411e8ad88ddb44ac0dd46a1a3324aba2fcce850fa23a222fbc0250032004401084da8b1b142428e8a4c89cb2ef45df867f18510b6e3ba82da89b746e446244b5883a457c53e85250e824a9224fc72d0fad11ee2f595b0875b042454f42ef82fa0bbc0dc434d87a24462177c047008a0cf2170c6df26a90ac6a898a6b0371060e33e837120a5049621f92f72d5904260638bed0305031e0ff80c710a64cc40848201030629e42fb95eb18b60ec417387dc818f07fc0c185a50212066410080c72d4629e42fb95eb1c325c7c62d86a1187a305c5e9823d0a120ec4173814b1f71031e0c18199232604241008a23018d042641981ff056214c40c181250b46072440081990be61764100810905de1ef42f4915312ce0b84250834d10a60eb453a80e10dc2164c3b485f907ae07a45ea90af09ca14a21d6c5e912ce14c40529257093d0d3625085e90f7a20045888531033245f40bc849f1316271c5338a190fb629c2170c20110022c441708853069a29bc50791d4869b0804b6789e685df0ac40928801030608040638a1f10a21874311898b0dda51a457682e7215e284c2928989141d04261588183100208044f78109132627bc8ea8a6085c317a44b3853122fa567c0bc849f14dd0ac60ff81251002060c0cc82010562468c4c5412583fe04920c7c61b0c421bb48c04125839220040c185f304020494a348a611622262c53691df0dc20424158818f0f7a299c2d6915323760bbc2968d6905af214c85741259002060c2ec820122d204945098a0b27e257ac17393e512390496170834d0bd21ef40c1859f0a6208048b48801024a4fdc8be82d700a605e424f8a6d138e12d2092c7bd0b3e14c437581990be6214c8ea812514da14ac53a951f2a0d0b5e17081832bee0d3437581c9040245f416b8179167e12d4536434d840245a44008183033217640638a131416287c9f8930d12390b86400818304020ac45098a1728f62aea158c183069a0ac41d6946905c10eb61008a751c322c2a170c18323f2060c2ec82012bd6472c70c80fd07ae09bc23d8ad109b6307c2c68c30856304240c185d9040207243de82e128d22c445308a4f0b120eb41588e1914ce1db41f385f981c21b849aa42b1887e17ac28f90d9127e047408d85370056027c15843ad830651a410083ad1c3212d60c78a6685c304241a684b5040229c45278a610dca0b8453785011432598cb838a6685c308045388a610dca293c532816f030617642f585f914ce1db417045f98f7a16948dd89c7193a0ec466a44b583060804b8f88a92bd6472c07e83d704de2aec61a8bcb181e570c229c7f112e50d3608481830332080422991e329660d34a348b1114ea299c25a8a6d0bf205f43edd3a724e917e62c991e328d2299c53083e7033255248cd8a5a896b060ca34818e869b060c08484530f921764100834d23f229d48c48a710ed20b821a6c6eb030652cc8f181c90bb2080423d834d0ed205f459f8a71075a5b44530434d830652cc8f185d9040211ec3b4834d0bf212d4b6893f1181a2474af5849112064b2225ac6eb096917e66058c4518862864618434d840217648f1847b0ed21ef40c185eb069a17e4b6893f11d723014490891925ce2fcc5da45f98dd652cc25ac19914e22ebcaa5434d8ed21baca5981c914da302c6228c312bd628cc1f386e525ce03f42b588092aaa2f1c2478977047a465c464834c88f730e462b8c49100a304a229c1090f92060c0cc85d9040223a44c691892d1252cc2c48a670eda063c53682e114e2298437083e726aa038486c93a702fa44ba170c58915761b7c28480fd2e364d520c7c5d9231a247488a89731d7104260ff80c7830608040638109144a475453c4109818e063c427821903060804588810923aa29d453b8a610b26))) (q (ReplayFast.packedGroup 6 0xd4c02985710b6e249417a81890332012c15989e70de20c0c8608619001e095c1d080450f8a18442c185812c820b3c5108a6b10a2215441187230f52138c2d789ea94d7005c1a482f50606430430f86110dae1a8401a88c910f627a21a9c2f506920c0c0af83530309299694a82b2931326246ee4a5994b248e47ae4a5986160c3c7ba4a1198761afc619437b95560d8c1ba837b15850d4e1a482f5060643040af8353142215c40c6973114ca3be252bc1f10919288e5d0820115c528460cd81991421288641295f918d5284600b82f50dae0d24181815f14225904a5e89e69423005c1a482f506061b5c0af802b05660a4614889e68f67113434b4353802e0bd436b83490606057c0cd802b21821f145108353226e005c2be85770b9e1ecc06782b286a7005c1a482f50dae0c0c0af819b005643043e28a210afa15dc5f594d70a96173c3d980cf076a3be41a481b50336066417a8303218218648b188251422212c40a96411bea095c1678895144608042628353288a2626486898906323c7c1328dc6944759041aa8af106fa19f41a94a21802e1b5c1d1912903365412508c2f50dae0d24181815f21821f142f485712e62014c50e8a1110a6458a50ec0170afa15dc035912916fe00aa508c01706920bd418190c10ae2160c3d493b72e62014c2f486f10f8a15f42bb86d7272a1ecc0cd912917d65904930815493d327a4187830b1ed52836b4388511771043e478810e940f081454149e58c9656724efc40313a90d5e1ab824b1a7d276ea438c25179d27264e48d4493b3276457b8363167927661ba836115e927566568ad48de71bcc3b8885493a75a1c42889f6860f273c6718d41060e34924e7c9cf19be33da4e7c2f9062634a24e6cd4519f60be469649c999f60c4c6c849c38b4a1ea24dfd3731c320bcca1849bb937639941838e5893770be41898e5a936726cc7ee82f91f9d26ce18983071f990f5615583d4935f0a945fe498ba6e60e4c93148c9931626bc13088c8935f37ec12e8f5a935b0eb454449a98a9a17b24d0c27701e926667a08f7505fa3d422efc0170bbe376a2d7c0450b5d1baea1c90e124911b5e37586d7021226da36bc6eb0dad1cde39b830885f7085410b82fa8dd71bac4d08998934f0f8490d899a93430efc1008215042e26a40fc89a1286227549a58e19135d26664cc820113a12666a5d89990402085410b86eb13aa07243de921707720eec1f889af269626a24d1c2011341267610089cc9333085410b94312975264668489e685f7072490b40f381e60aca081c10305f526164d4810903e22762375c9ad0212276a1dec3bd13cd1a9e00b86a70cd24864315871d0ff11a4e306939a8c530814544462580c20f8c20b94dd15c518862dc93808c37005c10a933a831f08040c74613962e08046014411888e045ca56440f840229620c7c1092bc500a601482012bc500a654f8ada804b279458b401f9bbe3e6c1338f28802f26cc00b82010212277a00bc9b3003e005c2f48f591345005e2078029133a063c310861b0c261b4400b84110d2600945068a21142219ec35f8855216500961008613031e005c208840f0c421b444e989c30d7e21540124411803e063c51186ea804b00a44ce818f0c36184c3498f272165005e4c88207031e21544c88017004a103c07986130c421b444ce8a2114224c044dd440f831e007c7778ad6881b5e744144029831e287200fc99d002e00a4012801f081a27244dd85d3140e063c4e785930dd610442078207130a4db408c916f09f629ac4df86dd133110361008b06831f4a84375818f081e4db465e92a10dd6063c207936d14ad063e5768b0908224a8420786eb278e1f2420686250402270c31492bf0a2650e4491894b031e1dc4425915d0dba250438886b913ce39e41678523134e19fc4df418f831e4a840a5929095db5cfc95086eb081a188430986d115da2144b438b090402270c4e986bf24a6426c2918153137e4eec7144b0993762c1e0848cbc95db2b5cb888a0695af565ca364a858b224ea253ec40500390ace15989e6893f248448c891f12de247488a849e93d33d3c18c903c93cf2c244f3820513ce27a458a8a8517da34e24f4c9e7100227a40fc8b0715ad29062eb94d894134a9c8a249e99412279a4f0c76b231d26962848aed0a2624461008b5e88971484b20435b8efa0674a55824d089617a42f8859f0a6246dc1f9835b06be533c5f18249122116fe2f4952c89cb081c4c0434f93c208044d242d3842a4d12126c4e5049a2904169824b01521a24141424d88961394298859f033a554c2df91b7049a29f42e084410efe186c30c860d0aaa17a44f4834f256a5b6ca198d450ce61a24a198d8d0fba0b6467d80a518f22eda126c77f0c3606745c0835f049a0b4c1e984da953f07e45964a7d89ca1dfc2cf874b2ba91876712825d1f89139630e84e505b129be37f86fb1ef23efc12e8e1e93d30f4c4f492168c3b1394b20819d07e22e02272c59f25b646b49ff85e90b3e14c430e8a6f09ca51e2537c77f28e219ac8ae44e589ca1b3c16944e58c3a29bc998869b27fe167c298819d0a7e15542938c69214a2d84272461d82f24ffc2f4877f0c1a112c0ce859f0a620b4c585861d01da25940a992592db616143358a7c8c3b112c3068b0b27fe15542f487dd0efe187430d819d0b3e) (q (ReplayFast.packedGroup 6 0xf0442888530e96443440b85e70a6219542f98b6b005608dc0e2815f146a2edc56bc617092a2b5a607cb551989302e339862a980708145474bfd840a2a4a5fdc5f326d20844015855100aa132a5fcd5cb14452fbe0f88ba08bbb04242ee4beb8e4626fa5f4c76f0ee629ec4a687fc94cf0eec5ee49e794ce279a2dfc5bf13cd2f965f489e6802f005c4f342d385a6279a25ac4b513cd1de63bc89e697272e4c4f345f78bee279a26dc4db13cd1c9e39389e691db23b44f34a95952a279a554caa913cd2dce5b989e697bb4dbc4f348d391a6279a5ecd5b313cd2f5666489e68db71b6c4f34bd397ca279a5e6d6cf13cd2bb657689e695c72b8c4f3494d929a279a363c6c713cd1b1636289e6854f0a9c4f34227844e279a117c22f13cd0aae15589e685470a8c4f342af855e279a152c2a513cd0aa615489e6855b0ab44f340ef81de279a14bc29713cd0a7614e89e685370a6c4f342938526279a14cc29913cd039e07389e6844b08944f346cd8d9a279a365c6cb13cd08a611489e681c7038c4f340e981d2279a5e5ccf313cd1b3e36789e6978f0694aa949ef93de279a076c0ed13cd2efe00e9038977b2094b4396c718d50b3e16789e6977759fc0154bb78fbe2ed65aa87a8976740cc3c39078936726cc7978f3505fa3cc25d6c10914790a7e49e829e97570984a214ba9803a42125cdc6b30c55283e0d0835e802f005c50749ef802e27ba169c01705a512d600b84b48ef3005c3bc4b97802e58525c9c0172cad11ee00b847a9723005c9d346a1802e1a8226dc01709b51efe00b87be90bf005c42f4533802e14ca2fac0170be90b4600b82d08e4f005c3934aef802e2bba47ac01711e92e2e00b95a0970b005c9424239802e08e25bec017200128ce00b8a3296f7005c8ea46c3802e1b0a5b9c01728512dae00b95e09383005c4e04b61802e566a2a8c0170aa12d7e00b923a96ab005c8bc4b3f802e4cb258ec01729d52c5600b8b849627005caa24b11802e49ea585c0172d792c2600b963c960f005c93e4743802e1d0a578c0172c5d064600b81908ab3005c2ac4aed802e542a571c0172979068600b81a08fbf005c3ef4adb802e524256bc01725592b5600b91289587005c9154aab802e43b254fc017264d2a4600b931494f7005c90c4a6b802e44d2532c017233d288600b8dda82f7005c0bd495f802e257a4f4c0172331262600b90ee92ef005c878494d802e4342315c0170c5500ae00b802a924b2a4408481f1154924360d99032920309644648901118b2314486826904d637ea486d1eb1eb521ee2d292d303720704afc8725832e44e2312c14d27b50e4600b839088972054b9d4405830a06240299730835310140d483d387a6279a202c3d503530bd4181834921820d4c0298295035206640c485712e6224942f38ef8835306a44f343718b0215c492141a986a60d24b208405052a014c02282f50606430430c86110b0616042b882cf0352215477c87a90d2e149463d41a986a60d2400781a92c8215c417a82cf0606430430c825702fe10144128053008a18442c185812ae60dc442587a907f2341c33a869718f6148c0a58a6514f6112c43d81db065e2e44ae189771f622e321b8c3530692003c0d4964105ea0b3c18190c10c32095c0bf8405104a0a540298045112a0dc2225ce8f1d620c647554405880a160c2b887a7052a0d241a98045001e0bd4312872513d20dbc0cc964106920bd418190c10c32112cb9447258c4a10142c185710f4e0a541a48353008a0bd418190c10f8a4ac49fe88c92c825ca401a82cf2c620d5437a83bf0919189620285830ae21e9c14a834906a6014c022800f05ea0c0c86087c50c3218448b187f9031217ac0cc96410e4a45749fe88c9129a0b3c312889526f91c9617a964106920c0c86087c50ff217ac30c8df508970fe412b82cf14d510162c185710f4e0a541a48353008a0bd418190c10f8a1864225801d26624ac49fe9641080a0b3c44a8d0b131215f61b1837d1871112e8929728852b0bd4181834906a6012c15983ab0afa2a7c392844b052a243451049e98b0615c43d3821913d240e2510c34906a601142c1857105ea2144b4387a7006a0dbc4f4cf5b06324172486c5e903110a560cc96410332112c17a83490606430430c8353001e012c12b82b3074201142c1829514422144464803513ce27a4167887a852b0d240cc835302fe112c17a830300960acc8608619001e095c02980450022187c2c185810ae21fdc41288530f520a5433a830305ea0acc1d083492182186430882cf1a0e1a5c63d852314ca29ec43d890d15560ff41f54aab8402074c1738e6294f727a48154a6593b208044bb8363284925de61b8c350c9e3012225c01705ea0c0c1a4835300960acc1d5857d153e1c948608619001e095c1d08053008a00443e2861f0c22160c36b86a110462094532844b0bd217ac425818903325904167869506e34df4312898906e207c44bb4625ac620d5410086248897005c17a834906a6012c159830321820e8439186d70c3e184435083ab0afa2a7c392805310aa29ec0bf81990bda112c2664a7b8ae2160c3d482f506920d4c02582b300220c0c86087c50742208c5328723153e014c00786190c2206a453d916f1aed29ee18182b307420b64b61937f1bfe133453d8a59205e47bc8244a9f8692) (ReplayFast.packedGroup 6 0x280c44c887110fa00e417c831301ae036c25084ab094e406c80e805324c21a9c37b90272d1a3aa40fe8bc493372ffcb24498b84b209d426982b91f21243e1549744917722ec18982f91a5522ee67c82fd19c11bce4dd86f2917304ec06d4835a3da2e620f5c7e50b4a06743ba83d303d60d748f0946510a251d2403d3fb2c4255aa1dcc98905a60ee23f7c2b509a51f9616796408f0b262c9fd40b1889a02c2379ce4305fa3922376c9e92bc91b9644894088dbf17cc5e346a785f20c4c810461387e259022ffc87d0005177ea2690be8b1f01b49c6428f80720a3a273c5ef09cd127e14f8890851f02ec20d887910ea2fd45ff90bf0bfe0a3a18ec31d1dba3dd418a8f50863b0c7478783131de90c76188831d20910f2e0bf8056878f2d2c0fc8ae4872304240f88a2285b7144c284891105b50d9628e850914e10d7e8b4820115a10ce63a0915e85b7144c2848c4c859b14245d142bb840229d20f5c7750b4a06741e885f107e655441af866d05b65194376943e837f06743ba835f0b4a25a416d81bf2256516a0f2c1790055076611e969c838b02942d285230249068e37992f8804b00941e881c50346042459641c583b207aa012c3d103ca080459b81c503b200920f2c1c507a20aec505876903ca0eec41a8612857707141e8820517da26b20f5c3d1005107961e882bb1c3207160fc81a2804b068c08483d1038a0f4c5968b2b16720794505820507ba4b5c54489790332081c45d9275148603f408c86132e3e2ccc01286e50599079608483d1165a0fd48e58628838b38640d1c3d114722e520b5c55b2b6a25120a2c033043504161e58201078d03961b58a8d165a0d9459e40c785460134063937101ca041440a804d0f6e2f2c02683cd064e4372082c04d01ca1edc2f582110ff64f2c35392b081cb0a9c02680e507ea0412072c04d01ca5212082c11504222b0c9b9805502960e42072c04d102a031c9b8821101ca014402a8227045e011c40888551452549c082857106e24f543d4410591a60792072c8151585031e02685210232124c9b693790b020394406881503d616ec06340e582325212063c1c717f50136063804d0dba4614604404d81ca01340a2968702d62d4c2eb8105092645bc5ae8a27059e2c12082cb29025212841d88b6d0a1242bc29281510296054c5ae8e871daa38ac5138105005e081419c8bc482d7039402681452d0e084424f81a3163607140b583b1169614242c790af0b2214945a3416b8a4204647da80ed02d5163e2eb87af0a1217ec963891c838b16040cc81a526da2a3459e8b4b0b2a0f9c3b685091481068e072804d028a5a1c0948211094207240e285810346067c9b685510762177c74341c5ad0e175c2c7891d231a1e14b1481e3175e03f408c83b10dbe07145688b59215e05245c541c58a4a4a2c0e290ae8f0b163c48e82050bae4634547852512b20ec43f28a928b1f1ebc88a880713360f5c0f580fd02324a7c590449fad0e179c2e885b70f5e1fbc3c288b9151a2c6c5b5890f123a247c24f911521be2d3cb8c88070b1e2cf41eb91111659243e2e885b7231a29845a3850922de2d2a45cc7851172243c102918d27d62a3c284916f1525243e3d7891d123e127c88a90df25ae201c4cd8b1907ae2c94888890e8fdf179c2e885bb0f5e066492e81e307ae03f408c8807076225ec263918d0dbe2d645b385250fcb142485746df957647e45ab40e5828a04245bb8b5101ca16ec2f38b6f040a2a640cc81e301fa046455d84ac81cb0844072804d028a5a1c084821102d62ddc59386e11d0e04a425085df854e0a5c00190b91ff611ae43a86a301764b420b5c3b11a0e4db4abc844516e505160268145054605aa0a2c3d1028905ae36780ed02d62f72075d217076a0fc49fd40e581ca03ac5888c1082d7128c1678934828b1b3c0768bdd0fee17242f587e50eb21344b7983c0809b177c428814500aa28d4026915100a2004c2f588250422214c519816b0fde042426684d109fa123c235810914622ff436f8c02946350e445c46df8212247448194990dbe1e22235cb6b16962d1cae993e3287105ae0638851028a177c02a8a35009a45444128ad102d62dac5a98b4b168e50e455d891d01fa240c88a8a3123762cf20b5cc13104a21440a28055009a454451a85df00a22f54108801310a628cc0b5820508d62a3a519c5a5146508ae597867f15e505ae02a804d22a25c7c11588b915a22f94a1c891f21be247448185eb0e221ae426884a3091e1ff43949351182a2a3c0b58b2e982b52645fe4c13904a21440a28055009a454451a85df00a22f545688013042221442f5885322a2209438a87130d72574c25187fd0f3a28cc5f2c7890dbe2ff25eacad1129e131c4a2890328722dc45b38b590dbe46342d4949895a314642848b568bbf21440a2805517a907162848b66828b21440a288530a4a17ac10885f30d9e03b45f28ad10ffe170c24a8b110bbe0a8c5e54145838a08442f588530d9e03b40a284a305461ff416794e698230724b4141458bd60f443a687fd242a1884251814501ca2ede58881e296d7031c5a64a35a7ee214a0e2c5f3078214c42f38851038a125c0e385cf0fc628d456841c58782214c42881c5146a205c3a585e70d9e03b45b587ff147e24d25b5c01b044a5c7c9c94a358a6212c4a4941c58422)))) (q (q (ReplayFast.packedGroup 6 0xcac2da853100024b542e1847301ab0a94267400d847e15d42b487a9065617142da87fd001a035442a8c6b006a32546c08d8f04da1e1c1878bdb044a30ba11fc531000215cc2b4802d047d0cae2b985310ad200b4000423f8002359438d41d7a1ca00042988ac525a9035669d80010aea15a438d87a91a6e1c0c42a8d428003278c000832507a2171c2e28297076d000600089e301aa0c9c2e285c707a2470206ac2a50ad215cc567947f13c60f4456385c50a6216d43fe873904022b5c0eb832b18be314c29d85c50b6a0f443fe820101aa08fc0a98a76865714c457587d106562ac20ebccb11aa6075c669473993c62b1c1e882250b8a16d43fe85310e722ac45b78aeb160632c2575caeb095635bc3e88d4a95d7329c3e88cb68e73113439c8aeb0a7617142da89e307a21ff4563832b0e72113457587d116ca0894581c50b047d2bae6b78cb703de4d8c000c297000114ee64c853b19512b5e66b8cb703ae356a568c5c70b8a14d429b83b5076e0fc417949e38a6214dcadf85730ad2278c567c48904fa171c2b48573090a15dca5889ab0712078a4f1c5c70ae615dc2b480472c1209ec2418153295e53dc4f14ac78b8616d456382a709a12b1e108853717260254562c5c70b8a170c2bb85b5021e26ac2928baf03c604545fd49bb8a26147452546f38de626ec7224ac182122dd2545cf3919c204ea544c01d211129d61d0833494e3149cb204a438c2e18345214a6d9d463a8437f8e9e94bb4dcc5c88aaa948716744d34a05a19e28145884999a066098c7d445718aee15cc29b899880eb15b42b88074948341e43048e04931756e4015495984562cb2025c043009606e23dfc53717211d960d092050055063e0c78b2c8a031404927473b906e1cea207c84b11d908ae115840e8c531b5c5bd422b840218a41008207148608ac28985190a122cc4597918b166508ae100876516761f0c4248199040e290c5d786d714822ccc4c5811912b2247c49181e32b522cbc86f894b0b76171c2e58a6504561efc36e8b3109f647a4223816717164d2459a4a418402081c521884903322c5c8fc8a40949b16242e994390c9e247c33a90df2ab929063718b2f045628e64a2894f1206131c99285a9231908ae3898a6d262e08aa3b2c8490402081c5218b170332386459586d7068e25e44bd8907098e262c599970d0a122cc493a943901fa2cd43b2928b165d28d642592e523ee31bc3738a20931706641008959165e4c3c36b8201040e2a145218b310232148424981e32b524de464d802a8c4f189c4c54a338c1e2b5a4dfc201171d269e4f68bb4905b20b44d3440d907a1032415c3f5137d0fae4158a4081ff04a407f410182020faa37cc3790df128c6131975c945b0294ac147658a0e1d92361c6110d8528a602095708d4f08543534411811a10424f3c3d313cd282e52e86d693db2b1c36b49c193da1b5a311c2170e4218aa11cc62304711c9e365872690ff092c43f48598af62702417c82f10b11b0e00a86c286b316e4912411f988a08045ab40fb823e2b141ac80fa940700445014a09aea22c6a501c015002628224edc25f1bb10d661ac8ace939f31241008b5a933301d401541fb840207ea3e7c3c317a11f3658183bf15ed1f2e3e587cd0f9e38b23e6c7cd0fa238a2047cadf174e105c0478b94931729ac65a43df87060e0454b410184020f7c0808b2887bf0f7c1f0832e870b08041c24305860a2b02487c6cf0999230e0848af6916b0a040a382d890cb2b541db47d7951626c43eb4805969e071c5b146f984020d845a146c184022c7a353c66117350ce65268339162a2d8231bc1091679149e0848a4686ef08041bc8377152d11ae1ba836317310c1617a8aeb13b5071e0848b4e82775d1409d82a90de504ee0e3974505563d1409d8f43060a1bdc7a34305838e04ec7a1890f136602ecba282ab1e8a0c14382870313323d2c23584a109565a3479f8e8d2c9222bc459886d110a18dc296977f0a4e439c0948dc509aa112c02d8f3d021518de22684731b8a09b4b01446bae8a071c155890f136604ec7a18f450e0a266431b80bb060a0bd44cd846a8c6f3d14017803b1b8a3cfc0a9944108e63c7429582630cba13ac3388e8c88d702ec505413bae8a0aac48789b3038e3d147a48305139e0bd4353813b0c6e3d1c2358a028c6f02ec35186370df2262c7a588af116a222447788650d82230c3e48f3f10aa191c23887a1230e3c7415c8bab1b8a0a049e48804940702ec5018f3f0076282e06d8129141604b47464a0b89d65a6464e4a038c8e11c44f582cf050214ac6e284eb005e3a3409580da8277071cba282ab1e8a1a9c48789b30176034c1828999027611ac06d802f0076371479f82810eef191c3bb446b838e5d141558f45121e11ac4d9499b933621d2353c305094212ac353498b8516352474691571e39243e14c97448d4f129c79f970b1331071eba2831305f2243c03382991f9d019e37997450556409417c8313060a0bd436b8a031bda262c03381470d4d019e754806702a6407451786fb04b6409ca208f9080cf0114b2095a9021e06d40f181c70056019c0498f9104b62eb24c5c2f9062604a4353812d1d511a9e35384d304b20b62353c2f906260b64140827513161a9c7c890270e0a1c0c15a901d205228b480c4a03826e02ec155902504ce) (q (ReplayFast.packedGroup 6 0x4249bf9157119207941b3833f048a3cdc1898ffc848b09147b68dd31f06276c796424586263f2c85d90910fde3a220f2d05d1eb63f7c73394b50c7e27e20dfc06703220864012840513ee0e4c1cd83b905560f4429c81e5218218640df964102124dfc1b38f5b20b23f7c81f82a922ae399c7cf910f056a22bc26988ef04b2232448d8699208106fe30c8611037d07960c88219080a07942b78583048a38644d592db23461a6a208c2cf13bd0796122853100ce00944e48e19135606742cf92db0fe105fe0bf81e4880b019c0c8821907a2191418f83b90ebe14e4a40930311564c14445844d04b21014012841124661f92208c36702121f92202cf5b083241020c8c3b900ce0f4436b80250be21f0c8f68e0d080a31ac4fb864511561d7ca7c9481260a1d742a685470d421bb49589371072e537c21f8191276e138c242440587a2057c1c994a310390ee6033802507723c6c1f7c3d318d50ee63228067004a0f441e9831f18d62ee218ec25d1bed0bf614081c2805b14ec100802c837f0b3c34a40c382ba4ec2033c3d310aa030c03387e5033220c2061c0c300ce1a443cc87a107a206fc674885107261be43f281e910b61614a5b941a837f030c03387a10f3606fa065c0cb03c50bc629d802506be14ac6048081119906fe1c990cf033e0f440af8405262e5902061c0670f360a8c06183d3004a1a1c4e982f128621f920cfd12f135504ee0cf81991859019e03393ff10a1019e3cc879b054600942f880670df245c4aa88d310daa3e3c17e813b05f23caa033c815037e019a178c2d3073645d20dfc3d1053250c416c937f02322faa033c815018627ac33087a10f360a8c0df8299055220541e887c30dae009416c952f00ce45d417893710a464bdc1bf89ab063a529c052802b0d5210841ea81f907710f562898a228773144c5f78b4886ff4bdc21f85230dae16bc0c284110055019e1e887c3102a54bc42583d510021b5c012862b06fe1a7c35883b913661bcc2dd80bb13be5bcc14688b100ce23745ce8f8f056a1cb468683ee837f0f442f881bf13550dfe1e882f3218205849f089aa86ef0ddc5a7837f15192746a0d85f10dae2a44179801b02c24c2a4c3c40703f229c237cc3d3130d16ce9b989aa86cf1be45a783671679100e55f8b4e872b0df4556430795ee230c20140c3818609561e988548187192432186450c8e278c12a87a10f321a34345839507a6214467483d303460f443e1829905521844012952f05b21a4c8e580c3032e0bcc64489b30b76324c4ef80671f1e2e7415a872d137e287a061c2d923960f443e1952f07a6068c14c82a90dae009489790c113be322418389b30b7605740e6858509ce324c53280671f1e2e7415a872d0186216c4e8406785fa019c1ba836314223e021cac9e307a21a3412a864507a633a40df425584aa0fcc1ca425584aa0fd41cac85310a21a349ff425587a60e5412a83d10c921914506912b0726183401288550d1a095c36a8f8e872b09541e886490c8a28348958025072a0e4c4d982fd0b6622ee1e988508b67009432483930c8a22ec09d82f90c1a20547c282571e561b541a182b90d1a1be4602425593c6191c32286490c1a0094298859f2dc65cc42d9885110aa1dc41fa839507e60e4c154868d1366095436a8f8f05fa019c79546d593be1cb450f81f10da9287e59e823d16351cb610081f90e592836b95802493c70f444d5861105320f4c415885093b70174106c2b50419273e4eb8ba1173e0c245d24355a192018454e83548d3b1a7403089cf0cfe58ac1aa49d1919a3f547ca8f511d5a2acc82243658b1a08041b249af8f86214217ec31305fa2a2a4c3c393034503360668e1293071d543a2824d0c552126103899290672124419871716a525f600d853702b654824bad58d174120de2d2897490630b3c087480b8d660b4c5aa880a8fef0f4c3fb471783e2080408487168ff30f4c3fc478797ba1b3c251474f8ea61b5c3a0874f181e1124315407380e601c4b8093608e731e1c39c45039596140c56444dd89ba50c20ebc20703ad1e3e5068024815b02b451e40b381661d7a3c3c7871f5e0974707478784d6276a39ccf691e4609946e541d794a6075c52a46b78b6e1ada38dc325037115f62be837506f20d845e1457d8afa2f3c1b38bc08e071da42e988310f1d180e7bf8f2d04ca374a016c02d14f114ee0168a5484db0814678426384c609b46e1433181520a0a195d3710ec5040e0818ee8855f27441008a1e847f018c01541d783f2080406a810f080e386452283dd25ae25f447381d72cc208aa0ebc1d72356293a0ebc201148a4b5c4bd84c707ba075c528836d1de5075e06a9439033208044c088010b4a44bcb4d853302fa591c100898117221632016c1d7021200b20ebca4703f2101c70c8025040229141dd934b1d71035641b8a70805b07c4203400d801a07c44c1400d930e04244c14001801a000429892d50b8615cc2da8569005a26bcb7982d8801b00343e480010a62195429a85730aea15a4016827b054608943b1916510aa31ac01a86031b0d003629b8531001a0f440008055031a4b5415785c30b6a0aac11f84ce801b000406a800d000211cc2bb832b0662075a195c0010a6e44e4000823f8a624b54239857721ca2b1206ac53125aa170c2b985b50ad200b406a400d801a) (ReplayFast.packedGroup 6 0xa64033816d05563fe20b6c9f10532019c0a3815302da3cdc7528ff5145e1bec7fd94411f1a096c7ef416d83de01244f8806702a6051c167816d0942129c9eb8f77214a35e476482311f7a517ca32860d0efe10d45f3859b014a1b7c3d583548463097c12b416d8176266c0f7804913e2034c0338153028e0b3c09480250006036c100803902da33ec771877707723dfc0f580a52aae071c34e41ef8532034c35c8153028e019c0948e7907d600ec0f78ed901b602ec75241ef8532019c167812910f223bc0f7844d04623fd422886fb1fee3fec34d89eb251e19143b8835d255d0fae03389f105323fb47b78ec10d4600e476c887517fe0a2c493909d28823eca1e3c1092c810eee196802a872b00e42ef436b860e080457a433990862d3a195c6b30d410aee03396c901c908d6155806708f211fc23684cd1cf216140d283c6827715e4335895e81cb0bf470c806705fa0394211813b03d60f441b582010776450c3c48205105a2a1a09dc1eb021e0bf40848b5300ce0f4436b80e508462d443d785d7081607ac12285950be60eec0b48b490bce0ce409d8b470e52386c8c64169846a37c4889413b85fa042403383d101ca108c5a881c916a607ac12285950b3a459c9ca939302762c6c0b48b3d0eda0f9c2d983eb2b520e6415d416987e229ca072c83302d20f4417e810903d60624033832b01ca3bf20b4c1eb004a05a410282fd021207ac3c4832b13622a1c01283bb269500a60848201005207c41ca8ba689573c5c78c86f71e29021e019808687970b3c5504397a6be088a1bfc68d0cad08be1798291045e00aa1b8ccb50c550d761b882a303d60d741e98bbd13550d76033835d00490dc6033802505460e4c1f789f686bb0e4c4fb432b9c320bf60f589aa84af197433841eb80ce169412b81eb0eea48240ce835d0cce5bf20f5c2fd07a2201c0f542b1ac421e120f5c25727fe019c1e882570562019c0f587710aca0bf432285390f86383427082570d2e0f4436b8b3f07e61854af285a505520dc4009839706560dfc0dc4397884a0f2a1b8c06703d61dc42b282fd0c8a14e43e18e0d09c2095c34b83d10dae2cfc1cb95e50be20bf41e886d700ce438c0dc887b02b60dc44d4895f031907ae15483d300ce095c0f586150a720bf42d283d105620aac1e886d700ce20cc3c78b0713be232405281532846133425541eb8a7222a40f5453984ae0b62255ce7917f108c601d80bb221e12ac11844e996a62cf41f48ade85fb019c2d282571f1257e43d2876f247e0f448608955004a27dc8fa883284af095c03382f1ad2a5b8212bc2fd07a6019c41b85a507a21b5c274920925521eac2c185750af61d9c3b882cf05460aa43f28109005a072428e85390506095c2c7801b08d21d3c89c854d12be4e7449782f08a73072408480a924ba0f5c0eb8b5316a22d1c2c883ea89d30a0427442fd80ce1e948eb82fc89d30b3c2d28dc889c72094b6444dd82122d42257c2e9005511663a287550c5500c68198f0520223ea4702960d00620174b72406d80da543220cc3252b8110160bf859f0659100e2f784e8879f09747e1406f8e0a1bdc823406780de019c4d543c792ea07e41028aa484c7373c134826286c339f473d86f71cfd0aee1b0811905750d862c685ad137501be1e9806710a221541fa937f0ee245c4087811926e20f4414c882a80cf01bc084806684ab2044ab0406780de07c4b20806706c227ec1f183d3091a17641558201004a20948c687e5123e277c86f867f0bca526c20b82552e810d8603783d303e212342ec820100ce00944128ba310aa3dec1668361083205bc37543618fca277c246964107a21b5c1dd839b0dc6289c1f180a5096a2fe4ba0836085770f4436b835f096a0b6a12ac0ed2ddd01be037964100ce0f4c12a81eb080607e424685d7104a1f9415d89d486c320a41e7927e857700940fc8add06c20eec56c872d07b2102447088e5118e131c2af918d0bf6101428489fb078d01be25782bb095e386422c83d30332100c0eb85f307a21f0c3b883f51a0a208c662806f09e21372257c4590332100c257971f07a6464c0eb44af9c3211642d283d308060f4436b8025077620942578bed28d2472c1eb8393172e059c2718aff16462d045b7889d16e1138e4ec840911c2238c88a90df24922d1459382a113fe12b2257cbed03ad11660cc83d32326213a201c825117611645f6840288b322ec1e98b510bae0aac4da89b900ce0f441dd88250b4a138c5f68adf03d62cf43f289d508b20f1c2848539168e029429d8b490d7e12441e791b1259a23f49408905120618cc33b88ff12de247425792a30fb250e401d87b10e32182a1e7c5d70876156c24485fb08260f3a29dc0a501da28b48ed8525119e280c11b89128a73142433f8a0088b32fb44ea8adf0bae0aac01289fb080a2c6c28c8591231a247449088c72426471433f94e30ac21afc22c8b49082603b42b144e39176291c5f68ce689a708144d84419882e07e494d440587c607e45a343b987a21b5c4d595f116f22eda1cdc9bf15b10d56864867d06a90aee1e88628848b04245464219804a0aec46141e59186042450f41bf87a606461dc8067004a0f440c88219080a27dc0af8393037e44ac0c49703031a011402981e523960b3c208945b119107961558067004a27dc1cd83932c82))) (q (ReplayFast.packedGroup 6 0x3d849998025006238140a990711aaa354c4d08fa9009600bc1598215009a3adc73880b902520514840866113d643cc04d92f70322277a018c025009a3adc6aa8d5313423ea40178f61009639c412e8031210250d44528871006f24345e24031804a00bc7b08d551aa626847d4825d009639c40268eb713d611345d49603114221ac841905711265602017c0251aa635540178273044100be0128219018e08d40258e71010e3814017804d1d6e016c0188f0500a200dc108812920f206ac04a8fa904e250fc68f9513046e006c19f908305ea40cc5d9825720d608fc042844d046233bc25b85f4847f02e411f4257805e016c05c84552c0608fe434886b10de220443b88d10216035c0f6838e8357009410c8235009a3adc0438e0500b600dc0258e71017204a432a973b20d61154b018869110206ac085423589aa031c10cc0250432088604a8fa8843300948408037009a3adc138838d1fce0afc55040c7804a00c478280510d260ec404a8fa904e219b411b8325018e2e0a04ac2cf0129021e012808704323ea20a2c05f058a5d2a043c02502a609ec0a281ac806300940188271028a021c0a981ada8825a12043c03104e200dc0128e0502ce012c73881cf035a06e45414031804a013475b822120e2054c702804b1ce2073c01b81ad178a21a449e81671f52017c094809504fa4b9c819803120f22a1c51882b7010e4182110c0251f52012c02684fd02aa086613d8095804a00dc0268eb715420a5c95e4037804a013475b804b1ce202e409480951c0a054c83882971fce08647828037039e035c43a8bff11020a2c84094411f52017c15b85090219086601282971fce0254702815320e209640258e71009a3adc6aa82192c1205143bb83251f5241ac3129033056e1294606838106d20e0c55c8c07097a306210cc025012a38140a9907120f21bfc84094411331076e4cc9078812b009404a907904b205140d9cccd1f51051601286491aa6355407a4095804a1822025c2a50095021e1d08fe6809700940268eb7029a381402d815120e23d84019903304ce0e2c435889329e2420c043814505ea5c3c18886d7012a1c84782804b0fb643040af81a7268600ac2a8946118d105160128087206605347028f6100660544838804d1d6e016c133838b10d6224c434893d2c72088483c85fd04ee3ea4a1a91052102053c7f34095804a05347029033036626b401290331ec25c3c18891491e09021e0128f61029a3814819803302a241c40268eb700b6099c1c5886b112653c4841812904320d3c0718087043e051483c906b05ea02543cd93af060906ae0ed80c720c103663228622818f20545d4404d804a2ea401282cf009a3d840a59071028e381409480c720f209ac043805d1f525064b4240c7804a0b3c0268f61028e38140a18e71005e052c83881292ca23ea402e825d012a113413f886910d624f4449821b217e17f431f943b21060cfc3cd857d20650256012869b0f3640cc841838b19ea53c2044c1f32876340c8304083804a5a12026c297004a050c7388fe701760acc0a59071028e38146a98d55009a113422b907904e609f49ea8fa921023334b0e404d804a050c7388fe701760acc0a38e05005e052c83881291aa6355411a804d20d6121c25282731f52022402e89170105013601281471c0a050c159808900aa052c11a821120e2013496a80951356495c58e89a4812b045408c811116222e2c38382010a050226012890c809b00940a58143046a39c47f380bb0566051c702802f0252128406380d910f221b4044804d135502260128e05035602542d180890106096402e8fa923c2093a063c025083a050c0a587ff25de0acc73881cf1e0a10641db404d804a2ea402a82110296354c6aa804d018e04445888ac32d0a204c87a4235804a0acc838823520d633bc1af4235804a39c48388413094a133468d4231804a113422a843520d508660128ba883df0f6475c41eb865227920dfcc8d03e23234084883d091906d60128a7c81cb0b9419b40cb9c460f3c7be402dad4626aa012c025005a0fba033c2631b9e019c2768dc680cf09ac515402d83d60aec66080e4804b06d403380252d8e0392012c1ef004a06fc01681b50196019c15182cf12020862012c1ef004a0ddc0dfc02d0252032c14c80671bf63f7c15482a31cce06fc7ad80bb15f6414a0f7c109036b0bf415181b4836f4bec5cc41b5837e00b40658067118a10420c8cb1124e900b60169641021e07ac1548067004a0f1c70c83671cce032c03381371bf500b6033802d12fe261a065c2a913e2032c0338e67004a0f44725831105f2390472e815f073a0e4c1e982bb2012064492e8e832c8209a4208416d808602fc11f40cb82da59044f8802500ce08c40b68bb9139a07bc1e886d7021e07ac0db81b50a660f4c4bf81c91c320e643af95090a9a032c49b423182da59040f783d11c320ac20f7c16d13e2019c0128f1b13ee043c0db83d10dae59041c9853282db019c094816d03de08c41558153059e051c8558ed3046a42e426b95af00b2017ca2d8fc6846b0aac033816d13e2034c1678d871b1208c4012866104ae222c3cf81eb0f2e321c82c823506f5095e0338f83004a42ec1899058846307bc0b689f100ce0aac0a98f832166051c85586351da61bfc85c94411f8e097c30286e483df) (q (ReplayFast.packedGroup 6 0x10e0128f6104b2181443090331122415c188821f1e0a41ac23994228083018c2759382807700941528f6100623ea40069081005e097409e813120e2229c75b4037889a14aa018c025001a420401794411c0a00c4534803702623ada01bc0250cda5714baa82b280630094006908128823104702400d801a0a5c0128fe7004a00dc702800d005e00c41388fa9057200ec09881371d6e39c405f8b88807700bc75c4031804a00c4006802f054a39c409b80ac806f0034017827b05b100c6012802f00623adc00682971fce0afc1528e71025a3ae2018c0250062381401b9157036500de0128a4100630034152802504b200340178d531aaa00dc0128e71001a00c412c802f052e3f9c05d9071008e018c0578fa91a9222cc43e899920f211e4835803b094a22e2018c02504b200340178d531aaa00c401bc95110fe32e2018c025001a09640178063008e02bc23f81da801b003412c805e801b003401880250cbe196c0214031804a00c47388037001a3d8402d907922ae3ea48198041113e224c6ac821f20ae0c448358d7d1e090106012903300620acc0208e0501123d8202dc025001a00c41598e710082381401b8f61005e354c6aa863518e6224444d893d11be016c34186fd089a1154842906b0a5a12dc258805d00da173ca4989ae80db0094702802f03ba043c09b81c31325017601280c9005e354c6aa892b2ade01647d4942d05860e9c830405b804a01047028f6118e6226443880250cea00c41598e710082381401b800d0dba016c7d481370cf609fa02dc02517521e0c42a88530f6e03240178d532ade0564a4b8bb32732420c3f49502806300940208e05006e00347b086dd005e354c018829b1122226c7f388df053e3ea48ab8d1300da41e431a865b0096421402d86830f062ecc841885510a61fa43f094972a064e6202dc025005e1154b58906a809700949a74041804a003445a9079004a3d8431a800d20660104017821d112224f446082d904ea3ea414f81f31fce418414d8e7100b6012c782405b804a018c022861b02ae057c808834305bd012e0b381cf12b20e841994043a0f2455c7d44037804a010c83c80371c0a22d40064043804a1bfc8384041804a018c7b082f52e1e0c4436b8f05008a057c30d816d056500de0129071001a3d8403b8033006e455c7d4903324621454320863f20d6420c020821b05ea5c3c188913b1e090106012805d1ec200cc15e8898806f00948654031804a31cc10f90792cee41aa006c025001a3adc7b0802f00623814021829b1fce0a2c4578bf51112012c83880371f5209e4a69907908e640cc31a906b04d2010485f4037804a00da025c02500623814006829b1fce3adc14586ff20f20a04457888917ea010c7b0802f1aa6355438090850096199c63a94d31afe06742408479157a41ac44590571451012e0128eb71f5200de9999434806300940068eb71ec2009414d8fe7017a0afc14588af11662fd44428c7320f200c410f906b2cee41c426b863c8063009401b400d804a3adc7b08e71006200340258e05004a04ac01795671f520b1475c404b801a00bc451400d804a3d8483c8aaf004a003483590791ec239c40258e050256016c22a96108097012c13a805f805e0b62025c0251ec241e473880391f5250d444f889324d500360128f6120f218d47388039017200bc819826900963814095805b001a021c7828095010a113402f9423210502560128f61206609a47388039041221a443588571126055cb1c82f52272415a043c26900720c440d88d732c71017e0129079206609a4a7883c9113101362269422809700948198f61005e012423994d31f52513c188905728463c12018c0250dba5a1401280311c0a3adc7389071025e02e4b7f80871f5100c60128eb720e2135c738812f01721b7437f90790062009475b8e7120e204bc017906b099a3ffc252881f14fd00c601290710c8e00dc0128eb71aa635540a289a11f5100be012805f1c0a013475b805b012a00c483c804b1ce200bc7b08039017204a40aa84fd059e31cc57d889111320754440887d10e2036c0428bc51542113c22a81ed02161b8c47e405f859e017a00ec0250039017e012815320e20254025802f0566013475b8e71017204a40638fa9028a420402f88f303562ea202fc025009600bc1598129009a3adc73880b9012a054c83880c71f520514840803120f2197402f8f61021a0ec40d58709210906ae0128095009a3adc40a906105820f2a086c66b0c32183431a8215007202e409484d5152213d4249926b072a224444d82010e2e220446f8bc9021614440308682818f00940a9803103590256012803120f200bc5578f60806300940178f61012a3814018803784ce40ca018c0250062183401b8fa904ee0944026804b005e46ec04a8e050c8e41ac3168e711ec23adc05c8129043e0e5444c8871155a07b45e24037804a025470280310c8a420c0178f61006e224ca789032806f00940268eb7009639c40178f61012a381412e886b006d0256012802f1ec2013475b804b1ce202e409481532dfe41c47d48095010e420204ac025009a3adcb7f8fa900be054c83880310c8e41ac316804b1ce200bc7b0803902521a4c26a8095058241842258ba8812b02e4086888311de4332043d333028900c616780251aaa354c4d08fa9005e) (ReplayFast.packedGroup 6 0x14ac273840325321734a2c436b84022fb436c4359840208141ac96a317da2a621acc20117da2a5a1a7c6e30a0a4dac51389450b52240c992433987ea07243e19341092634142ba85370a6a20845c88a9109d61b0a08fc6b9047d03ce08f80f304022d740fc834f07c5047e08f80f381e635b208fc201040e29240fc833904020f8c4de8b7b2bd651a45ac80fd1576047a1a7c201040a2fb454743398402300a183c85500690af6100820503f22a5c8fc8ae8836b277c550830704020af4582834f0be6081c1028a3d15060ce44548b0b06d62bcc1a3934b12f206d448381c90f7a57aca3480fd15fa375455d848f22a62bfa19cc30704022c0419c897912960c1c1008205150606641038a3d15420af458286e115ce468c57c4339860e080415e8b0521f22a8215ec2bd13bd0bce3b888150dce1ba423f42bd860e08045f68a0684ff11342508415057a09fa151c109163506fe31182a2836b1f3410087ce830f408c1808f1482df06740cb82f2820f04245a4405d867a333c1a2402dac824b9c4d54027904a00b46358027070e4cc2016c1bf004e0fac4194027836a20cc41281bf108600b400ac7b7042e005401382110dae0174809874d293e061a016c359106600b40df882502de0ce43b885a1081e20cc0b7833909c60f5c5a48b1b06b21b7401681bf104a2d2cb63877115be041ca95890b135622fc46d88ad167a57ec57b416f90660d641f7816f005a16843b881bf104a103e25286e70dd2103c3a6931b27e61d0c352416f83e20fbc1ac8833005a06fc412937102de103c3a695230d4905be1ac869326e204245c681bf10660fbcad28417005a16843b88825172a05bc8f68d8511d21e9c41a83b50d221a9c69885bb155a0a8c235823d2c423b921f7c84310090d6642181bf10661edc41292e310090caea4483f50656031a016c843005a06d4402402d837e20cc412802d081e1d3480987b70f4a217470688310d2d00b60df8833005a06fc41992e5104a16942528c6f25ca4dc434991ed0ee21fb487989d106b20fba1c8c3911691129e53d87f8894b1b5c51a81be89030c0c86080be88ff29acafc447da1e608fa227c7a50f561dcc53543a5801a043437b82568097012c2274025804a0e9223dc02517c111b60128ad0889f00949dc4423804a2a22208c025177d103e012948a8817009449843ff804a1e1a1f7c02529c10fae012840e87bf00943e54359804a0d621e9c02510c90f460128990879f00948e343cd804a2fa21e5c02517a50f260128bca878f00947f04353804a0d4a14ac02505290ee60128a58876f00942df4017804a005a1dac02513dd0ece0129230875f00943bc439d804a11ea1ccc02526550e4e01285f6871f009426d438d804a2c3201ac02500690e2e012847c870f00944764381804a54121bdc02524290d76012893886ab009490b4349804a2d7a1a2c02518ed0cde01286da860700941814323804a0f32189c0252c150c460128b0885fb009437842fb804a259216fc02512290b0e01291b8858300949df4103804a040a15ec0252a290aee0129056856f009480342b3804a4f3a158c02527210aae01293388553009476f42a3804a25da14cc0251aa10a2e012907484ff00948364279804a1ff2139c0250ff509960128eb284c700946ab425f804a41ca12bc025210d08fe01282b2846b00948064231804a353a110c0251a99087e012905e84330094780420d804a351a104c025076907ee01283b283e7009483741ed804a41f20eec0252061076e012903683ab00947d241b3804a39b20d6c0251b3906ae0128f5c831f0094817416d804a38da0aec025076d056601283ae829f00947f14145804a36ba098c0251ce504b60129076821b009483f410b804a4222079c109168d03ae249930681b708ac0c740c7804a5aa205fc025069102e60fd8958815b03b40874095812a2d3c1c38a8c812b08041ef4085a08e413c382905480bf388453789128037009436782b301da017c00d833313820ba45c9810f0372024c16c401b804a1ef436782b301da17ac0428537039624fc00d9640810b00941de80870109022601280891ea20c347ae4089804a0c5c6404087804a1ef40e480ea80bf009436782b301de017c04385f301121b5c0c691472c0a0ef40e48a33242e260cb104089804a021c02f81670d9e0acc07683bd0e521d643a687570e8e0ca404488ed2572209404a8b93015a0d9405c80bd821224cc5a640b9840e264c4e38a4f06da1dac55340ad823a2a449144095821213944db40898e9a214c5e64087804a021636782b301da590200dc01b270656a2036c10912b1017e012815f02ba485a02ec99d1435016e23c93f527ae5b1434d4043868a0832020ce29216609947e34031804a3e2a017c3f511e90036012800d21022ea4018804120c220540178d531aaa0b6442888530896341c1d88613004a0fe40e482fb0f7a4d0408785a503324b3c987880b013a09ec0794041804a0ffc8194031806200bc538403b807249aa018c025006200ec7024031804a00c409b8e708077009401d8eb70062003484080430646142c13d82b280770094018812d1ce100c601280311f5200ec70280410087009428e9070808300941528f61001a42040a78fe7005e010475b804300b658fcb53906b26665e1202dc02508fe11cc83c978720d5))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae452f934b267a299c4bd958714950bbe05a825510a61ef4a4f8a4f067e29c410085d314aa1da42c982ef148a07e41b684070aae06640798eb92d3e20bc0da42ef8f7a29c41ac82ee867f23c453842ef83f2101a12ac2552c8102a605482d885d70efc115427f89fa144411d424585260a442ac41e59746080457241d194d6217a0e2c14d047d06de17583d282d70b7c858416982f2179c0bf8b932245023e2a7876281171684687406d84264d840d08be2800314c400083c0805309143b5892112321664117810e803b5904014801d045d00a601487e5036a01b44d585a32c82029490089dd15be009c01a83d503a2022c5d28181294e2b8c337408b935659040529439011e247c05a90df03861cd48eb4029ac8226ac1c880f3005205a40da92e70116059c20b802725c100a601389ab142a0e44079850f005259020b4cadf135602d40b485550bba20ec0db416981e60e4428796411356009c014408f814a168c8f08b990b124834a1c406d95be176404781c5016900a620b94391242484c2c480f318fa4b840b392e7036a19fc96e8460803b2b7cb2089ab07220074412816b00520f54036808f173203cc92c91270cfe1644542807702ce24849709213174a118420993f680532b7c1c889ab2c8200740b583d50051023e56f816b2c8226ac42581688053209412c8adf0bb226ac05a802910a619f4805808f06b62e620e2c9ab2c8202942d18259104a47845cc82d507aa313a0dbc0b513560e4407989cf09be248448c8bf31732488caf1872f235105ae2ee964107222154ba082cf036a59044d589dd0bc62094a7180f3038a2e8c4df86e3081a05ac41441698722029492c882502d226dc5a98adf167a07141a68a19163505a61c880a524b2209408489dd065e2e640e28ba314320e6a036c84b00da05a4b9983910a2601b40db83e907ce0e6a0dbc76d072205a42f18825036e12444ca41b782d201b40db81f1174506de3b6839102d2178c412806d036e1b5caf181c501e607942c893550dc20e6a0f2c825119626fa0dbc5a52d361d344f682ef2abe2c74015849b00562b54571829101a105a619f884b00da0e445a984e90eda05a428989b7104a4eb4542855b01e61cc40e28b4a80db0e44b8f88a90c6e06d40db86d700da0d8c0f2424d82122d4a0f2c8a92e3e06642f985a515e22b6c897897d0a2607947ca41b78e9a27b458541698e66247200ec0db003a074c0e881690bc61b5c08481f10f7a06dc05280270a2609fc5d285e9239e1fe400b87290e96093405a947d173109fe2c49439070a499c48f8413016a23fc86f86a90a822e8c39484912a8e1fda0dbc02701e616443de84a1150a4b844908ba512320edc91b87290e960af40db80b4803b05a425080db003a04240f883e1065e0f8c079827f07de02d49fb874b22fa014c98887f687df0074542892112321da449681b5014600d21f0c01d01b61f0c1f083e3814a00d21f0c4a101e616445428921123209fc1ad92372b4a2e6439492fb016909fe13f841687870294079416981b617741e183e1006a04240f880a5065e1234079859102d10f8601380db07c200d4289815302590f861e18bed14ad0e162c492828437224410d43738a3203ca1b5c48701e50d2e2db85c904e50c6e05480f2862b4d242ed8315063502d605a834b100a080410381f9040a29445749469152d0af61ad824d10a6005a05ac80503f202d2083c505161d02d6402820106d62ba426a80b5057a041a16bc02707620b5a1b5c80504022ba41b582bd857a20121b5c80504022c9407981070a0a1644560933107c20daca4c85b10b52445a1b5c903120e24744bc93f10b56500a1afc25f0802411a1acc1c907e20b940fd434b96d2080462b42bd857a212219cc49304774bd4079420389a618da0e3c385038d07be4b89220838f18dc1b98244820f09545f683f5020e07bc10080f326fe04641028a871526064e423867b147255b2083c23b0da6080c29384dd2d46071c5f6824501e6009c33d834b0dba064c08c83392376041c31b851323b247fa0c9c0f306961b7401381c717da09141a6819304d90d2e01381c717da0914a4b8f070c6e0464151834b0699080e1fa91cb04050d360848b4a8407080c12242cb8a36541a164c067036908ee11d87c907ea0b0c0d182c903de1e0c42a94850656046434942c981e6009c1fa87c90346175c36e8a27059e230a11dc02701e6164408487c90be20fd406383230346341414286dd0d66216c07e82cb23be149c58d93eb123a248c45b890312960b24936820315ce1c4c11d8b4b048a2d3c33a86e90b4a06643b8858528d6270ca0d87510c450b2e3e481ef0f06267a136ce190c6d09560e483f524ba043a117c2cf03690836b8f81b483df0fd49bf8e1907ea0dac3b892f905860c8c06387c303de0d641008119022a2fdc39190f306be198410683bf12b20b3c1a681b5045e0e24a728912841b0fd43b892f9018e0464879866106461c8c5fb811505864dcc11782cf036a051c20541ef86d607bc1fb88f083df23c4079835906d607bc10681990b4a1dc42f880f307ea5b1c68292f904aa146c13683fb0c0e34ca136c6071ac508361008771148a21042eb83f5018e341497c828501fa1b7475c918d07b20b2a0f7c36b040203cc1038a4504da14641fa81ef033216943b8820d043e) (q (ReplayFast.packedGroup 6 0x1f943b58783004e06d416a85572e42590407981e5039e02942d385a3087e4484242864712ad043e00e810f004e02e410080b52c821f940da823d039e07f455180ed07d608040bd815528be07140e98140839f148429281e5069e03ca0e2c15503aa02941b9417b8402277465c814b0282074c0ea8519059a03cc1c28147006905064ee80271c9e394428c82cd070a03ca00ec201003904962d28a34821f02e410081f1065e0074100802712e625ec26381fd154607fc06a85d9231a03cc05285a313ba4a2c292826f2872049416640d1a6d608ba05cc2010c6e07c423540a994f6253413c4061a5aa218c2cd80550caa4f4410882a700c20c443a595a5079a13843d44061854e015432a93d100c218e43fb82790f6e214a030c83100de01840dc40a78be21dec2c24061a5aa155402a865527a21f74431859b065a018204bd6db22a5018610892d502fe1eb42aa80550caa4f443ee88630b3601bc1528061054e09e2030d2d322ca4b3c3ed82110b9217343dd87b70f7229ec54f922709fa025c9288060812f0a5c1388a1701a1022604480971dba0c2c10c409781123bd2037c06f012e0294054409780920b42037c04909ca029c0bd806f17ce10cc3288189012e043c06a80bf0171043e14881c4812f043c36b80910056051c228406f82f61b5c0538049012e01bc0718141039e49c40488456839f1b5c024840e80df13940538097025201bc2f4817b27ae051c17e80e1836a1eb43a580b5060a19f477b904d03ba39847578f530c7603060e783171975025e16c806f8bd214c40bd86d7014e13949eb8049059e0eb4239847708ce473c04b8fa10f7a0bf456a80c10f5a1d143a585cf047e033c169802b01c21044176816106de161482290430cd201ba208c0d5020602e21d6c0a7009249c417e42d1886a4a243de83b682f71394024817b17ce1d5c19a9601067905ee05387bd147d029e4fa96d905a21d64163846708e64f5c4f680a715da24ec0d289aa814f166c36586c509ce02d43ac89ed17e2043c0538091036a03ec0bd867d25ee0b6c82142d1adb211cc02486cb27a227d436284e50dae0eb43f387ad0e96116401382d106de10447ad8efd062e036a168c0270dae166c2988aed0dbe12a405382d1060a10448258f5b1dfa0c5c25a43ad8b364e5418183ad12b1139e3a589a689cb0a9c43192d50b36012432a93d127ae09ec31c87f704f21eec3db8175934e214a01fc03f02e9138e3f187fe89c30c4c429868514f511568528455212d137e8598e2908aa426a26ec2cb016912b61ac86e303c912364888c4c890f084410a801a81c3038410089ba880f1f6c4d5433f9cee367c73d8487067d0fce100840680eb01d43da87a883a30fccb5581d0855f009c37a420d841a08042ee41d18efa47b4aa882e514762154359835729f6074436442a1a296159a106cb51040a07e41038a99091a03541068b65164e2fb4a3482a10e7612b2106cb5103f212341028a99040e03541069469095908365a88b27040e03540fc848d040a2a6401382af01e6064c1a7820d01690abe2848b51164e081c06a81f9091a081454c8027055e0294907928b0a4a059c5268b6e89b70fcc87e44d7a4b202d2269d72d141d12d62898c2a894b009c78d4491a8560cba244c1292c8111fe2d180f2836f18ac4c481b686e329ac5aa8370875f0b0c1d7446b95ba08045cc42e184022a02030c027016a214c03080351446007419781e50baa164c1fe876905c1115e5718451ab5226aa207c37b176e26aa203c1f100390b16132825f058a0752201c48701e636cc22b84511b610e966dd8ec108aa3b3a025c04b074905b6099813902d90fee3cd885487ef07244d543f1963a13da173cc0904020b9a1f7c85100690fa61d981b487cf122407943e38bd609e21f0c80d10a10f763db827887834a64428439d8d8230321b2c9e910990d8e0cc834c86b30e6c4df8bd6804b121c01280f2869b56a45dd400996360b640da80ed001203cc1a6867f004e1b7437185190b222d2c5ec887316a210ec2eb93ed29c6248435c92132525002658d80090dba1b8c2d38b4a80130b640768b1b036a009c0048bd906c62d2a004c2d901da0d640138129163606d44db89b513722d440048b4b0a120d945a6928b22be12d45468729016a4c746df8a608013009c2f882d9136e436421f814702322b7c03080b50ee21684354800908422c740cb89aa870b169c37390d9028e10fc2f888550ee216849c780090cc2203435488a10d1618ac21092f102c22c721b2c5890942142432794390cee247c49190df12961c4435c86bb099a104c29e87d10e5617fc0d9436387d60e1c92280b5169a19f432743598bae174c5a88b4d248a0e1a1a6c0f3004e0d3c5138b4b0bae2f645a8433f88aa03ca198c2a709990bbe29b8aee84ab10fc079422b8cea19ec19880f283af5a7c07940d584aa29c410081d72c820954538820114aa0bbc19f822b2d1229141ee876d0fea293c2c485d30e9a55640e487bd01aa2604b9c935513760d9428c9341073a03cc10285750d0a270c678433f867e066417a81c905de0954538820114aa035470c9693148a3ae452f80fd0eda4cf4570845312f60a140da84c706aa5c1440380f3077a2a1452542ef94e207e4203825514e20bbc11588530402295405a87690b261ef406a8e19148a) (ReplayFast.packedGroup 6 0x2d439480270cf61e344ad8903087a007415e8205169510f600e843d09b2348c37182051635119600e83bd051e1c8422f876112b2167c1bb80b5179a1ca401384fd27f6214c33d95510f1a1b748ec445f877a2f343f0828f0ade15a4306860f0ca6006c1d5831da682214c37783a110410a8e14d801a851f1e745e641ed855207b478983171ef90a060ce81a884374e7c9c3823e84031eb40dc41d385360a9400d41ad85820dc20b6c4f509ee10ec36e845f11ee1c2a0a2c2d1138504d60cd808d038504ceb4d802b02fa02640dc412f8b6e172413c407b83360c7200ec01d04020a8c232403380660ab409a807b010204f40d68db880f700cc03d86fb0dfe0ab4765407b80663b3438282ad1da100ce09a84fd0a36122c28681d3006604bc28b807b1c7a055413d825905023a5476687050c6a3b444fc829d14d901ee27e851b091614340e98033025e1bec37f807b1d960206140815480f71bfc27e851b091614340e98033025e145c0aa825904ea09ec14e828114da3a4c71c828f1d3500ce27e816d027204cc04081550df61bfc12c8e3b1c720a74153827700f638bc71a8e3100660c2c14f821a825f051429b86fb0dfe14e40978da31b42055414e82a704ee09642998d951b3646746cb45398dfe1bec28b8d931b6e36d40aa829d054e09dc12c85331b5236ac147c2b9051d14de6d2812f1b7106b637d8db6828b06b409781448a6736640978dac8a5b0c44079452b897203c2294c6610f65149e27285c9079d14961e192588a471ecc332866124dd016e3bb805a816301a4058452184aa10d422a41a78eea45cc0d34491879a124228fc45700de03ca28ac4210055142e3be85f10ec9141624981288a0703b4487450186221612276c41d27ed13a612a843509f10c5627e9439123e24a486f88e7062a10d2273c5a5245d1396076844c822304441a644e1822200aa26dc651086d0c7618e858488b710ec22d825489870c6c0e144b5878611fc96744a98146070a248c31108ad122e12a84f8890b0bb412a80f289070d6c20e855288fb03cc4e584548253095427a40af825202ba23dc12914c500de0948036815704a40554479825214a2090c12902410b6609487ea82ab04a416c41238252048a06ac15501a910fe21f80d4886b10d406a409b81360352048c09101a90f0e1e180d481db03b406a44778a4203520a5c14b01a905460a880d48287050c06a4149829203520a9c15301a905360a680d4822b045406a4117822e035208cc11901a9044608880d481c7038c06a40e981d20352046c08d01a9026604c80d48227044c06a4147828e0352122c3a1048911d646d81d0852b36cc1b5402f839200ba0d4c1a9052904c62fc8130880719d42014203840626aa239c5eb08f511c62ea850088df085450244678ede189a17dc6cf05f5119600e89be889b1b3c68a43cf8d9e0f3a057c44d015d10c62268430886f113421b4433889a10ca231c44d0d3503ce24580f288af120c0794455890a03ca212c42501e5114628f80f2888711c4079444188e603ca20ec41d01e5108621080f2887f149407944358a4603ca213c47501e5026e04d80f2883f119c079441188ca03ca207c46301e5028605080f287e71a2407943f1883e03ca1f1c42701e50f7634780f2879b1a1407943ad8d1603ca1c2c47901e50dce23780f286df11dc0794091812203ca04fc09f01e50d6e2cd80f2863b110c0794311888203ca176c5a101e50b8636b862a8417082c61942cf85c22a8a15ecacb04022a4a135cad304022a6a12fc9970402263a11cc9a313b907fe5098201138907f630f823883e32fd451441cf9ea20bdc7a040d188aa3872052c6030c3a09ac26140458f7a0edc55482bc803b03444d580d1014a07c40f2801d008a1dd42f781ff033a3314223859d0a6214fc1008a5b13ba59041f993df16f9011610081f101a201145ca81cf041a07fc00e80b52ab6164c0fe832f1546568cb20859f25b606d20ffc1cf040207c40688045172a105c2c48027003a083499a832f1356136caad41cf839e07c406880a503fe07920e7c0d107e5011606889ab003a47440f880d1039e105c19780450ada169405a80d103e202940f280272c820fcc290926f0dba2f6410687af2b5a209a022c1cf003a0674068820103e2277405281e52c820fcc8f08deb2346557c2498521008a05dc01583f1163a154407596b511e647ea0e7d2230039042622f80770fb50296052964101a3386400e40a582120fcc084820103e2277428485d90dc6009c00e89ab033a034410680a501e64fc451c891f26d6437c0da92db25ce4c5c2cf816704de275c9a840a5833a02942d1928b24b206ec13780b502ce49a2068c1091356135412f93710d2603440f88509004e00743db838707d61b3c1ad80ed07c6203c05a8761059e30040da94550652073c33e8cc684bf0344aa8801c81a3042428486e309aa0ec406880f307e6149407686af04bd034628486e3004e28e406842d5804e0ec4428825685a31a4407942cd902a2142130c24d0921007e00f82cd1ba209847ab42cd84b60c72039c07304a508be28390a084330abc05a40a3814603520ffcbd92c81074e08481f103c90076084801c838b1ae4388417b8b02464a0a0c7ed08f900760f8801c821f0b3c06a40b98bd61b3c1ee401d935602e42ec801d021e))) (q (ReplayFast.packedGroup 6 0x1ec0e9827d121e113497786470b8616f424a812f010a0fcc20e84210822188c5c281030e3a029c68840858a360134044407b82aa006e0098527005a214c00e80130a061b3c272812f0ca21ca42938825082612542f580ed249a00b405a8959010a01dc08781b5126a0df433e953f003601ec4b184ef11f210742cb851908c1021e2de85c322e6049c1918b11012d021636b80130a061b3c272812f0ca212544f48527092e16f42e185eb01da4934016810f036a24d400d807b09de10742a1842b08c601b4033407b8c4643cc05040579d8e3b0c37b8ec4805b00b4418801d005a015c1de874922fa256400983eb0bd61b3c36b84690b4a01ec2e4849506960c4c5108085010e022428d810e810f089c21b82a5121d021618d852c80f745f42f586cf089a13240778b93086e065c18d839e80af074c02b80130d9e1b5c17d890f089a44040c4912b00a6170c2de8495025e16940158a210f2a01340cb8500805b00744ac801307d617ac36786d7005a01ec17d890f249a4404895893500a600ac0af817480f717ac36782fd003a00b4077960500ae25641f585eb0e961f84a929703018624fc0ba405780261b3c36b83cf0fee1eec3ff86210e961d2451080ef276201340c4808b16aa065c043402d803a256400980270d9e1b5c8be802d079e1fdc3dd87ff0c421d24a928a2101ce03bc0458b551772019421b8086805b00740da895900260fac2f586cf005a243c271924d126a0c4c1d88089247a0dd41738084805b004c36782a32a4a24d431083c88027015c14b802d02aa007403d895901b2004c2f586cf087e03b423b804d09a20ffc1ae965301420fac17382b6814300744ac80b510a60c8c15b82af095901ee00e81a6805b00740bc807b12b2036402b80130d9e02841e7838726622ee4016804d02dd00b60508179079e1ee406c80570d9e00b420e816f8536128a050c01d02f202d403d895901b21ca402b8285002613f436788250fc20a6c08781fd10a605bc228821b046e091436e80a107ae06941bc91b1169506963c6895b116e081c0d240a1904615bc2c180a10382077a122c01d104a02d438982b71292594c879891906ae0d9c3c64237803a256433a86f7056e496cb2982830143028418d83808437003410d8f4505ee3d5210dc00d06160bfc80241fd803a01ec0d3c9590026040a0d2c01d16961cf458d4179803a03641f5807b12b2015c009829b0206043c0b7845102eb0b9c1d882b682df17ac3678037009a4cba0b1c31b03bd037623f859f086d036600e895900260c0c03dc29700af0ef400d801301b21b3c2f5801b00ae01ec3298227086e043c15284d1092600da05cc01d169a1c0c5a9407b80f6006c00980b901b3234c1aa40b98b3e20c203dc01b0d9e01ec05c83c90fee5cc43dd8655126a09f40ba407b8d9e17ac10d801b00261b5ca73807b003609ec5e686cf0bd6086c3f081c103360f4a03dc01b0d9e17ac10d883129cd015e00d86cf087e015c20e807b054a11ca03dc4ed10a65b6c0ef835b083a5cc43f0801b0bd6120ca8985310d9e1b5c18d817901b211640fe84951022134403d8b9281b30c441f983e6815702e442987f680af015c21f801b002617ac36786d7077a279c1aa85cb039603740c6802b29ce2e1c0ef40a782b60632009c0131799021e1889736805b1b3c1a5876105660a6c46a4013802600b402bc47f03be10fa016c02d00360a6c02b83bd005a006c1488013087e17ac36784d1092a021c0b0806527f60d440aa80a105060fcc06c40878d9e17ac02b84d1092a16f42e1802d00360ef40098451087e1b5c043857f0622288442980978b9616f42e183a1237a4be2043c6d70b0a5cb43ca93fb10a643a44f481550c8a0f9c18d85b280cb1b5c0b081a127f5015e016801b077a004c2288721083a108432884b1081e1d843ca8057048a506a02bc01d07d6006c14885eb0dae2bbc94e83a1286604041738d66805b004c1de85eb0d9e1b5c152802d00ca0374268805729ce107420784410b82058c87d93fb034e2b52032c2a5005a0ef43298013087e1c842f586cf0dae16f42588495092e18ac18886d7052e019442990fb014e086c2a981a12c41019639087950f3616141f3816f008e019413d80aa80af00b41de86530fc2004c39085eb0d9e1b5c06e84d10b9e539c20784430af609c414b94332b4e302a016c5eb0d9e170c00084d080270ef42f586cf0dae004c2e583d102c64fec0e683ab0746006c06e94e715aa092426940138f7a0ef41e7802d0962015c1de804d0962194439084370ec2004c02a804927f6006c27389ab07420b4ca499297034a2e041c440578e96025a016c3cf051e0ef427e85eb0dae00b43a585530b5a5b6cb109153008a0dda016c3cf051e0ef439085eb0d9e00b40c4815f2c425c0c20c816f2e5a134400d85c30b7a124c1d091bd104659bc429402d877a17ac36782990e92015c2e1941b09a203bc122801b08da00b4a924057877a1d249a0803700ae00dc14b8153021e06e411b8013010e26aa02bc6cf0bd603b497f86d702a6052c02b81b9032226aa14cc01d12b20f3c14783bd10a602d49ba84ef21f619ec06c801b05320c742c190e9294606f42d9429999a20a6418b8cec851f0ef439084fd0bd615a41478bcd0fc2117c3b0859f08ca058c2b5934106ef123c00e895906ee) (q (ReplayFast.packedGroup 6 0x2be0138855015e0c1a07dc019022101feaba80f280fb2d541b2402f844a05540174079896e55a2017c07d00f20b1c02a865500020844017843f096e12c403f84370b9e072456a89ab00aa195406e819b21b500be076802f01a901f6017807900fa03ec07682a7052e4bbc38d815c81f752cc32a805501ba084421f84b7086e287486d407d80f20b1c000807d096e12c41fb85ce80fb03b407d807900aa084403e810d052e08241e982e909c244c2086c115052e258203ec02f00f2043408a829700fa0572086c079005e0154108829707a6033e063807d864a3f02017c14700f20b1c03f810d005e03b403c82c700aa19540008211078652cc0468437071e00ac0b785e7019e0e9a017c2c700f201f4076807f021a015432a8211005e5c9c0b7c3d3258212ba017c0550422006401789aa80ff01540008211096e12c40a491f102dd01f603c82c700aa0004108807f0bce47c403e84b1029205be2e7819115aa02344d5407d821a015403c807c821b03b407dc2a725dd01fe03c80550caa084421b809115aa01f60768211028e0a5c4b092c1032101e603c807d087e089a03ec079083a1f143de87c3044a1954013885100fe01f41b7881707de1d6c0b7407f8f7a1f0c42880fb0caa08444c48079083a08941e69241004e0834153851d02d501f63de87c310a2009c10889890f8e089403e807f036a02d433e810d02df0a9c05740fb80f2107432a821113121ef43e187c7044a12e41b984430882009c1f7885100fa01fc057c1b5041a02d433e94fc80ff17342dc821110b21eaa03ec211089e382203cc0af044a195402a8437042226243de87c300f2198c231875310a22f7a03cc2250f7a1f0cb4381b50cfe03ec108898910a208940da84a105ea3894811807d00f201fc0768e83000621e4446816f1e2a544c0c090531486025207dc7bd0f8616e4193832505ca25ac88680fb10a2118c82940af844a195402a8437036a08444c487bd0f860b1c00096870cfe08dc16c80af2e12167c23180b5109a01a40c190530efe1314075423782a6089e07682a70ffd088e0dc81de843721e443a8bf517fe58ec111413b91ae04ea01fc2af00f5007600e803e83fb007469741bf803a32ea004c01d0011069e00e923c834b00741ca4095803a02520d0c01d143d063600e8366830b00744fc4101803a04020bcc01d083505d600e8cd882e30074657416f803a589a0afc01d136d056e00e8170827700741e240d7803a035a06fc01d01bd000e00e8002827300745a54127803a2d9a07fc01d150d03ae00e8b3c81b300745b840b1803a2d32053c01d1519023e00e8b228117007458d407b803a2b7a032c3c110a9015e7258dd302723dda016d05920a61bdc82d4021803a1864306801300f61d8c2f393030b3a1dcc01086872bde1b5c4ac820d021e022c9c380e700ae2bbc032802d083a115a016c01d0dae1dcc2ce8aef01fe146c01640658c2e18342f780eb181e01ac062402d8dae1dcc2ce8aef0c2e18340168123181e019476181a1009a4edc2014057803a1124222866b06220484041851b00ad022e00e80210026043c10689590c32183403d87630bce4c0c34395ef0dae4bbc26684cf19ba10ac20e854f0b7a125c28d8065089204ec090808300af015c1df8a0880cb00744ac859d0ee6185c30686d7181e2bbc032812301fe3a9c13283011d1501ee00e808f099a03bc4ac80a700421834317807b003a2564181808b017d029e00e86610cca49bc30c80210dae185c3ef83f3011e13340098959041a02d439780ed0a360a2c0539048811f007401086190c2e004c36b808f07e61f7c0588959041a02d439780c3821e146c1dc90488163023c13e8020814f00744ac820d016a0d9c18783bf10725544ae9884d2179023e00e80210c2e1834009808f12b20834053827b021e269c296851b016a19ec39790a281431e8c01380a10169029e1068817016a009c42a80a18e5e05ac85b87052175025e177802a811f00744ac80bf003a00844ac807b00a60c0c045c6d702be06140c6816901260a0a03dc61904961202010c01d0142133449a895900f602fc03d8021012e1dcc0da80130142133449a86190c1a1b5caf787630a86179c215841d099e16f424b806d00ce01a4058956b005501ee05084cd0c321834009808f0142133402980970c1a022c0108617134d008600e809712b2028426689350c1a1b5c1e6807b0042014c026808b086e58142f384cf0b7a4d4c0d0835280f7007433280970ee6256405084cd126a1864306801300f6133c2de8497017e1d8c2158cc500ca040a03dc6190c1a004c2f3807a812f004c42a8096814305540764097803a06d41068959260602d441c872f06fa417203dc763017d00862668021092e5d3c8b0402d803a17cc09180ff1985004e00e807b003600b405a895900261b3c36b81d3121e11349778495025e194404b8297014213bc0df40a1921e107417d867b0a36410c0f9830d1e19025e00e86cf0026074c226812f121e01ec00d802d016a256404b84ef083a0bec33d851b1ee207cc18b8f0c812f007400981d3121e1b3c226812f0ca2125400d89590c46025c28d804d1dd9025e00e86cf0026074c226812f092a1b5c22c890f0ca2188c00d815512b2040c89c818902b6075a044c47f038101ee00e801b12b2004c2f586cf0dae) (ReplayFast.packedGroup 6 0x32ca598514819b043c0da808b00120ec413085050926046407e84e500f65a1c22982af1356135c07540cb88fe0f0c22a40c18b6a170c26540bf868a008a057c001047d02ae5aa86630d2902861768490811b111c08b84f480ff14d43f983cd13da18aa02dc64700b60e149eb80210f6501e604586e3027101c61eb91cb005f0f6c23583d9073500660388019005e11041b992cf03bd01ce0cc81de80e31224017404f840e057a017c02f003211042218001021e0b22017c10f036a0064013844308820dcc000802f009e14c44628c7f26c225a48f088531a4226aa027c02f021e006421f844106e60004011805326b20d1430696fa805f043c00c843f088219443d6802f17ce003c0dc94f3049d00be00c843f0f5a043c0da8027088611041b980010a6210942a4802f009e53fc4628c7f00e62152027c531036a009c4628c7f02a22154428823f0f2a1f0c066806c805f06d48be8759037202d418280db0cfa0f1c77b83171ea5008e05f80788033008c05a8071000219ec00c802f01e24984328804e805f00640118071000201fc05a867b004e13f4017859708261ca402a8ab5041a24849f54019804602d433d8071004e13f40008413003212e4215802f0e522ad449094390162081c23b81270326023a017c0ab10aa129403c4019804602d433d807109fa000423d8019021e052c231802f009f07b403c402f88c602d433d8597004e104c3948651156a10c4490802f27d60832017c049009e1d640dc80e080330a7401180b5003201c401384fd0002104c046804f047e1ae425c802f08f619ec394810f08c60aa403cc33d01b5008e00c8001004601e4046c07f047e054425d943680f301c401180790002013c024823f0c9a12e423d94530862052c2ce917d22ce4fe425985bb09f616048f48efe80f3000432896dd047e12e403f847b0862003c024810f22fa06d4a7f80ae804700640388001011a003c0248079004612dc258842d08561f940da815508ee030406d80bf0026009c065871f2bde01d4ace937101422ee41d380648183085409989aa80eb59ac3cd88c880470234024800f000211ec08781b500ea1e4c218860d004501d623d800100e20234027814b053a514c03c8049042a009c8be842f041a037403a810110a20fbc8478f0b1eda39d475e86bd018101d62ce8531021e17bc0d18a910dd21d043d9807481bb0e840814079811a03740a58e19039217cc024800f00e2000493a81e70aee043c1d083a9036a093c08180790f26019a081c10301b61d4c19d40dd811a01240388222811b085400c807101ba00ac0468191022a047401b408d842a006403880dd005626ac0cd85a50376122404640dd839603740868161033d04360b289aa81bb11bc1d092628197004c3b140af8f66008e129806680330004008807f01ba004403f800108f612ec11f80c90046004400c814503bd01c6000805300fe02bc038810d0976032a0a2c36309110436057807100a601fc000847b01bb038c065c291047d02be02984b70a9610ca038c07108f6014c03880f10c1a10cc2a29261009a01fc17e80010a62514c2f78075841a009c0878153036a02bc33f80730196102c3e887d329c501c6026805300fe0bf41068001097612c411f821505260374087815302960434674885510a21f0c0388ad5131501c617e88510ee21f0c10a805300e215c403a83a7253a191c0d192f10d4d01c603881c30d6a0d12086c1b50cfe01340298027006a53f43238463086e2d545ef40dd847e085401b85ef091211bc0c887bf074d02866748ab680ff193429540558ca2136c07887590025010604586e104c100be33d93e704590006000802f106224d2017c0410002015401781c30e4a06e2020c001126a0154020827d02e9015602a84fd004e05bc0008041041a036c20980b50e5e215403f8423077e164c9f5891f1242437c9f3895d083a02c203fc001008204343af4055800224d40b7865500aa028421b8211054e01fc8d2816901ba0cb2050c001126a09f4000893506360514153807f01b6195402a80dd008203cc2bf820d10aa02820a2c07f0caa015406e8001126a060c18d82d1028a15fc0794183800224d40b782a700fe195402a80dd042210dc8d2832d02d101fe153807e821b153c0b7841d004e000406d8041016a534498188550cb219ec0178187006901fe0b7800101b6195402a80dd008201fc455875f083a00bc917818d10aa043203fc00102de24d402a8655042201fc21b804d0bce1d0497981812ad62e4a03fc001126a195402a80dd06360b4403f41818042133c24a82e082eb1e94123885082df000449a865500aa03c418d80dd259e000449a865500aa0374078831b23c2010410680db022202d40c6872f03721eb40ed83bf007d044618d82d125a608044e1404180260182017c00104f624d2000c0550caa00bc96a80f100020444aec80b51a3a01041e14111805e4b540008111142a02d2088c0610f062152020c207235600fa000c1df135600bc03082250222083432a805525aa03c40ba86bf036a0d6c163800102de5de4a038601004e0844153814b26c2010455583f510a105be1068175054e0a5c063885124a5044601792d50caa01540788061000208940da809506b60b1c42a8027135638649b082031f3e08f40d0820501fd043601385192095)))) (q (q (ReplayFast.packedGroup 6 0x86428885300261d341e5401b8032009c00184a105ce00dc1d8909d23ba3e1a004c0110241000e0018477087e13f4004801b0d9e17ac0768019094609cc1e587290e9a02d4429814b021e06d4010920312c6252c42282af1a0a12b2018c027027207bc9f640098012000c0138477087e00c41d882e710a242d433f810f036900c608780310012000c0da803502a60f1a01ac003087e11dc0da8021006208341df814b1a0a036c001843f08ee06d433f80ed004e008400c820d001226aca5d8035047e1ae42eb949a806b054c0a58027053a0a4401a801f10a900d6896849d1efe05c41d24031841a00240018477087e043c0da867f004200c406d87c3000600640768153054e0a5c0c580cf02b900c61df837503b900860138139069e022a00fc13502650026001843f00121b3c10686b90cea009c27e80308013000c00c80ed08ee10fc2518153021e118c0da8009079e00d4106801f0d2614a200fc02725c60b9c85c87d5144d00260878003087e118c0a98009003203b4251879b0792008c4288297018e3f02004c003003203b4251800900a208440018019087e043c14b846312aa2894192801f07a500260018027087e054c0878463036a002401086450f361ecc33388c88043036c0878003087e118c0a98019199e06242d2828103810026076810f036a000c21f846308ee08fc6bd8153001200642518027144a007cb358075004e232419a83a100c9007e09a93c28013000c00c80ed087e0f2c00d874d021e118a001c01f0a32000c367820d004220fc00486750d72007c018c715129e131c9f64021801219d400186b90062007c04580790272141c387802714710026018801f0042043c0044021803e1464001801f01da043c367820d094206d402f829d0cfe3dc47f78e7b03e600e40bc80bb077e086a001c01f01da1284010810f036a19fc02d87c900360bd428c8e7b03e6000c46c810480b7007c018802101da043c00481b50cfe017c250820d0a32427c73d81f31ee21af400183bf00720e5a004c1b50cfe002403c8139076208ba010c10f01da133432387ff003e1ecc02f8021047e0b1c02d801f01da017c2948463006202bc03f879b14ea4a62018c031003e03b403684cd0c8e019a036c031003e190c033c10f0a4500c6076806700be00c2033c0ed0926019c26585bb028e13d42c081e3135603b424980670996051c7da86dd0ba2009c00f80a3144e06d2033c027003e03b403381471f6a1b7408781b500da49342e88a2680db007c033810f036a19fc24981471f6a13d421d86dd00ee104c01386b90e1a253c47d859108b9019e00080318926023401880ed01aa0464203926e8063043c0da943f00cd007e00f81470786141401883b100da52144d5406d988e026c1e181472ca62aac4d54031803e009c0a3850501360f0c04880ed00be043c0da806d0062243c26688670142083435c86c70d9a0a74a32808300124a641eb8087012a06dc06d8375237e1ca466780be812b26140ff85090589021e1df80db018e06dc11c81f504bd020e0768031121e083400f8027028e141402f84a105ce01fc7c390af04ae42743209319077e069a018c06d05da007c01381470a0a026c1e1809101da017c087838507e2107420f803105ce01fc7c38e87215e095c76a8527216a18d40d381bf077e0832018c05f00120fac04186c7053a00c43b885f10426517ca32824111d6142c2c293c506a20cca018c3eb041a1dc40da8673141602fc0188a6b05d5020e1f5820d0ee21ffc977823f01060334339802108ea517a036c01f028e141404d83c301da017c08781b5016a19f4043838507e2107c1b780a50be2025442a84e50036121c367812f0b86125c24a89e9162601b43394095836a02540139052814b009c17388532169021e01380ed121e083442a89ab1e0e0b9c16b8f871d0e0b5476a909d034e19041df81be80bf0004198401f821e06d4013801f06d60004462801f06d6000408781b500fe17c402f86cf10aa0bb43b880f30b0215cc5f1806680bf043c03f8009003e0dac1f88001014a06d407687ff25de017c11f8083010e083442a82ed0a5a0332043c10f01da006c51b8cb901a901fe428885309ca006c367874d025d007e0528339021e03b4060800107e2108403f87ff047e02bc00f885127a20c4a00fc0a5067203b408780c100020fc40da842100fe08fc05792ef0ffe109c2f88009010e083442a80dd079a007c066826301e9021e08780ed000208fc10a84e527a2125c24a80ab010e035206ec1b5041a21541e680cd001a0ecc37d822101e903361df80db052606b2057c027021e06d405782e70526033203fc027067206d4363807f019a0b9c057cd8d1b1603d405740cdabca27a43b8951c80ff1b3c10686c7036a33a442a88510f3601fc07a83cd01b903060138339036a243c266886701820a9c07086630cce0f3442a80cc81c30a9c363820d004e0ce40da889505da11542c0857f0af22f8c06688510f36037600489ed07660efc5b9846701b5033640d82e7015f3e1c7e4825d1c550296066810f036a03b401380dd015e0dac00080d52832029420583fd2ca61ce2057c69326e2198435387ed015e133206ec0cd0a0a124c12a81170232044c272820d01ba2154428881505da12141e685210c8e10841d740dd806a0efc4d594bb01b6) (q (ReplayFast.packedGroup 6 0x24001851b02c60552004c0270016000400d80030942003c0048057006a00dc6d38e250c6a1c147148155053a37a412c8184806f00d409e8002806b009c00480238006002c00d8c8a8013003c0048013000621540ef83ed0911003e005801b00bd002600580010026006c004800f10aa0bb4242852d0281003e00d80270016000c28e8c8a8013009c00080130036000c01a80030a36009c005801b19160024011801307c221441668811001e002c000801b00a610dc32692ef03f6270cb00400f8006003c24440238006146c013800b0002004c00d804d099a03440f582cd053a0562004c0030a36009c00580010026006c29885e7006e10a42ce80430dae00f43a0804d0302132c01180d10d8e2dcc24b84930246002403e866b15dd010e2f380032d72077a01ec0030002004c0ba81de806f000c01380010026006c01ac85509b9008e00580010036000c266886709960a5419f85cb025603e414e815c801f002c00d84cd053a031a004c00f0011007604b80c48017000c24481df0332004c005919310a1002e001800b0a36006c02781df091205541568013041a009c0738001059604b416f80b505e210149de8167080202f2005c00302aa122403281de800b16ec00d85cb06420ab4265400180061474009801b0002009c10682ad05360a9400e8035000a002c01186450c8e188419082090682112c01e87d120923fcc7ba90951f7600dc856403da08a3dcc7f890931f6e429c01bca2904b6127a011c00b0002001410b8013004e0a9400e80db05d22e4c02c803505360ab4106801b0006008c1198037208a3dcc854863f02aa096410e8897080204ea01bc013004e007406d82c7041a006c35e87d120923fcc7ba80130036000c0aa89a104b23eec10e80431122422c14f8851102a42b2005c005006a00040098027054a007406d829b055a083400d800321563ddc7fa904b02d61aec1948f11007a0b8c448889717fe223c146800b0102056c0d880f8800b00040098027054a007406d82c705360ab4106801b066a191401190ab1eee3fd46bc904b203e1aec35e8005068626847de40358002009c152801d01b60b1c14d82ad0036053c0c781ab04420034351863b006a0cd411a8645000a0d0c4d081d4806b000410b8027054a007406d82e917260ab4006801b044206ac0c7829b029e04b41638023006a1e843cc806922e605cc1328267156606d413b81d4806b004c013801b10aa04b2011c01307f50076009801b05ea0074096818f03560ee417c86450f360c7c11a401d85ea004c00d802320963d4418c82ff20920074801402385ea004c00d830b07723ddc0e7801d8c8a1e6c18f40018006122400980270036017c000829d003a031c428401d803612847408f771fea04b48258179017600e4185821a8003006c00184cd000208fc0aa82930c8e1ffc97782c10026083400e82d10d0e0dc406d808501860aec1dc87d1031d0076013801b0006020464588550027006c0018013090e17ac36781d300be133c48787ff249a08fc24a834b025e104c3288b13104a1ca43a68747003a19d43538663016a05541f9851b009a2ad419989490742321441182e6803b004c367801b0bd6074c267812f0e9a125c926890f000602d400e851b00aa19ec00780491cf6385409581211d850076367801b0bd6074c267812f090e004c24a8b130622243c210874d0696125c2e1800310a61dec24481df08fe2bba00dc0510036012c01380ef01ce000c00e802303be12240278b11006a05dc015832d08fe00dc5c89274806b215405a8167041a13f406d872f080a1d7c05e83bf0215008e00181df0032008c51286d7003a006c07384048047000c244801d02ce006c025820d004e03bc073801909fa008c0af80b1017a1bac39480db044a01744b385a50775008e1038002803b000c244801d037200d200ec00303be006c07780e713822c44152802304ea000c04080770096083401384c1097e034c00c84fd09420c6ca4181bd012644bc01b80b31ef600ac1a680b50ebe18b40ab80fd09d608ac17a813f0956426444391af0039012e0e9801a806b02b400d402d83be000a010c5f12919006e01a86cd0006055400d8229047d006e01a80190d9a128c02d800302aa006c064829700420f241bf8854804300d400d806b10aa00d400180190d9a016c016801b00d633a4ac5879d0f2a45cc0629171004100b627586928037016c01a86cd0c1a000c0288259045208fcbaa802d08a2048ca44801a805b00d4036864500b61b340288229047e1834baa801907fe08340138003005a5224244402d847e032427e807500c600b4062804b1c32077c20091cb07ae019a03ac0191d7e137c37b8e83026e3892036c0350d9a0144114801907fe083401380030cae04c4040813707bd016e00c80350d9a062c02d800280d71d5c009405b83be5a4c2444035806a016c0da800303be122401b806588fe0c6c967403580ca016c0da800303be12240cc804f006a083427e806b2bee0274abf81c3060e036c05a8855031a0efc397832b017101ae01a80030912077c027806508a257ac275820d004e13f452e83d70912200c10380678082093407585d70b224d5a032c0031c32122202dc25900a30554001403580320ffc01080190d9e562c251818b2682000c2f592ff0912464c682806b0241) (ReplayFast.packedGroup 6 0x34d406d8a9502ce4b840eb4029806603ac0138031004202d428985d500524422010c0012d46098200bc033000e04e4013800104c2057c36586c513d2005c05a92e5109601e40d784ff05da1eaa00bc0330d72001c28985d5004e4424491894b00f21c42003c0330a261754013805d0dba008405a91091246252c0e2803302be03ac013800104c2017437386e9004202d42c98083041a144c2ea91091242246401b8017000e00c41bd81e6806f1ca458992fb01b5005e01980270a26175401080b52212248448c891d118e00041308083041a1edc075876b00ba1ba437380070062057c1eb8819102a005c0588d3501b62c4c1c687f7006e1c9c05381c705b9005e1db801680430004130800700b200c401e81990b4a00841fa9296807b00cc000826100ba1b7401880a70b2a01b48e6803c80db00041fa826080cf28841a487a30d7219d43854063952a036a02ec007006200047838260806f5a4c018400780b200c4000826102be001c00ec119023a046c01386dd09d6077c0cc803708fe016c3b88021003a14d404f8a9107c6115202dc0330a26175401380b501064424106892300ca252c33a8712806f00cc2ea918d0b22248c206894b041a2b9c09280b4800f00c4000826102320164075805b00ba001c03681df09e6170c01b85a5004100de01985d5004e02d4041876b13fa0834a8c86b90e5204ba003c00104c200c402c811901d6057c00392e5006d01762c181e1104500de0198027016a164c28985d52212248448c94db036a077c01b8040800f00cc013800104c20834003808280b700cc08c80270b8a17243db84f3041a01b404182ed00e6008202cc031000205ec130403d881a0832018c489007a03ac018813904aa014601985d5004e463449092130b22144c21d858100f626ac15780b5095206d433f8108806300cc28980270876160403d81950002098426a89ab055e02d425481b50062569497280b10dba14bc2c489f3054100c60198513041a1f6c03b83c30cfe00c201ec03300f60004130815f004e144c00489ab091200f410695a50162022ca1c891d120654ac0928138807b00cc00082610ee21f0c2ea802701d617c40af87c901160f9401e918d123a240ca95813900a2036c39b80b10a6233140cb819b00b202645d8405995aa00ac089849b0522038c8fd85ce80a300cc00082610f8617c40af8a15003e02c401a8011039a044c24d8909082a019c2e782f31ac100f601980270b4a0f0c0dc81c30336014450a817d016200f42c4843500f21032028c0db00a60b446528955036a23243cd81a8808311fc18d8052806f00cc01385130baa02d488489211232020c106876b0b2619d41ee83f320161e2c0c6872901b65274054862b05a6253435b82b1101e1fda000c033100200dc080807b00b6144c2ea80410116057c02880a7004e01643de805d01d60fe43b68a19055e0e4c9aa8139016a007c2c3859101b60f0c4658521000206d202ec033100200dc080805b0a261754020815f00a2029c0138059008a02c42c4943926aa247c3b490df016a449cb6b852480b707dc03d80378066072428985d50116014405380272d2600dc70c80fd12f618dc2638453231a44240da806f01690166045820d00661b844c6840d128a157488a965880a703cc00c83e680a318c401980270a2616549d6891d222a022c01bc34704d900ce019807d006d00f623f8062806f01640288205007a0664043808f022a00dc2cf817f037900de02c808f00b6046401b86e300ae081401e808d00e203f402e8199004e09bc0299439020e247449083c3116e246404481d9016a12a40da408f80b20814af5803c81130db44f08088811b386402c40878022066407d4085a0b210040064083816a0abc05a85130f9221542f086bf2212248c4a58083036a043c28985e12212248c4a5820724e601ec02086dd2911020e33e871481031afc121407f886a08ea03ec207006501d604786e101b100b601683ad079a129a037c19909850006000811080db000423d406b8002514a034c00108f1019e000843280cb000428f4063800211f2030c00100c1017e000806e80bb0004105405b80020e7202cc00117f1015e00082da80ab00041ea40538002584a028c0010871013e00096a0809b0004ae3404b800253fa024c0010f81010e00093f8807f0004368403d8002249201bc001091900d600085ec806700041c8402d85561cfc1e683b48047164c03b83c301462a1428781b512420e0c34092132306591200dc5250169002e4a9800b03c6004e2e5808c801f0f0c967400b92a60d32004c03f0169001607f873b04d5000e32081fc8003000c0aa8259000a004c00d8027001200b4005833924de00042c0800e801700b400180090016048c0cc8013004e1474011800f83862152005c013004e001400d800300661224783885105ce42ba004c02d004e0964002831b00120006001851b0016000400d84a10f023a04852805f053a19e47bb81851fe9002600184890026001442a8851000f1dc48b840058002004c0018009000e215442882cd10220554016831b138612240cc912f24ba013400240078036009c007812d000242940058e810012000c250805f02aa51047bb82591f7a412c01c863500760c2c0c2889111323fd449e88c110fa037c003820f1462407c1d0908c801f))) (q (ReplayFast.packedGroup 6 0x240c004826b00260af408c911512e646ec3eb40098006002405a8007001f0044b5182ce8013001c013802f1246252c49089190b22004416787830cf600ac3eb800904d6525c36e80288013001c00e802301fd001e0088003004e00d411c8021005e16444908919000e02d433d802b08d6011420b800f003e005c0b3872901ca036a003c003004e00d4010802f1246252c11c85a5000e005497281e50dba0092003c003004e00d4010802f123a240c02a801b065e004c0f2800900324fdc20b800f003e059c394839b020200dc370802d000d008601a8055004e006c23f83c3006607940108031065d00860018039003600cc0f292e52b4a1b7420b839b287224743278903004100e600d803303ca003405a9109123a248c481894b07361b8c3898021804219d421d8052806300c41cd40358036066493a8bed023200e402b83b105ce01ac01a4039803612d2019c435001100b633f936b128a253c88a88fb1012158401640158006002427e92e510961dc436e86e70dd2019a002c90301fa0052000c001000a00ca01bc033062a000201ac35f0001000e001820c8063000439d8032805f2a14019402d8b1600ca015c791000100a600089410065009627f80328047250c0004021a59a00ca00fc3090065005ea6e8032802b531c019401392da00ca007d2e1006500362ea80328017081400040098002081c001800100660834008810f036a002c08c81430736009c02a85d5001219fc5138a850b22538c36e86e112421ae4197921325ca02d423183830aae31741b040098002002c08c801100aa26ac1cd82390286051c08781b50bde0954065847f00a6455c323800d001201fc24c80ab0b0a0674235836923f900363238661001e255a005c0330002043c0da800d01aa01dc00980270baa26ac102825f0016011c04d867f144e164436e80f7006614442f781e903c616ec2e385cb02da0e9c08f4013801a03540138003000200cc1e18511041a017c03b810f036a17540118a27150a164405a86dd12424fdc97284f92426116c03a400d8066043c0da814d01d2004c01385d5001a289c00a86dd159a5a4a006c10f04aa0034274847f0dba016a00ac033002208e42ea80270cfe289c54286dd124213e49c492130876495c2c584168027000407480e313560814ad4825f0056004c5db401183f20002007c003041a01843c183371096005451a400d8006083412a82ed00ca1e0c2748129251e16dc4258015005900262b98f64800f018c0da4003800200cc41f86bf0f92020c001800d001e001c33a804f0d3e1ab4004801d025a1c540a7818f0f360a9c1448947077206ac45781f10101002601986bf000600343e48007009e1aac35686430086003c0088221046226841cc4007800200cc00787c90d7e000c006804b107e005c00e812d053a001c01295db029e0e640ea82cd056a087a003c0330002000c007801d03e61afc00682a7035618d414e814f055a06cc05d87c9107e04b4428801701060024209864d0102010c00388e307320f5c2048269034a32ac13a838a803b144c01940178066144c019800f0d7e000c006818f03e60a7415682a7029e06cc0d580bb04d200ec4488bff050d004613f8056801f000410380330f921afc001800d001e010c025810f054e054c1f7955104a20fa2007c00100661afc001800d107e020c00487c90c96190c0ba89aa800700cc00087c9003a012c00b8851077e036c0e8801b0f8633a441f80830012043c156829d054e094401089ab29760d6400f8a15002202dc1c981cd006a0134166800f00523f4c79880031ca500a615f82b919fe2dfc74b40218802000200ec001002e0efc06d801b021e1004019800100121f2442881d1005e33a441f80830d7e34ec81d89ab29760d6416685a5003e41549b082911f320ae47ec4017803a00cc000883f01061dc400b95e4803b00cc000883f0106006c00e80091355007601980010f920efc004883f0d7e10041fe80db010a40fc09a804b021e44c41fc82530979006e1038000802f00cc000883f0d7e1f24042885d0085003e000820708020efc14e82ad054e3f6c7318f57007202ec10d80d680130004103803300021f240048851107e020c2f086bf040a021442e810f008600fc0da86ab29c601fc176800f000a0af2004c001006620fc04187710d7e0fd48b882c3040a34148e580ff01fa005c98982bc800f1dc48e68048800300cc0038027003a01ec0008139091201e427f89ab055e006a000c01d00f6009c003800104c200240fa80a7043200cc0ce85d525ca083435f81f709521494a7181b48013007400386dd001200a4010819d135500a600e825509120142004c01d001100860008261000e1df42f88cc50162008446d820c804300cc2c4840c803b3864003401789e20072003c0330062000413085f1004e144c02c8007002e0834041877100520084a1c8a610162029c0cc8cc4805300cc0038027027201e427f402180661afc09c891f11fe11c4209892312960004130802701060bb4010845707ce01a40a48d04804300cc33a80791179005e01980590a261754013803101d6008405a85930ed64424490891929b606d401480170e521e2ca8c86750081005e0198031005206640758027002e008405a85930a26175488489211232536c0da800104c21edc13c85e90162) (q (ReplayFast.packedGroup 1 0x407f800d003a009c00882cf000602d48848d05000a2472001c003000e006c0048033057a003c0004009800e03fc0038011059e006c013802f123a) (ReplayFast.packedGroup 0 0xb000e006c0048033057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41091 : (runProg 6 (evenMask 217) (s41091,get4 s41091 0) p41091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h56 h78 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R Z7689 u92 92),(R u1 Z3 1)⟩,⟨(R u48 (R u16 Z793 16) 48),(R Z4474 u96 96),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨(R u16 Z1637 16),(R Z5487 u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2492 49),Z6850,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z162,Z3382,Z7791,Z162⟩,⟨(R u88 Z1034 88),(R Z4904 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1883,Z5994,Z1883,Z1883⟩,⟨Z2648,Z7026,Z2648,Z2648⟩⟩,⟨⟨Z309,Z3675,Z309,Z309⟩,⟨Z1313,(R Z5085 u78 78),Z1313,Z1313⟩,⟨(R u48 Z2051 48),Z6368,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u56 Z2848 56),Z7259,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z501,(R Z3978 u78 78),Z501,Z501⟩,⟨Z1430,Z5205,Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6686,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3047,Z7484,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3262,Z7725,(R u65 Z28 65)⟩,⟨Z907,(R Z4584 u96 96),Z907,Z907⟩,⟨Z1770,(R Z5610 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6875,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z183,Z3501,Z7834,Z183⟩,⟨Z1131,Z4925,Z1131,Z1131⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7102,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3760,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1339,(R (R Z5108 u78 78) u87 87),Z1339,Z1339⟩,⟨Z2079,Z6442,Z2079,Z2079⟩,⟨(R u113 Z2928 113),Z7402,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4122 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1503 93),(R Z5269 u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2276 107),Z6726,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3095,Z7531,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 Z3280 48),(R Z7753 u92 92),(R u1 Z45 1)⟩,⟨Z958,(R (R Z4754 u78 78) u87 87),Z958,Z958⟩,⟨(R u107 Z1818 107),Z5690,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6916,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3553,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,Z4988,Z1165,Z1165⟩,⟨Z1985,Z6134,Z1985,Z1985⟩,⟨(R Z2759 u22 22),Z7157,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z380,Z3817,Z380,Z380⟩,⟨Z1361,(R Z5132 u78 78),Z1361,Z1361⟩,⟨Z2178,(R Z6562 u92 92),Z2178,Z2178⟩,⟨Z2975,Z7438,Z2975,Z2975⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4158 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1535,(R Z5353 u96 96),Z1535,Z1535⟩,⟨(R u109 Z2321 109),Z6760,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7558,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,Z7772,(R u1 Z104 1)⟩,⟨Z997,(R (R Z4816 u87 87) u96 96),Z997,Z997⟩,⟨Z1863,(R Z5778 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R Z6996 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3614,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1276 u29 29),(R Z5064 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R Z2022 u47 47),Z6308,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u56 Z2796 56),Z7200,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5166 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2222 43),Z6602,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2996,Z7457,Z2996,Z2996⟩⟩,⟨⟨Z767,(R Z4274 u96 96),Z767,Z767⟩,⟨Z1581,(R (R (R Z5421 u22 22) u87 87) u96 96),Z1581,Z1581⟩,⟨(R u45 Z2337 45),Z6805,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3185,Z7597,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3236 u47 47),(R Z7695 u92 92),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4512,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1647 u24 24),(R Z5531 u87 87),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2502 49),Z6854,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z166,Z3412,Z7796,Z166⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z4908 u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1887,Z6010,Z1887,Z1887⟩,⟨Z2664,Z7036,Z2664,Z2664⟩⟩,⟨⟨Z321,Z3686,Z321,Z321⟩,⟨Z1317,(R (R Z5090 u22 22) u78 78),Z1317,Z1317⟩,⟨(R u56 (R u48 Z2057 48) 56),Z6386,(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨(R u56 Z2857 56),Z7264,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3984,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1434,(R Z5214 u22 22),Z1434,Z1434⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6700,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3070,Z7488,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3266 56),Z7732,(R u65 Z32 65)⟩,⟨Z922,Z4616,Z922,Z922⟩,⟨Z1774,Z5622,Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z6880,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3510,Z7838,Z187⟩,⟨(R u88 Z1135 88),Z4939,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1961,Z6074,Z1961,Z1961⟩,⟨(R u113 Z2712 113),Z7126,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1343,(R (R Z5114 u78 78) u87 87),Z1343,Z1343⟩,⟨(R (R Z2099 u112 112) u120 120),Z6526,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2946,Z7408,Z2946,Z2946⟩⟩,⟨⟨Z559,(R (R Z4134 u78 78) u87 87),Z559,Z559⟩,⟨(R u93 Z1507 93),(R Z5275 u96 96),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2299 45),Z6733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3102 u92 92),Z7535,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 (R u48 Z3284 48) 56),(R Z7757 u92 92),(R u65 Z65 65)⟩,⟨Z970,(R Z4759 u78 78),Z970,Z970⟩,⟨(R u107 Z1830 107),(R Z5758 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6944,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),(R Z5013 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1990,Z6178,Z1990,Z1990⟩,⟨Z2777,Z7162,Z2777,Z2777⟩⟩,⟨⟨Z386,Z3828,Z386,Z386⟩,⟨Z1382,(R (R Z5149 u78 78) u96 96),Z1382,Z1382⟩,⟨Z2198,Z6572,Z2198,Z2198⟩,⟨Z2983,Z7442,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4166 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1542 u29 29),(R Z5374 u96 96),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨(R u109 Z2325 109),Z6784,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z7565,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z7777,(R u65 Z118 65)⟩,⟨Z1004,Z4840,Z1004,Z1004⟩,⟨Z1869,Z5789,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7001,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z3620,Z285,Z285⟩,⟨(R u93 Z1286 93),(R Z5070 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨Z2830,(R Z7238 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1418,(R Z5175 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2226 107),Z6628,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),Z7463,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4332 u22 22) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1591,(R Z5437 u22 22),Z1591,Z1591⟩,⟨(R u109 Z2361 109),Z6817,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3196,Z7602,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z7701,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4560 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5545 u87 87) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3488,Z7817,Z174⟩,⟨(R u93 Z1076 93),(R Z4913 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1892 45),Z6018,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,Z7073,Z2674,Z2674⟩⟩,⟨⟨Z328,Z3712,Z328,Z328⟩,⟨Z1321,(R (R Z5099 u22 22) u78 78),Z1321,Z1321⟩,⟨(R u56 Z2061 56),Z6414,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7282,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z512,(R Z4052 u78 78),Z512,Z512⟩,⟨Z1439,(R Z5234 u87 87),Z1439,Z1439⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6712,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3077,Z7520,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u48 Z3270 48),(R Z7736 u92 92),(R u1 Z37 1)⟩,⟨Z930,Z4732,Z930,Z930⟩,⟨Z1778,(R Z5663 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z6887,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3522,Z7842,Z191⟩,⟨Z1140,Z4946,Z1140,Z1140⟩,⟨Z1970,Z6086,Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z7135 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3793,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1353,(R Z5119 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6540 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2961,(R Z7413 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z579,(R Z4143 u78 78),Z579,Z579⟩,⟨(R u93 Z1514 93),(R Z5319 u22 22),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2309 45),Z6741,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3113 45),Z7543,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7761 u92 92),(R u65 Z69 65)⟩,⟨(R Z984 u87 87),(R Z4765 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1849,(R Z5765 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6958,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3585,Z244,Z244⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z5019 u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z1994,Z6214,Z1994,Z1994⟩,⟨(R Z2781 u120 120),Z7167,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u88 Z395 88),Z3842,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1400,(R (R Z5155 u78 78) u96 96),Z1400,Z1400⟩,⟨Z2202,Z6582,Z2202,Z2202⟩,⟨Z2987,(R Z7447 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u16 Z683 16),(R Z4182 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1552 93),(R Z5380 u96 96),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2329,Z6790,Z2329,Z2329⟩,⟨Z3176,(R Z7588 u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3357,Z7783,(R u65 Z128 65)⟩,⟨(R u88 Z1016 88),(R Z4861 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1875,Z5962,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z7005,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3637,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5074 u78 78) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6336,Z2041,Z2041⟩,⟨(R (R Z2837 u87 87) u120 120),Z7247,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨Z1422,(R Z5182 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z6654,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3031 107),Z7474,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R (R Z4384 u87 87) u96 96),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u93 Z1610 93),(R Z5446 u22 22),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3201,Z7619,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3255,Z7710,(R u65 Z24 65)⟩,⟨Z883,(R Z4568 u96 96),Z883,Z883⟩,⟨Z1755,(R Z5563 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6871,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3495,Z7826,Z178⟩,⟨(R u88 Z1123 88),(R Z4919 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1930 109),Z6034,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,Z7086,Z2678,Z2678⟩⟩,⟨⟨Z335,Z3722,Z335,Z335⟩,⟨Z1325,(R (R Z5103 u78 78) u87 87),Z1325,Z1325⟩,⟨(R u56 (R u48 Z2066 48) 56),Z6430,(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨(R u49 Z2898 49),Z7291,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4084 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1496 93),(R Z5248 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u43 Z2252 43),Z6718,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3083,(R Z7527 u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3275 56),(R Z7740 u92 92),(R u1 Z41 1)⟩,⟨Z934,Z4748,Z934,Z934⟩,⟨Z1782,(R Z5669 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6896,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3539,Z7850,(R u1 Z195 1)⟩,⟨Z1161,(R Z4971 u87 87),Z1161,Z1161⟩,⟨Z1981,Z6100,Z1981,Z1981⟩,⟨Z2734,Z7142,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3800,Z366,Z366⟩,⟨(R Z1357 u92 92),(R Z5125 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2155,(R Z6552 u92 92),Z2155,Z2155⟩,⟨Z2968,(R Z7434 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4151 u78 78) u96 96),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1518 93),(R Z5339 u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2316 109),Z6745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),Z7554,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z88,Z3318,(R Z7765 u92 92),Z88⟩,⟨Z989,Z4781,Z989,Z989⟩,⟨Z1858,(R Z5772 u96 96),Z1858,Z1858⟩,⟨Z2575,(R Z6982 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z269,Z3603,Z269,Z269⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R Z5059 u78 78) u87 87),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨(R Z2017 u47 47),Z6294,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2785,(R Z7192 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),(R Z5159 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,Z6592,Z2206,Z2206⟩,⟨Z2991,(R Z7451 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z724,(R Z4198 u87 87),Z724,Z724⟩,⟨Z1577,Z5405,Z1577,Z1577⟩,⟨(R u48 (R u45 Z2333 45) 48),Z6798,(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,⟨Z3180,(R Z7593 u92 92),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z157,Z3375,Z7787,Z157⟩,⟨Z1025,(R Z4867 u96 96),Z1025,Z1025⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u56 Z2640 56),Z7021,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3656,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1309,(R Z5079 u78 78),Z1309,Z1309⟩,⟨Z2047,Z6344,Z2047,Z2047⟩,⟨(R u56 Z2842 56),(R Z7253 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z489,Z3884,Z489,Z489⟩,⟨Z1426,(R Z5194 u87 87),Z1426,Z1426⟩,⟨(R u107 Z2235 107),Z6670,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),Z7479,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4420 u87 87),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5470 u22 22) u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6846 u92 92),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3207,Z7629,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3232 u47 47),(R Z7691 u92 92),(R u1 Z4 1)⟩,⟨(R u48 (R u16 Z795 16) 48),(R Z4476 u96 96),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1638,(R (R Z5511 u87 87) u96 96),Z1638,Z1638⟩,⟨(R u49 Z2493 49),Z6851,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3385,Z7792,Z163⟩,⟨(R Z1039 u92 92),(R Z4905 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,Z5996,Z1884,Z1884⟩,⟨Z2652,Z7030,Z2652,Z2652⟩⟩,⟨⟨Z310,Z3680,Z310,Z310⟩,⟨Z1314,(R Z5086 u78 78),Z1314,Z1314⟩,⟨(R u56 Z2052 56),Z6372,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2851 56),Z7260,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z505,(R Z3979 u78 78),Z505,Z505⟩,⟨Z1431,Z5207,Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z6688,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7485,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,Z7726,(R u65 Z29 65)⟩,⟨(R Z908 u22 22),(R Z4586 u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1771,(R Z5611 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z6876,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3503,Z7835,Z184⟩,⟨(R u88 Z1132 88),(R Z4927 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1955,(R Z6062 u92 92),Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z7104,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3761,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1340,(R (R Z5109 u78 78) u87 87),Z1340,Z1340⟩,⟨Z2082,Z6446,Z2082,Z2082⟩,⟨(R u113 Z2934 113),Z7403,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4124 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1504 93),(R Z5270 u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2277 107),Z6727,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3099,Z7532,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 (R u48 Z3281 48) 56),(R Z7754 u92 92),(R u65 Z62 65)⟩,⟨Z959,(R Z4755 u78 78),Z959,Z959⟩,⟨(R u107 Z1819 107),(R Z5753 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6935,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R Z4992 u96 96),Z1166,Z1166⟩,⟨Z1986,Z6148,Z1986,Z1986⟩,⟨Z2768,Z7158,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z382 88),Z3823,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1362,(R Z5135 u78 78),Z1362,Z1362⟩,⟨Z2195,(R Z6566 u92 92),Z2195,Z2195⟩,⟨Z2976,Z7439,Z2976,Z2976⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4160 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1538,Z5360,Z1538,Z1538⟩,⟨(R u109 Z2322 109),Z6779,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7559,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,Z7773,(R u65 Z115 65)⟩,⟨Z998,(R Z4825 u87 87),Z998,Z998⟩,⟨Z1864,(R Z5786 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R Z6998 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,Z3615,Z276,Z276⟩,⟨Z1278,(R Z5065 u78 78),Z1278,Z1278⟩,⟨Z2025,(R Z6310 u92 92),Z2025,Z2025⟩,⟨(R u56 Z2797 56),Z7201,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1415,(R Z5169 u78 78),Z1415,Z1415⟩,⟨(R u43 Z2223 43),Z6606,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2997,Z7458,Z2997,Z2997⟩⟩,⟨⟨(R Z772 u80 80),(R Z4276 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1582,(R (R Z5423 u22 22) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2338 45),Z6809,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3186,Z7599,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3237 u47 47),(R Z7696 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4554 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5542 u87 87) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6855,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z167,Z3413,Z7806,Z167⟩,⟨(R Z1065 u22 22),(R Z4909 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨Z2668,Z7047,Z2668,Z2668⟩⟩,⟨⟨Z322,Z3688,Z322,Z322⟩,⟨Z1318,(R (R (R Z5092 u22 22) u78 78) u96 96),Z1318,Z1318⟩,⟨(R u48 Z2058 48),Z6390,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u56 Z2861 56),Z7271,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z509,(R Z4010 u96 96),Z509,Z509⟩,⟨Z1435,(R Z5223 u87 87),Z1435,Z1435⟩,⟨(R u43 Z2244 43),Z6706,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3073,Z7492,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u48 Z3267 48),(R Z7733 u92 92),(R u65 Z34 65)⟩,⟨Z923,Z4644,Z923,Z923⟩,⟨Z1775,Z5625,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6882,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3517,Z7839,Z188⟩,⟨(R u88 Z1136 88),Z4940,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7128 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨Z1350,(R Z5115 u78 78),Z1350,Z1350⟩,⟨(R (R Z2100 u112 112) u120 120),Z6528,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2952,Z7409,Z2952,Z2952⟩⟩,⟨⟨Z565,(R (R Z4136 u78 78) u87 87),Z565,Z565⟩,⟨(R u93 Z1509 93),(R Z5276 u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2300 45),Z6734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3103 u92 92),Z7536,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3291,(R Z7758 u92 92),(R u65 Z66 65)⟩,⟨Z971,(R Z4760 u78 78),Z971,Z971⟩,⟨Z1833,(R Z5759 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6945,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R Z5014 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1991,Z6182,Z1991,Z1991⟩,⟨Z2778,Z7163,Z2778,Z2778⟩⟩,⟨⟨(R u88 Z389 88),Z3829,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1383,(R (R Z5150 u78 78) u96 96),Z1383,Z1383⟩,⟨Z2199,Z6574,Z2199,Z2199⟩,⟨Z2984,Z7443,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4168 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1544 u22 22) u29 29),(R Z5375 u96 96),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u109 Z2326 109),Z6785,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,Z7566,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,Z7778,(R u65 Z125 65)⟩,⟨Z1005,Z4841,Z1005,Z1005⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z7002,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3632,Z286,Z286⟩,⟨(R u93 Z1287 93),(R Z5071 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨(R Z2834 u120 120),Z7239,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1419,(R Z5176 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6630,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),Z7466,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,(R Z4338 u22 22),Z776,Z776⟩,⟨Z1592,(R Z5440 u22 22),Z1592,Z1592⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3197,Z7604,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3244,Z7702,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4562 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R (R Z5548 u87 87) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6866,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z175,Z3489,Z7819,Z175⟩,⟨(R u93 Z1077 93),(R Z4914 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1918 109),Z6022,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u120 120),Z7077,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨Z1322,(R (R Z5100 u22 22) u78 78),Z1322,Z1322⟩,⟨(R u56 (R u48 Z2063 48) 56),Z6418,(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7285,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4068 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1493 93),Z5235,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6713,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3078,(R Z7522 u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u48 Z3272 48) 56),(R Z7737 u92 92),(R u1 Z38 1)⟩,⟨Z931,(R Z4733 u78 78),Z931,Z931⟩,⟨Z1779,(R Z5664 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z6888,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3524,Z7845,Z192⟩,⟨Z1146,Z4949,Z1146,Z1146⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z7139,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3794,Z360,Z360⟩,⟨(R Z1354 u92 92),(R Z5120 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6546 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2962,Z7414,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z582 16),(R Z4144 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1515 93),(R Z5328 u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2313 109),Z6742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3117 45),Z7551,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7762 u92 92),(R u65 Z70 65)⟩,⟨(R Z985 u87 87),(R Z4766 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,(R Z5766 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6961 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3598,Z247,Z247⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R Z5020 u96 96),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨Z1995,Z6218,Z1995,Z1995⟩,⟨(R Z2782 u120 120),Z7169,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u88 Z398 88),Z3843,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1401,(R (R Z5156 u78 78) u96 96),Z1401,Z1401⟩,⟨Z2203,Z6586,Z2203,Z2203⟩,⟨Z2988,(R Z7448 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z685 16),(R Z4184 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1554 93),(R Z5381 u96 96),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6792,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3177,(R Z7590 u92 92),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z7784,(R u65 Z130 65)⟩,⟨Z1019,(R Z4862 u96 96),Z1019,Z1019⟩,⟨Z1876,Z5970,Z1876,Z1876⟩,⟨Z2626,Z7008,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),Z3639,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,(R Z5075 u78 78),Z1304,Z1304⟩,⟨Z2043,Z6338,Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7248 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨Z1423,(R Z5190 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2232 107),Z6658,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3033 107),Z7475,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4392 u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1611 93),(R (R Z5464 u22 22) u96 96),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3202,Z7621,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3258,Z7716,(R u65 Z25 65)⟩,⟨(R Z904 u22 22),(R Z4578 u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1756,(R Z5588 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3496,Z7829,Z180⟩,⟨(R u88 Z1124 88),(R Z4920 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1931 109),Z6042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u120 120),Z7090,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z341,Z3756,Z341,Z341⟩,⟨Z1326,(R (R (R Z5105 u78 78) u87 87) u96 96),Z1326,Z1326⟩,⟨(R u56 Z2068 56),Z6434,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u49 Z2902 49),Z7292,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4092,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1497 93),Z5255,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2270 107),(R Z6721 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,(R Z7528 u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u48 Z3276 48),(R Z7744 u92 92),(R u1 Z42 1)⟩,⟨Z936,(R Z4751 u78 78),Z936,Z936⟩,⟨Z1784,(R Z5670 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6897,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3540,Z7851,(R u1 Z200 1)⟩,⟨Z1162,Z4979,Z1162,Z1162⟩,⟨Z1982,Z6112,Z1982,Z1982⟩,⟨(R u56 Z2736 56),Z7144,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u16 Z368 16),Z3810,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1358,(R Z5126 u78 78),Z1358,Z1358⟩,⟨Z2175,(R Z6554 u92 92),Z2175,Z2175⟩,⟨Z2970,Z7435,Z2970,Z2970⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4152 u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1519,(R Z5342 u96 96),Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z6747,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),Z7555,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,(R Z7767 u92 92),(R u1 Z89 1)⟩,⟨Z991,(R Z4789 u96 96),Z991,Z991⟩,⟨Z1859,(R Z5773 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6990,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3606,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5060 u78 78),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R Z2018 u47 47),Z6296,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2786 u120 120),Z7193,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),(R Z5162 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),Z6594,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2993,(R Z7452 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u16 Z732 16),Z4202,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1578,Z5415,Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3181,(R Z7594 u92 92),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z159,Z3376,Z7788,Z159⟩,⟨(R u88 Z1027 88),Z4868,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨(R u56 Z2645 56),Z7022,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z299 u78 78),Z3658,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1310,(R Z5080 u78 78),Z1310,Z1310⟩,⟨Z2048,Z6348,Z2048,Z2048⟩,⟨(R u56 Z2843 56),(R Z7255 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,⟨Z1427,Z5196,Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6672,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z7480,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z788 16),Z4422,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1626,(R (R Z5472 u22 22) u96 96),Z1626,Z1626⟩,⟨(R u48 (R Z2456 u47 47) 48),(R Z6847 u92 92),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3208,Z7631,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3234 u47 47),(R Z7693 u92 92),(R u1 Z5 1)⟩,⟨(R u48 (R u16 Z796 16) 48),Z4484,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R u16 Z1641 16),(R (R Z5522 u87 87) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2495 49),Z6852,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z164,Z3388,Z7793,Z164⟩,⟨Z1042,(R (R Z4906 u22 22) u78 78),Z1042,Z1042⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨Z2662,Z7033,Z2662,Z2662⟩⟩,⟨⟨Z316,Z3682,Z316,Z316⟩,⟨Z1315,(R Z5087 u78 78),Z1315,Z1315⟩,⟨(R u48 Z2054 48),Z6378,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u56 Z2852 56),Z7261,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z3980 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1432,(R (R Z5208 u22 22) u87 87),Z1432,Z1432⟩,⟨(R u107 Z2241 107),Z6694,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,Z7486,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3264,Z7728,(R u65 Z30 65)⟩,⟨Z920,(R Z4588 u96 96),Z920,Z920⟩,⟨Z1772,(R Z5614 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6877,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3505,Z7836,Z185⟩,⟨(R u88 Z1133 88),Z4929,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1956,(R Z6064 u92 92),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z7106,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3762,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1341,(R (R Z5112 u78 78) u87 87),Z1341,Z1341⟩,⟨Z2088,(R Z6494 u92 92),Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z7405,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4126 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1505 93),(R Z5271 u96 96),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2278 107),Z6728,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3100 u92 92),Z7533,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z3282 56),(R Z7755 u92 92),(R u65 Z63 65)⟩,⟨Z960,(R Z4756 u78 78),Z960,Z960⟩,⟨(R u107 Z1827 107),(R Z5754 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6936 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4999,Z1167,Z1167⟩,⟨Z1988,Z6168,Z1988,Z1988⟩,⟨Z2769,Z7159,Z2769,Z2769⟩⟩,⟨⟨Z383,Z3826,Z383,Z383⟩,⟨Z1365,(R Z5136 u78 78),Z1365,Z1365⟩,⟨Z2196,(R Z6568 u92 92),Z2196,Z2196⟩,⟨Z2978,Z7440,Z2978,Z2978⟩⟩,⟨⟨(R u109 Z657 109),(R Z4162 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1540 u22 22) u29 29),Z5362,(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u109 Z2323 109),Z6782,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7560,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,Z7775,(R u65 Z116 65)⟩,⟨Z999,(R Z4828 u96 96),Z999,Z999⟩,⟨Z1866,(R Z5787 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6999 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,Z3618,Z277,Z277⟩,⟨(R u93 Z1281 93),(R Z5066 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2026,(R Z6312 u92 92),Z2026,Z2026⟩,⟨Z2807,(R Z7205 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨Z1416,(R Z5170 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2224 43),Z6616,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2998,Z7459,Z2998,Z2998⟩⟩,⟨⟨(R Z773 u80 80),Z4312,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1589,(R (R Z5433 u22 22) u96 96),Z1589,Z1589⟩,⟨(R u45 Z2339 45),Z6811,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3189,Z7600,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3239,Z7699,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4556 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5543 u87 87) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3415,Z7807,Z172⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z4911 u78 78) u96 96),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1889,Z6014,Z1889,Z1889⟩,⟨Z2669,Z7071,Z2669,Z2669⟩⟩,⟨⟨Z323,Z3708,Z323,Z323⟩,⟨Z1319,(R (R Z5094 u22 22) u78 78),Z1319,Z1319⟩,⟨(R u56 Z2059 56),Z6406,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7278,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4012 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1436,(R (R Z5225 u87 87) u96 96),Z1436,Z1436⟩,⟨(R u43 Z2245 43),Z6708,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3074,Z7500,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z35,Z3268,(R Z7734 u92 92),Z35⟩,⟨Z924,Z4648,Z924,Z924⟩,⟨Z1776,Z5630,Z1776,Z1776⟩,⟨Z2522,Z6883,Z2522,Z2522⟩⟩,⟨⟨Z189,Z3519,Z7840,Z189⟩,⟨(R u88 Z1137 88),(R Z4942 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1964,Z6082,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7131 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3767,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1351,(R (R Z5117 u78 78) u96 96),Z1351,Z1351⟩,⟨(R (R Z2101 u112 112) u120 120),Z6532,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2958,Z7410,Z2958,Z2958⟩⟩,⟨⟨(R u16 Z576 16),(R Z4138 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1510 93),Z5282,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u92 92),Z7538,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3312 u96 96) u120 120),(R Z7759 u92 92),(R u65 Z67 65)⟩,⟨Z982,(R Z4761 u78 78),Z982,Z982⟩,⟨Z1837,(R Z5761 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3581,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1173 u24 24),(R Z5015 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1992,Z6198,Z1992,Z1992⟩,⟨Z2779,Z7164,Z2779,Z2779⟩⟩,⟨⟨(R u88 Z391 88),Z3830,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1385,(R (R Z5151 u78 78) u96 96),Z1385,Z1385⟩,⟨Z2200,Z6578,Z2200,Z2200⟩,⟨Z2985,(R Z7444 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4178 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1545 u22 22),(R Z5376 u96 96),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u109 Z2327 109),Z6787,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3171,(R Z7578 u92 92),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,Z7781,(R u65 Z126 65)⟩,⟨Z1009,(R Z4859 u96 96),Z1009,Z1009⟩,⟨Z1873,Z5954,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z7003,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z3633,Z289,Z289⟩,⟨(R u93 Z1292 93),(R Z5072 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z6330,Z2035,Z2035⟩,⟨(R (R Z2835 u87 87) u120 120),Z7242,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z476,Z3875,Z476,Z476⟩,⟨Z1420,(R Z5177 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z6638,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z7467,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4376 u87 87),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1595 u29 29),(R Z5441 u22 22),(R Z1595 u29 29),(R Z1595 u29 29)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6837,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3198,Z7617,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,Z7703,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4564 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R (R Z5549 u87 87) u96 96),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3491,Z7821,Z176⟩,⟨(R Z1091 u87 87),(R Z4915 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z6026,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u120 120),Z7079,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z331,Z3718,Z331,Z331⟩,⟨Z1323,(R (R Z5101 u22 22) u78 78),Z1323,Z1323⟩,⟨(R u48 Z2064 48),Z6422,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7286,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4076,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1494 93),(R Z5237 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6716,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3079,(R Z7525 u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z3273 56),(R Z7738 u92 92),(R u1 Z39 1)⟩,⟨Z932,Z4734,Z932,Z932⟩,⟨Z1780,(R Z5665 u96 96),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z6891 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3525,Z7847,Z193⟩,⟨Z1159,(R (R Z4956 u22 22) u96 96),Z1159,Z1159⟩,⟨Z1979,Z6092,Z1979,Z1979⟩,⟨(R u113 Z2726 113),Z7140,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3797,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1355 u92 92),(R Z5121 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6549 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2963,Z7421,Z2963,Z2963⟩⟩,⟨⟨Z593,(R (R Z4149 u78 78) u96 96),Z593,Z593⟩,⟨(R u93 Z1516 93),(R (R Z5330 u87 87) u96 96),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2314 109),Z6743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3119 45),Z7552,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7763 u92 92),(R u65 Z71 65)⟩,⟨Z986,(R Z4767 u78 78),Z986,Z986⟩,⟨Z1853,(R Z5768 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6962,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3601,Z262,Z262⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),(R Z5057 u78 78),(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨Z1996,Z6222,Z1996,Z1996⟩,⟨(R Z2783 u120 120),Z7171,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3845,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1403,(R Z5157 u78 78),Z1403,Z1403⟩,⟨Z2204,Z6588,Z2204,Z2204⟩,⟨Z2989,(R Z7449 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z686 16),(R Z4186 u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5387,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6796 u92 92),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3178,(R Z7591 u92 92),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z139,Z3372,Z7785,Z139⟩,⟨(R u88 Z1021 88),(R Z4865 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1877,Z5972,Z1877,Z1877⟩,⟨Z2628,Z7015,Z2628,Z2628⟩⟩,⟨⟨Z296,Z3641,Z296,Z296⟩,⟨Z1307,(R Z5076 u78 78),Z1307,Z1307⟩,⟨Z2044,Z6340,Z2044,Z2044⟩,⟨(R Z2839 u87 87),(R Z7251 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨Z1424,(R Z5191 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z6662,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3035 107),Z7477,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4414 u87 87),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u93 Z1614 93),(R (R Z5465 u22 22) u96 96),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u48 (R u16 Z2451 16) 48),(R Z6844 u92 92),(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,⟨Z3205,Z7622,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,Z7721,(R u65 Z26 65)⟩,⟨(R Z905 u22 22),(R Z4580 u96 96),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1768,Z5595,Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z6873,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3498,Z7831,Z181⟩,⟨(R u88 Z1125 88),Z4921,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1936 109),Z6046,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2680 u120 120),Z7098,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z344,Z3758,Z344,Z344⟩,⟨Z1327,(R (R Z5106 u78 78) u87 87),Z1327,Z1327⟩,⟨(R u56 (R u48 Z2069 48) 56),Z6438,(R u56 (R u48 Z2069 48) 56),(R u56 (R u48 Z2069 48) 56)⟩,⟨(R u113 Z2921 113),Z7400,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4116,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1498 93),Z5257,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2271 107),Z6722,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3090,(R Z7529 u92 92),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 (R u48 Z3278 48) 56),(R Z7746 u92 92),(R u1 Z43 1)⟩,⟨Z941,(R Z4752 u78 78),Z941,Z941⟩,⟨(R u43 Z1789 43),(R Z5671 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6898,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,Z7852,(R u1 Z206 1)⟩,⟨Z1163,(R Z4981 u96 96),Z1163,Z1163⟩,⟨Z1983,Z6116,Z1983,Z1983⟩,⟨(R u56 Z2745 56),Z7151,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u16 Z371 16),Z3813,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1359 u92 92),(R (R Z5128 u78 78) u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2176,(R Z6556 u92 92),Z2176,Z2176⟩,⟨Z2972,Z7436,Z2972,Z2972⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4154 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1531,Z5343,Z1531,Z1531⟩,⟨(R u109 Z2319 109),Z6755,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7556,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,(R Z7768 u92 92),(R u1 Z91 1)⟩,⟨Z992,(R (R Z4803 u22 22) u96 96),Z992,Z992⟩,⟨Z1861,(R Z5776 u96 96),Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6991,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3610,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1254,(R Z5061 u78 78),Z1254,Z1254⟩,⟨(R Z2020 u47 47),Z6298,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,Z7196,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),(R Z5164 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),Z6598,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2994,Z7455,Z2994,Z2994⟩⟩,⟨⟨Z761,(R Z4214 u96 96),Z761,Z761⟩,⟨Z1579,(R (R Z5418 u22 22) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3182,(R Z7595 u92 92),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z160,Z3378,Z7789,Z160⟩,⟨(R u88 Z1028 88),Z4869,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1881,Z5988,Z1881,Z1881⟩,⟨(R u56 Z2646 56),Z7023,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z300,Z3671,Z300,Z300⟩,⟨Z1311,(R Z5081 u78 78),Z1311,Z1311⟩,⟨Z2049,Z6350,Z2049,Z2049⟩,⟨(R u56 Z2845 56),(R Z7256 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z499,Z3886,Z499,Z499⟩,⟨Z1428,(R Z5198 u96 96),Z1428,Z1428⟩,⟨(R u107 Z2237 107),Z6674,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z7481,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z4430 u96 96),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R u16 Z1628 16),(R Z5481 u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2490 49),Z6848,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7632,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3235 u47 47),(R Z7694 u92 92),(R u1 Z8 1)⟩,⟨(R u48 (R u16 Z797 16) 48),Z4508,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u16 Z1644 16),(R Z5524 u87 87),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2496 49),Z6853,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z165,Z3394,Z7795,Z165⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R Z4907 u78 78) u87 87),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨Z2663,Z7035,Z2663,Z2663⟩⟩,⟨⟨Z320,Z3684,Z320,Z320⟩,⟨Z1316,(R (R (R Z5088 u22 22) u78 78) u87 87),Z1316,Z1316⟩,⟨(R u56 Z2055 56),Z6382,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2854 56),Z7263,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z507 u78 78),Z3983,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1433,(R (R Z5212 u22 22) u96 96),Z1433,Z1433⟩,⟨Z2242,Z6698,Z2242,Z2242⟩,⟨Z3067,Z7487,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3265,Z7730,(R u65 Z31 65)⟩,⟨Z921,Z4600,Z921,Z921⟩,⟨Z1773,(R Z5616 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2519 113),Z6879,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3506,Z7837,Z186⟩,⟨(R u88 Z1134 88),Z4934,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1959,Z6066,Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z7122,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3763,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,(R (R Z5113 u78 78) u87 87),Z1342,Z1342⟩,⟨(R (R Z2096 u112 112) u120 120),Z6516,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2942,Z7406,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R Z4128 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1506 93),(R Z5274 u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2298 45),Z6730,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3101 u92 92),Z7534,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u48 Z3283 48),(R Z7756 u92 92),(R u65 Z64 65)⟩,⟨Z962,(R (R Z4758 u78 78) u96 96),Z962,Z962⟩,⟨(R u107 Z1828 107),(R Z5755 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6937,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3572,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,(R Z5012 u96 96),Z1168,Z1168⟩,⟨Z1989,Z6174,Z1989,Z1989⟩,⟨Z2770,Z7160,Z2770,Z2770⟩⟩,⟨⟨(R u88 Z385 88),Z3827,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1381,(R (R Z5148 u78 78) u96 96),Z1381,Z1381⟩,⟨Z2197,Z6570,Z2197,Z2197⟩,⟨Z2979,Z7441,Z2979,Z2979⟩⟩,⟨⟨(R u109 Z659 109),(R Z4164 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1541 u22 22) u29 29),(R Z5373 u96 96),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨(R u109 Z2324 109),(R Z6783 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7563,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z7776,(R u65 Z117 65)⟩,⟨Z1003,(R Z4839 u96 96),Z1003,Z1003⟩,⟨Z1867,(R Z5788 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7000 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z3619,Z283,Z283⟩,⟨Z1284,(R Z5067 u78 78),Z1284,Z1284⟩,⟨Z2028,Z6316,Z2028,Z2028⟩,⟨Z2827,Z7214,Z2827,Z2827⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1417,(R Z5172 u78 78),Z1417,Z1417⟩,⟨(R (R u43 Z2225 43) u47 47),Z6620,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2999,Z7460,Z2999,Z2999⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4330 u22 22) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,(R Z5435 u22 22),Z1590,Z1590⟩,⟨(R u109 Z2360 109),Z6812,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z7601,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3241,Z7700,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4558 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5544 u87 87) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z173,Z3417,Z7814,Z173⟩,⟨(R Z1068 u29 29),(R Z4912 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1890,Z6016,Z1890,Z1890⟩,⟨Z2670,(R Z7072 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z326,Z3710,Z326,Z326⟩,⟨Z1320,(R (R Z5095 u22 22) u78 78),Z1320,Z1320⟩,⟨(R u48 Z2060 48),(R Z6410 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7281,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4050 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1437,(R Z5228 u87 87),Z1437,Z1437⟩,⟨(R u43 Z2246 43),Z6710,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3075,(R Z7512 u92 92),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3269 56),(R Z7735 u92 92),(R u1 Z36 1)⟩,⟨Z926,Z4728,Z926,Z926⟩,⟨Z1777,Z5650,Z1777,Z1777⟩,⟨(R u49 Z2523 49),Z6886,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3521,Z7841,Z190⟩,⟨Z1138,Z4944,Z1138,Z1138⟩,⟨Z1967,Z6084,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z7132 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨Z1352,(R Z5118 u78 78),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6536 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2959,Z7412,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z577 16),(R Z4142 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1513 93),(R (R Z5317 u22 22) u96 96),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2307 45),Z6739,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3108 45),Z7541,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3313 u96 96) u112 112),(R Z7760 u92 92),(R u65 Z68 65)⟩,⟨(R Z983 u87 87),(R Z4762 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1847,(R Z5762 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6953,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3582,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1239 88),(R Z5018 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1993,Z6210,Z1993,Z1993⟩,⟨Z2780,Z7166,Z2780,Z2780⟩⟩,⟨⟨Z392,Z3831,Z392,Z392⟩,⟨Z1397,(R (R Z5154 u78 78) u96 96),Z1397,Z1397⟩,⟨Z2201,Z6580,Z2201,Z2201⟩,⟨Z2986,(R Z7445 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u16 Z682 16),(R Z4180 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1550 93),(R Z5379 u96 96),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2328 109),Z6788,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3173,Z7586,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3355,Z7782,(R u65 Z127 65)⟩,⟨(R Z1011 u24 24),(R Z4860 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1874,Z5956,Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z7004,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3635,Z292,Z292⟩,⟨(R u93 Z1293 93),(R (R Z5073 u22 22) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z6332,Z2038,Z2038⟩,⟨(R (R Z2836 u87 87) u120 120),Z7246,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1421,(R Z5181 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2229 107),Z6646,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3028 107),Z7473,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4382 u87 87) u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1596 u29 29),(R (R Z5444 u22 22) u96 96),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6839 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3199,Z7618,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,Z7704,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4566 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R (R Z5550 u87 87) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6870,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,Z3493,Z7822,Z177⟩,⟨(R u88 Z1122 88),(R Z4918 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1925 109),Z6028,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),(R Z7085 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z333,Z3721,Z333,Z333⟩,⟨Z1324,(R (R Z5102 u78 78) u87 87),Z1324,Z1324⟩,⟨(R u56 Z2065 56),Z6426,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2893,Z7289,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z542 107),(R Z4082 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1495 93),Z5244,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2250 43),Z6717,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3080,(R Z7526 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u48 Z3274 48),(R Z7739 u92 92),(R u1 Z40 1)⟩,⟨Z933,(R Z4741 u96 96),Z933,Z933⟩,⟨Z1781,(R Z5666 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z6892,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3536,Z7848,Z194⟩,⟨Z1160,(R (R Z4969 u87 87) u96 96),Z1160,Z1160⟩,⟨Z1980,Z6094,Z1980,Z1980⟩,⟨Z2731,Z7141,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z364 16),Z3799,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1356 u92 92),(R Z5124 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6550 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,Z7422,Z2965,Z2965⟩⟩,⟨⟨Z606,(R (R Z4150 u78 78) u96 96),Z606,Z606⟩,⟨(R u93 Z1517 93),(R Z5333 u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2315 109),Z6744,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),Z7553,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z87,Z3317,(R Z7764 u92 92),Z87⟩,⟨(R Z988 u87 87),(R Z4774 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,(R Z5771 u96 96),Z1856,Z1856⟩,⟨Z2574,Z6965,Z2574,Z2574⟩⟩,⟨⟨(R Z268 u22 22),Z3602,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R Z5058 u22 22) u78 78),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨Z2006,Z6226,Z2006,Z2006⟩,⟨(R Z2784 u120 120),Z7191,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R Z1407 u92 92),(R Z5158 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z6590,Z2205,Z2205⟩,⟨Z2990,(R Z7450 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z688,(R Z4188 u78 78),Z688,Z688⟩,⟨Z1572,Z5402,Z1572,Z1572⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6797,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3179,(R Z7592 u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z141,Z3373,Z7786,Z141⟩,⟨(R u88 Z1022 88),(R Z4866 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1878,Z5974,Z1878,Z1878⟩,⟨(R u56 Z2635 56),Z7016,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z297 u78 78),Z3654,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1308,(R (R Z5078 u78 78) u96 96),Z1308,Z1308⟩,⟨Z2046,Z6342,Z2046,Z2046⟩,⟨(R u56 Z2841 56),(R Z7252 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨Z1425,(R Z5192 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2234 107),Z6666,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z7478,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4416 u87 87),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1617,(R (R Z5467 u22 22) u96 96),Z1617,Z1617⟩,⟨(R u48 (R u16 Z2453 16) 48),(R Z6845 u92 92),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,⟨Z3206,Z7626,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,Z7722,(R u65 Z27 65)⟩,⟨(R Z906 u22 22),(R Z4582 u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1769,(R Z5608 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z6874,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3500,Z7833,Z182⟩,⟨Z1128,Z4924,Z1128,Z1128⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨Z2681,Z7101,Z2681,Z2681⟩⟩,⟨⟨(R Z347 u87 87),Z3759,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1338,(R (R Z5107 u78 78) u87 87),Z1338,Z1338⟩,⟨Z2076,Z6440,Z2076,Z2076⟩,⟨(R u113 Z2924 113),(R Z7401 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1499 93),(R Z5268 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2272 107),Z6725,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3092,(R Z7530 u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3279 56),(R Z7747 u92 92),(R u1 Z44 1)⟩,⟨Z957,(R (R Z4753 u22 22) u78 78),Z957,Z957⟩,⟨(R u107 Z1815 107),Z5685,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6908,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3543,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z4982,Z1164,Z1164⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨(R u56 Z2748 56),Z7152,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z376 u24 24),Z3816,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1360,(R Z5130 u78 78),Z1360,Z1360⟩,⟨Z2177,(R Z6560 u92 92),Z2177,Z2177⟩,⟨Z2973,Z7437,Z2973,Z2973⟩⟩,⟨⟨(R Z615 u92 92),(R Z4156 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1532,Z5349,Z1532,Z1532⟩,⟨(R u109 Z2320 109),Z6758,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),Z7557,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,Z7770,(R u1 Z100 1)⟩,⟨Z993,(R Z4814 u87 87),Z993,Z993⟩,⟨Z1862,(R Z5777 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z6992 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3613,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1275 u29 29),(R (R Z5063 u78 78) u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R Z2021 u47 47),Z6306,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u56 Z2795 56),Z7197,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z5165 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),Z6600,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2995,Z7456,Z2995,Z2995⟩⟩,⟨⟨Z764,(R Z4216 u96 96),Z764,Z764⟩,⟨Z1580,(R (R Z5419 u22 22) u87 87),Z1580,Z1580⟩,⟨(R u45 Z2336 45),Z6803,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3184,(R Z7596 u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,Z3380,Z7790,Z161⟩,⟨Z1031,Z4876,Z1031,Z1031⟩,⟨Z1882,(R Z5992 u92 92),Z1882,Z1882⟩,⟨(R u56 Z2647 56),Z7024,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z308,Z3672,Z308,Z308⟩,⟨Z1312,(R Z5082 u78 78),Z1312,Z1312⟩,⟨Z2050,(R Z6362 u92 92),Z2050,Z2050⟩,⟨(R u56 Z2846 56),Z7258,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z500,Z3976,Z500,Z500⟩,⟨Z1429,Z5199,Z1429,Z1429⟩,⟨(R u107 Z2238 107),Z6676,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z7482,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4432 u96 96),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u16 Z1631 16),(R Z5485 u22 22),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2491 49),Z6849,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3210,(R Z7688 u92 92),Z3210,Z3210⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41091 ok41091)
