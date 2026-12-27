import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 8191210140627843072142) (lf 7600896307069098344464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663115) (lf 1144030862041350228) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 8707745985290935238668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9740205143287027277830) (lf 13087211555) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288702989) (lf 8855364980474223640600) (lf 3288702989) (lf 3288702989)) (node (lf 1728707) (lf 116009886548010) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 130852622024752) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671497359) (lf 774706001822973982) (lf 10671497359) (lf 10671497359)) (node (lf 4228341811) (lf 1144037459110920220) (lf 4228341811) (lf 4228341811)) (node (lf 614427) (lf 114354779979824) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 1153049059365027882) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677910023) (lf 1080969474624847936) (lf 1677910023) (lf 1677910023)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 882780298319101960) (lf 7047258149) (lf 7047258149)) (lf 3440927))) (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624741008) (lf 9371900831738748370960) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129756332327052) (lf 1004417075240370184) (lf 129756332327052) (lf 129756332327052)) (node (lf 69826572574823) (lf 936826793187737614) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490069641) (lf 1008913528579162128) (lf 13490069641) (lf 13490069641)) (node (lf 16040583311) (lf 900806791724777500) (lf 16040583311) (lf 16040583311)) (node (lf 729159) (lf 17181179987) (lf 729159) (lf 729159)) (node (lf 2007253) (lf 1071984265401319528) (lf 2007253) (lf 2007253))) (node (node (lf 44531361898505) (lf 864785690750451747) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126002723126591642) (lf 7822257243650597011486) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 17181696056) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 1044949469739221040) (lf 17248952545) (lf 17248952545))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111478853765) (lf 8855337977568157040698) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7674485122781442850828) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 6862900447727854010392) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192783) (lf 1004410478438940684) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 81367618945044) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 13624500363) (lf 13624500363)) (node (lf 1378164162030886946) (lf 864793387331960860) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 2023635) (lf 140752454975524) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 1098968476816900132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 114909770817677) (lf 1144008871808172067) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953575611) (lf 954849990474891294) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441441) (lf 140753462091886) (lf 141302345441441) (lf 141302345441441)) (node (lf 3449251) (lf 1071971067906097208) (lf 3449251) (lf 3449251))) (node (node (lf 972865490711117960) (lf 7600743184681767469072) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1646665) (lf 9372026955618059157562) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313)) (lf 3309881))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 7379535382582227583000) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132505178595473) (lf 1004407180038225934) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 1062939682751217700) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 105564055535644) (lf 1171471) (lf 1171471)) (node (lf 11946721428) (lf 954873077803057180) (lf 11946721428) (lf 11946721428)) (node (lf 8120901705) (lf 1004410480452206634) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 114354578456614) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 102265521111098) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2089151) (lf 8855301941074556616748) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 882793497022201864) (lf 1925349) (lf 1925349)) (node (lf 3358995) (lf 1153055660998295662) (lf 3358995) (lf 3358995))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 9371900858127027437632) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 8781415867995595816972) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 123705863954585) (lf 9371783738148436525072) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027415693) (lf 1004379691844468744) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 8781695091172493295628) (lf 16175177957) (lf 16175177957))) (node (node (lf 110510650499207) (lf 107212047613968) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315234829) (lf 8855392002071987912728) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 122607493185586) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 114359947362360) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124557991190806554) (lf 6862963501421172195358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826971) (lf 129756532932656) (lf 1826971) (lf 1826971)) (node (lf 141304358887615) (lf 107756703383600) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268893331) (lf 107215269593152) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 9372026947921477763116) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 140746615554056) (lf 7852564549) (lf 7852564549)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 711652306021744664) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 1004380791624548364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 738678309751390228) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 130854635782286) (lf 1080950779503951900) (lf 130854635782286) (lf 130854635782286)) (node (lf 778311) (lf 950352990869733412) (lf 778311) (lf 778311)) (node (lf 8121147495) (lf 140753461575790) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398541) (lf 900814488306286627) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959791645) (lf 9371783745845017919518) (lf 3959791645) (lf 3959791645)) (node (lf 1827023) (lf 1099000917779185732) (lf 1827023) (lf 1827023)) (node (lf 1157564758318907584) (lf 140751447654448) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10330573028832560988180) (lf 1144030866671910996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670170696942895236) (lf 8265069188806141919290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 7674512144379207122956) (lf 7449927719) (lf 7449927719)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368157466630) (lf 8855148807692109463576) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 53331750363153) (lf 1071972719187050508) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 936830091722686484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 1080971123154092056) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466515) (lf 1008908577555300380) (lf 1466515) (lf 1466515)) (node (lf 1826967) (lf 122608700391462) (lf 1826967) (lf 1826967)) (node (lf 13872496542763149099064) (lf 7674728330355460833316) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 936828446616682632) (lf 900822190994817082) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575583) (lf 7084387488397454164012) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909216) (lf 630578717843881992) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529))) (node (node (lf 1946378251) (lf 9371630615761105649680) (lf 1946378251) (lf 1946378251)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 9002749775282748817420) (lf 15638257865) (lf 15638257865)) (lf 3244349))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 8855274908481676066840) (lf 12550758539) (lf 12550758539)) (node (lf 16175079633) (lf 1071979316391034894) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363561) (lf 114359947362342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43431850270727) (lf 113262784528412) (lf 43431850270727) (lf 43431850270727)) (node (lf 16375906452) (lf 1144024264971190300) (lf 16375906452) (lf 16375906452)) (node (lf 14564368585) (lf 1044957720505810986) (lf 14564368585) (lf 14564368585)) (node (lf 16846332141) (lf 882798990016774186) (lf 16846332141) (lf 16846332141))) (node (node (lf 46731190542357) (lf 1144016568389754938) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592313) (lf 7822320301741961707564) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 1098966279136378888) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 711647914015047696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769540) (lf 1080969471739166784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 76969572433932) (lf 16040943819) (lf 16040943819)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 8265006115321614434320) (lf 106113677861009) (lf 106113677861009)) (node (lf 15906513093) (lf 122604673613832) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 1153055654421626892) (lf 16175177901) (lf 16175177901))) (node (node (lf 84122371432581) (lf 878304191582781456) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 1008889887468552216) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 122608701145156) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306045013) (lf 17181179960) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 927848736225869854) (lf 13892706439) (lf 13892706439)) (node (lf 105015911211163) (lf 7822194193255813709854) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 17181597744) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 17180327984) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671546515) (lf 109964249989192) (lf 10671546515) (lf 10671546515)) (node (lf 46734143692805) (lf 7822284280641524072506) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 900803493189877784) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 1004392886252634124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 936836693356052500) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9597722763) (lf 837759151089598488) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 864785690750451740) (lf 62125695672337) (lf 62125695672337)) (node (lf 974871) (lf 122606552809508) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 8707628904894762926116) (lf 2023667) (lf 2023667))) (node (node (lf 10035389090457605750792) (lf 1008900885470511148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 173727132516380) (lf 8265006123018195828766) (lf 173727132516380) (lf 173727132516380)) (node (lf 53332555800657) (lf 1098992666072997968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 1071986461069115440) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929289) (lf 131954482544752) (lf 88520954929289) (lf 88520954929289)) (node (lf 6912860231) (lf 8265096210403906191418) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 765699906978791436) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 1900708) (lf 7379472332187444281368) (lf 1900708) (lf 1900708)) (node (lf 15101206735) (lf 140752454778892) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913457) (lf 8781587009179482718228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743115) (lf 89620801110044) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 900825483422728220) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002143725928598) (lf 130856849883174) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 1153035864822644772) (lf 8523833403) (lf 8523833403))) (node (node (lf 1543675923) (lf 954865386523361338) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 8264979109117012951084) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 1152998479547695112) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 1153049061915164752) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 864770297587531792) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 7822347334334842257472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 765688905688498188) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326271))) (node (node (node (lf 40133315338247) (lf 3359103) (lf 40133315338247) (lf 40133315338247)) (node (lf 1417261) (lf 7600923333064909127704) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 116008409235476) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 1062942981286101034) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961593089371192508422) (lf 123158389325852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16510238870) (lf 113257751363612) (lf 16510238870) (lf 16510238870)) (node (lf 14564270233) (lf 1098994318964588586) (lf 14564270233) (lf 14564270233)) (node (lf 17181917420) (lf 1098971775351783466) (lf 17181917420) (lf 17181917420))) (node (node (lf 14295408787) (lf 900825483422752832) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047669808) (lf 9371846803936382615596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315)) (lf 3490073)) (node (node (lf 88521357615247) (lf 7379472327789397770256) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262142083443769480) (lf 8265096221399022469198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 1044912086343614476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 864779649745617040) (lf 7822347307946563190800) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 129756332376260) (lf 1004407179635572744) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906676909) (lf 936836692953399310) (lf 15906676909) (lf 15906676909))) (node (node (lf 110511187370117) (lf 878307490117713936) (lf 110511187370117) (lf 110511187370117)) (node (lf 129753983254668) (lf 1143997876692516888) (lf 129753983254668) (lf 129753983254668)) (node (lf 972894631594852500) (lf 129756533358700) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662549) (lf 1044949473497514064) (lf 16443662549) (lf 16443662549))) (node (node (lf 9346855575561) (lf 107212987891742) (lf 9346855575561) (lf 9346855575561)) (node (lf 855786745484361882) (lf 9371720695450234617886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 114354779979832) (lf 6510321749) (lf 6510321749)) (node (lf 17249067233) (lf 1044942872669356080) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237127) (lf 1080977173353726030) (lf 1237127) (lf 1237127)) (node (lf 14295834821) (lf 9371810782835944980538) (lf 14295834821) (lf 14295834821)) (node (lf 15906676933) (lf 1153035862943596552) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 1080947480969052184) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1712209) (lf 1004396184787566604) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1098966279941685268) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 864780748853870616) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660481040) (lf 1008900880973791260) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1777863) (lf 1062965521542905892) (lf 1777863) (lf 1777863)) (node (lf 66528440393833) (lf 936838887815643172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417992841) (lf 1080958476085649452) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956063) (lf 9371846796239801221150) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 1071984262045827155) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 140753863868464) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 684626310076760080) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13490512007) (lf 8855446063959214129210) (lf 13490512007) (lf 13490512007)) (node (lf 1108016365787996358) (lf 1062937482385784844) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 15570600072) (lf 8855211858086892765208) (lf 15570600072) (lf 15570600072)) (node (lf 132505178595529) (lf 116008006500366) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 1153052356423565332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940485) (lf 94562496643100) (lf 9731940485) (lf 9731940485)) (node (lf 12013838485) (lf 1080969471201902620) (lf 12013838485) (lf 12013838485)) (node (lf 5973385241) (lf 950357389318963242) (lf 5973385241) (lf 5973385241)) (node (lf 2056379) (lf 107756703318054) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 1080966172666970147) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 7379562415175108132908) (lf 12819325087) (lf 12819325087)) (node (lf 942187) (lf 1152999579059339272) (lf 942187) (lf 942187)) (node (lf 3293455) (lf 8781713156148537688168) (lf 3293455) (lf 3293455))) (node (node (lf 12550627467) (lf 1008885487810871312) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485861384) (lf 9371873836529263165504) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960523) (lf 7231889365801174908940) (lf 7449960523) (lf 7449960523)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251173) (lf 864774699392434200) (lf 3020251173) (lf 3020251173)) (node (lf 696403) (lf 1062972117538930708) (lf 696403) (lf 696403)) (node (lf 1153054011731837136) (lf 104464342564912) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 113809185431691) (lf 13087211548) (lf 113809185431691) (lf 113809185431691)) (node (lf 171528109367320) (lf 116556286296092) (lf 171528109367320) (lf 171528109367320)) (node (lf 680011) (lf 14965735472) (lf 680011) (lf 680011)) (node (lf 14093884496544902529118) (lf 1153029268155433002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140750441922720) (lf 8265096202707324796972) (lf 140750441922720) (lf 140750441922720)) (node (lf 8929278100447367282850) (lf 7674611221371986198536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 87421577519247) (lf 774698308798349328) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302214667) (lf 1008922872817385556) (lf 5302214667) (lf 5302214667)) (node (lf 1639370194860933164) (lf 140746883989516) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244363))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 8191210140077751713934) (lf 7822257235954015617040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893197963) (lf 1144037459111116896) (lf 13893197963) (lf 13893197963)) (node (lf 1941739) (lf 1153029266142167052) (lf 1941739) (lf 1941739))) (node (node (lf 9740205143287027277828) (lf 878285499884830736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315267629) (lf 927825094175735832) (lf 7315267629) (lf 7315267629)) (node (lf 1990867) (lf 122606956314666) (lf 1990867) (lf 1990867)) (node (lf 8255332403) (lf 17181179952) (lf 8255332403) (lf 8255332403))) (node (node (lf 113810124972175) (lf 837756396002107422) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341803) (lf 131949449314332) (lf 4228341803) (lf 4228341803)) (node (lf 1007643) (lf 116012436029488) (lf 1007643) (lf 1007643)) (node (lf 141304358985975) (lf 9003074050948594499626) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 2080563219) (lf 1080969471201927232) (lf 2080563219) (lf 2080563219)) (node (lf 565315) (lf 1008900882584829996) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 936823494652854280) (lf 7852630117) (lf 7852630117)) (lf 3473695))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 1008885489422041104) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 61028197556295) (lf 1044957718224109576) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1044913185855242254) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13490135177) (lf 1080971122617221136) (lf 13490135177) (lf 13490135177)) (node (lf 12752076942) (lf 927828389891653660) (lf 12752076942) (lf 12752076942)) (node (lf 974937) (lf 17181597856) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 140753058922600) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398543) (lf 864785697394393132) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227823600260169882) (lf 8264979101420431556638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 1004417078864248894) (lf 1040479) (lf 1040479)) (node (lf 17248952513) (lf 1062963868517138480) (lf 17248952513) (lf 17248952513))) (node (node (lf 31337759285257) (lf 1080980469741125716) (lf 31337759285257) (lf 31337759285257)) (node (lf 15369674949) (lf 900822188109135930) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 1152999579327774732) (lf 1892455) (lf 1892455)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 7084261376612771282968) (lf 15369347237) (lf 15369347237)) (node (lf 53331750412305) (lf 1004417075508805644) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 855765297221992468) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164161560985618) (lf 900822184887795740) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728663) (lf 116009885581350) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164280) (lf 140748494602276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 114909770817673) (lf 1144021519279570988) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953575611) (lf 8855446048566051340318) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 5239505895649074839560) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 140751447654456) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 7822104113566684741648) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 1144016568390189114) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 8560027917512914272268) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 7600896311467144855576) (lf 12550774955) (lf 12550774955)) (node (lf 15101206729) (lf 1004417075643023374) (lf 15101206729) (lf 15101206729)) (node (lf 13577312604388730732592) (lf 140748495519780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 17043571204107) (lf 107215269134364) (lf 17043571204107) (lf 17043571204107)) (node (lf 16376021156) (lf 1008916274136809500) (lf 16376021156) (lf 16376021156)) (node (lf 5973286937) (lf 950373881993625642) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 801734195516145706) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 107214866939962) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 864785694508711980) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 936836692550746120) (lf 1990885) (lf 1990885)) (lf 3391763)) (node (node (lf 34636696838159) (lf 6862900443329807499280) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906181) (lf 8855446067257749012544) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 106113677910161) (lf 7379562399781945344016) (lf 106113677910161) (lf 106113677910161)) (node (lf 15906463941) (lf 1004380791356112904) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 1153049057351761932) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268778631) (lf 774698303698001936) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 954846691940007960) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 14161281080) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 127554087092280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 864780749256523806) (lf 13892706443) (lf 13892706443)) (node (lf 105015911276715) (lf 7084324430306089467934) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 129757338239024) (lf 1728715) (lf 1728715)) (node (lf 140204578824383) (lf 114354578456624) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10671562903) (lf 1144021520621748288) (lf 10671562903) (lf 10671562903)) (node (lf 1663171) (lf 1144008871808794668) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7674647250169005228040) (lf 7852564517) (lf 7852564517)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 774702701744455704) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 116009215295500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 765699907515662356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2885787659) (lf 734173610880778264) (lf 2885787659) (lf 2885787659)) (node (lf 15973466254) (lf 86869471903772) (lf 15973466254) (lf 15973466254)) (node (lf 778263) (lf 1004396186398179364) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 140753864228980) (lf 8523800691) (lf 8523800691))) (node (node (lf 44533509398537) (lf 927836086473162787) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362444829) (lf 7379562407478526738462) (lf 4362444829) (lf 4362444829)) (node (lf 2089183) (lf 1044951125986181200) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 1062977062656868400) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 1080987068958376032) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630279) (lf 8855364999165921312826) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8707529812508821061644) (lf 7986798631) (lf 7986798631)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368157466630) (lf 711652312061558808) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843385361) (lf 1071979316256817164) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1071938082557067284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24740957921293) (lf 107212585238552) (lf 24740957921293) (lf 24740957921293)) (node (lf 1990835) (lf 1080966172666970140) (lf 1990835) (lf 1990835)) (node (lf 2023623) (lf 122609505796134) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233932) (lf 900827140340645946) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 17114341567) (lf 7379535393577343860780) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 7674476113383164837896) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260681) (lf 1153052359644790852) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 711647907975233552) (lf 3959660571) (lf 3959660571)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 1153011673955860492) (lf 16175145189) (lf 16175145189)) (lf 3277117))) (node (node (node (lf 891795199122014343) (lf 3187075) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 15772115115) (lf 837753101628162072) (lf 15772115115) (lf 15772115115)) (node (lf 15101206673) (lf 140752454795278) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363537) (lf 93469226172458) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 43432789811215) (lf 116559171977244) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752142486) (lf 954876376337989660) (lf 12752142486) (lf 12752142486)) (node (lf 14564368537) (lf 1062965521945559082) (lf 14564368537) (lf 14564368537)) (node (lf 17248985325) (lf 936842186350526506) (lf 17248985325) (lf 17248985325))) (node (node (lf 46731190509573) (lf 1144021520219095098) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592305) (lf 8265042159511796252716) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 140748226887688) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 9371657637358869921808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7969930299079227113608) (lf 9372026958916594040896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 855760899175481356) (lf 16040943787) (lf 16040943787)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 8855301925681393827856) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027366541) (lf 950352988990685192) (lf 14027366541) (lf 14027366541)) (node (lf 16175177901) (lf 7674512145478718750734) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731907717) (lf 864770297587589136) (lf 9731907717) (lf 9731907717)) (node (lf 95119165653132) (lf 9371954879332323426328) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307415701) (lf 114359947386960) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675405039932162148) (lf 936853186835775550) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892837519) (lf 954870333990141982) (lf 13892837519) (lf 13892837519)) (node (lf 138001528610987) (lf 8264916051025648255006) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 17181696048) (lf 1663131) (lf 1663131)) (node (lf 9445881518900173848766) (lf 936853181466918960) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1237139) (lf 1144024269602144328) (lf 1237139) (lf 1237139)) (node (lf 11953940565910847266882) (lf 8265006138411358617658) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 1315075282931302404) (lf 927825091356753944) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8781650092566125297806) (lf 116007872282636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 1044923084413141012) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 837753098071392280) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446929) (lf 900814488306286620) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 1004407181514620964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 1153014974101405732) (lf 17114783975) (lf 17114783975))) (node (node (lf 10035389090457605734408) (lf 1008900880973979692) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564735) (lf 8855301933377975222302) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1098994321514725456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 1099008059235991600) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 1144046257687216240) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217785703672605851654) (lf 8855392020763685584954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 87970325856268) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 15570600072) (lf 7600833261072361553944) (lf 15570600072) (lf 15570600072)) (node (lf 16174948559) (lf 116009215311886) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 9002947938064399990804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940491) (lf 107212987154460) (lf 9731940491) (lf 9731940491)) (node (lf 12550824083) (lf 927847081589604380) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 17181696038) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 1153049058962374692) (lf 2089211) (lf 2089211))) (node (node (lf 3422724115) (lf 954870335869190202) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 8855274919476792344620) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 720654014831771656) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 8781713142954398154832) (lf 3244301) (lf 3244301))) (node (node (lf 10671579275) (lf 900799095143366672) (lf 10671579275) (lf 10671579275)) (node (lf 99135164195684672269221896) (lf 8265069192104676802624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 6567806579146423091212) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288703019) (lf 7822284261949826400280) (lf 3288703019) (lf 3288703019)) (node (lf 132505178546321) (lf 1004410478975811604) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314385) (lf 140748898172970) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961593097067773902854) (lf 131952334995484) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16510337174) (lf 1144027563506122780) (lf 16510337174) (lf 16510337174)) (node (lf 761931) (lf 140751649718314) (lf 761931) (lf 761931)) (node (lf 16779215084) (lf 140748897255466) (lf 16779215084) (lf 16779215084))) (node (node (lf 10268876933) (lf 900827140743299136) (lf 10268876933) (lf 10268876933)) (node (lf 141300197744801) (lf 7822347323339725979692) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925283) (lf 74770012225544) (lf 1925283) (lf 1925283)) (lf 3522841)) (node (node (lf 105014166282395) (lf 7822194185559232315408) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560262142083443753096) (lf 8855392031758801862734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1062926485121531916) (lf 1941613) (lf 1941613)) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1008894837821472912) (lf 8265096187314162008080) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362766885004) (lf 936823494854443016) (lf 114362766885004) (lf 114362766885004)) (node (lf 1941677) (lf 1044923084010487822) (lf 1941677) (lf 1941677))) (node (node (lf 13490004101) (lf 927848735286345744) (lf 13490004101) (lf 13490004101)) (node (lf 12819193999) (lf 774706000279355420) (lf 12819193999) (lf 12819193999)) (node (lf 1098997070630109332) (lf 129757338665068) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007283) (lf 1062963872007028816) (lf 2007283) (lf 2007283))) (node (node (lf 26939175854093) (lf 837764092583575587) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004372998078634) (lf 7084387480700872769566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 116012436029496) (lf 6510321693) (lf 6510321693)) (node (lf 17249067201) (lf 1062957271447273520) (lf 17249067201) (lf 17249067201))) (node (node (lf 1253401) (lf 113262784872526) (lf 1253401) (lf 1253401)) (node (lf 15369576645) (lf 7600959380553625829434) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 1417381) (lf 83570937004056) (lf 1417381) (lf 1417381)) (node (lf 53331750412361) (lf 116007872364556) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 140748226986004) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661712) (lf 1080958476085461020) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023641) (lf 1062972118612672548) (lf 2023641) (lf 2023641)) (node (lf 66528440393785) (lf 1044925280483147812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114908697059465) (lf 1080971124496269356) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823216705567) (lf 7822347315643144585246) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315920) (lf 1071984269629177960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 936846584397103154) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134356) (lf 6346364587667236257808) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503843527) (lf 1008908579166224442) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 6272631652368769122316) (lf 1908841) (lf 1908841)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 774702706844860440) (lf 1400875) (lf 1400875)) (node (lf 114912858284177) (lf 950352989393338382) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 765702107344224292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021453) (lf 107213926793244) (lf 11611021453) (lf 11611021453)) (node (lf 16443138213) (lf 105561169854492) (lf 16443138213) (lf 16443138213)) (node (lf 6510288969) (lf 116009885696042) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 114354578391078) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 12013707411) (lf 12013707411)) (node (lf 17114325179) (lf 7600923344060025405484) (lf 17114325179) (lf 17114325179)) (node (lf 876579) (lf 7674512142180183867400) (lf 876579) (lf 876579)) (node (lf 3375377) (lf 1153051262549065832) (lf 3375377) (lf 3375377))) (node (node (lf 837756402512576650) (lf 1080943082922541072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595147973) (lf 8265096213702441074752) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 7674611223571009454092) (lf 7449960491) (lf 7449960491)) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 9371810764144247308312) (lf 3020251149) (lf 3020251149)) (node (lf 942163) (lf 116009483894820) (lf 942163) (lf 942163)) (node (lf 1153054011731804368) (lf 114359947362352) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 87420906365063) (lf 139648916504604) (lf 87420906365063) (lf 87420906365063)) (node (lf 171531867521081) (lf 1144030862041055260) (lf 171531867521081) (lf 171531867521081)) (node (lf 1007699) (lf 122608297689136) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902398014) (lf 8707800044979138199594) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 8855392013067104190508) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315726437) (lf 8707628889501600137224) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 8191075032088930599054) (lf 9371720687753653223440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12175328513094792527882) (lf 9371954912317672259668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329701420) (lf 140746884055052) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 8855274904083629555728) (lf 88521357598865) (lf 88521357598865)) (node (lf 14027415749) (lf 1144046255204139120) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 8560226075896518934540) (lf 15906726061) (lf 15906726061))) (node (node (lf 84122371432583) (lf 89619861569552) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 9371873814539030609944) (lf 3020201997) (lf 3020201997)) (node (lf 1728659) (lf 14161281072) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 104464342564920) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 837759151492251678) (lf 13892722831) (lf 13892722831)) (node (lf 3959840811) (lf 1144046255204073500) (lf 3959840811) (lf 3959840811)) (node (lf 104576584825608356753915930) (lf 127557509644336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 1153051258388316202) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563207) (lf 1080971125838446656) (lf 2080563207) (lf 2080563207)) (node (lf 614467) (lf 9371954890327439704108) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1044909887320358920) (lf 7315693637) (lf 7315693637)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 9371954874934276915216) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465414) (lf 1062972116733624328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 140747018207246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379382255801213173892) (lf 107212048367632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15973466282) (lf 954849988058529820) (lf 15973466282) (lf 15973466282)) (node (lf 729111) (lf 17181696160) (lf 729111) (lf 729111)) (node (lf 8121147507) (lf 1071986464424575084) (lf 8121147507) (lf 8121147507))) (node (node (lf 26939175837705) (lf 864785690951942188) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362559533) (lf 8855274911780210950174) (lf 4362559533) (lf 4362559533)) (node (lf 778271) (lf 140752455188542) (lf 778271) (lf 778271)) (node (lf 17248821441) (lf 1071971067906097200) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 14295801989) (lf 9371846811632964010042) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 6272559594774731063308) (lf 7449944167) (lf 7449944167)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 161630826807302) (lf 7600770210677578252312) (lf 161630826807302) (lf 161630826807302)) (node (lf 62127843434513) (lf 1044957718492545036) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762366017742) (lf 936830091722620948) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 927843783054671900) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827015) (lf 14965669926) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466033208) (lf 936838887815708708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 720655664502898824) (lf 864793393975787578) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115691405471) (lf 9372026940224896368670) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 720652915320127496) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707))) (node (node (lf 2080612379) (lf 8855121781696298680336) (lf 2080612379) (lf 2080612379)) (node (lf 44535120453641) (lf 7600959383852160712768) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 8707601870102859120652) (lf 132506789404873) (lf 132506789404873)) (lf 3178813))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 7822257240352062128152) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1044957718626762766) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 10737811494) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43431850270731) (lf 109962102112284) (lf 43431850270731) (lf 43431850270731)) (node (lf 16376021140) (lf 1080973869248479260) (lf 16376021140) (lf 16376021140)) (node (lf 8120901657) (lf 1004417077522071594) (lf 8120901657) (lf 8120901657)) (node (lf 17249034485) (lf 93462246850602) (lf 17249034485) (lf 17249034485))) (node (node (lf 46731190509587) (lf 1144016568389681187) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1062937482117349384) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 10551960965571011592206) (lf 7084261372214724771856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 1008911877701107776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1153014972490792972) (lf 15906726059) (lf 15906726059)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 123705863954577) (lf 7600923328666862616592) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624713357) (lf 116009215262728) (lf 13624713357) (lf 13624713357)) (node (lf 132507057823917) (lf 9003074034455920082956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187370119) (lf 837759150552727568) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 9371900836136794882072) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 14966587448) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 129753110380600) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 878307491057238046) (lf 10671480967) (lf 10671480967)) (node (lf 105015911276699) (lf 7379472335485979164702) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 130856849883184) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 129749620293680) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 936823494652919816) (lf 6778560549) (lf 6778560549)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 837753097467166744) (lf 1351843) (lf 1351843)) (node (lf 100949364644899552838074382) (lf 122606285062156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 87970862727188) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 878288798956634136) (lf 5033271307) (lf 5033271307)) (node (lf 35737416605713) (lf 1144001175226662940) (lf 35737416605713) (lf 35737416605713)) (node (lf 974919) (lf 116009482977316) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 765702099828031524) (lf 8523800679) (lf 8523800679))) (node (node (lf 10035389073414974177288) (lf 927848737165393964) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1423172670513840156) (lf 7600923336363444011038) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1826975) (lf 1062972121565462608) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 1071984262045827120) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 123158389522528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302198343) (lf 927843785873408058) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1153002877862707212) (lf 6912794663) (lf 6912794663)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 15637717129) (lf 6862963498122637312024) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192721) (lf 1099000914021089292) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 8560226080294565445652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887652990688889487364) (lf 1144003925751349272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 102262634922012) (lf 12550824083) (lf 12550824083)) (node (lf 1630359) (lf 127558314950694) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 8781587017975575740452) (lf 8523833459) (lf 8523833459))) (node (node (lf 936836693155233928) (lf 927843788759089210) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953575583) (lf 7600896322462261133356) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397715736690848) (lf 8559919828922833928200) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449))) (node (node (lf 2080595987) (lf 774698303697944592) (lf 2080595987) (lf 2080595987)) (node (lf 57729259970569) (lf 900825486644019264) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 765688905285812236) (lf 15638241481) (lf 15638241481)) (lf 3211583))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 9371783742546483036184) (lf 15771984011) (lf 15771984011)) (node (lf 16174948497) (lf 116009215361044) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 93469226237994) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789794827) (lf 116561319460892) (lf 43432789794827) (lf 43432789794827)) (node (lf 16510337202) (lf 1008919572671741980) (lf 16510337202) (lf 16510337202)) (node (lf 15101272265) (lf 1071972721200316458) (lf 15101272265) (lf 15101272265)) (node (lf 140754267570412) (lf 1044928579018031146) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10182981044251920580612) (lf 900825483422728227) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356228145) (lf 8855337969871575646252) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 738665108900970504) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 6862963493724590800912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560226109437932765320) (lf 1144019866925072448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 882782497342357516) (lf 16846250155) (lf 16846250155)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 864770301345923088) (lf 123708011454617) (lf 123708011454617)) (node (lf 15906513037) (lf 1004396184519131144) (lf 15906513037) (lf 15906513037)) (node (lf 1941733) (lf 87970460073998) (lf 1941733) (lf 1941733))) (node (node (lf 110510650499205) (lf 864780748316999696) (lf 110510650499205) (lf 110510650499205)) (node (lf 129753983303844) (lf 1080947481506611224) (lf 129753983303844) (lf 129753983303844)) (node (lf 134704470204565) (lf 114359947485264) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463279188) (lf 140750240350270) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816351084699) (lf 8855211861385427648542) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 1004410480989077554) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 140750239547440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546503) (lf 954876383787122766) (lf 10671546503) (lf 10671546503)) (node (lf 11953940559313576148996) (lf 8855301948771138011194) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069726666786) (lf 954846689523630104) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8781650092566125265038) (lf 122604942049292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1062937482922655764) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476770955) (lf 878304192119652376) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381414416) (lf 927836086473162780) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777875) (lf 1004417077119418404) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 90163711967268) (lf 2089207) (lf 2089207))) (node (node (lf 79724190736521) (lf 1008913530458210348) (lf 79724190736521) (lf 79724190736521)) (node (lf 35738356244511) (lf 864777997927317534) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 140751447679056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 140753326932016) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394325) (lf 1144046259834699888) (lf 119307817394325) (lf 119307817394325)) (node (lf 13893181639) (lf 954865383637680186) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 87970325921804) (lf 16577847527) (lf 16577847527)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 15570600072) (lf 7822194189957278826520) (lf 15570600072) (lf 15570600072)) (node (lf 14027448465) (lf 122606285078542) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 1153035863748902932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 94560953065500) (lf 11610988683) (lf 11610988683)) (node (lf 16308986035) (lf 954868679756480540) (lf 16308986035) (lf 16308986035)) (node (lf 5973385289) (lf 116009885630506) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 1153051257985663012) (lf 2056435) (lf 2056435))) (node (node (lf 3422740499) (lf 1008908582051905594) (lf 3422740499) (lf 3422740499)) (node (lf 12819325087) (lf 837764096744439852) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 639585917098639368) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 1153052360450097232) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 927820693310242832) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527523827993837576) (lf 8855365002464456196160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 765688906225369100) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 3408255) (lf 40133315338245) (lf 40133315338245)) (node (lf 26941055131661) (lf 8265006119719660945432) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 936830091924209684) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 97867272699952) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87420906365067) (lf 131954482479132) (lf 87420906365067) (lf 87420906365067)) (node (lf 135252682358934) (lf 1008922871206674460) (lf 135252682358934) (lf 135252682358934)) (node (lf 1007709) (lf 116010422517808) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 1062942977796014122) (lf 17181868268) (lf 17181868268))) (node (node (lf 14295441557) (lf 927848738507571264) (lf 14295441557) (lf 14295441557)) (node (lf 12953567392) (lf 8265069181109560524844) (lf 12953567392) (lf 12953567392)) (node (lf 1990851) (lf 936823494652772360) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 88521357582479) (lf 8264916043329066860560) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 1071933684510490636) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079192) (lf 8855391997673941401616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 129756332376204) (lf 950373879711924232) (lf 129756332376204) (lf 129756332376204)) (node (lf 1957999) (lf 1062937482520002574) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 954852740864573456) (lf 10268844169) (lf 10268844169)) (node (lf 16040583339) (lf 837756396002066460) (lf 16040583339) (lf 16040583339)) (node (lf 9002984002601856041108) (lf 130856850292846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 1071971071261786192) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361898509) (lf 837764099630121004) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372998078618) (lf 7379535385880762466334) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 122609505796152) (lf 6241820701) (lf 6241820701)) (node (lf 141304358904033) (lf 1071964470836232240) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 13745439023113) (lf 1144027568137027662) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490495621) (lf 7822320309438543102010) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 720654015100207116) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 1351813) (lf 1143997876691763224) (lf 1351813) (lf 1351813)) (node (lf 62127843434569) (lf 122604942131212) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 765693303735009300) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 94566053412892) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 1071979317867429924) (lf 1777815) (lf 1777815)) (node (lf 66528440295481) (lf 1062939679261065252) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88520417976457) (lf 94566053412899) (lf 88520417976457) (lf 88520417976457)) (node (lf 1432179870104240158) (lf 8265096195010743402526) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 141302345441489) (lf 1071986468652433516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326211) (lf 140750239547448) (lf 3326211) (lf 3326211))) (node (node (lf 972861642219094152) (lf 6862873421732043227152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893165191) (lf 9371954898024021098554) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 738667307924226060) (lf 66528037642343) (lf 66528037642343)) (lf 3227961))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 10994520700901422022666) (lf 9371720692151699734552) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132506252353743) (lf 122605076348942) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 90170691289124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988677) (lf 102265520603164) (lf 11610988677) (lf 11610988677)) (node (lf 16443138197) (lf 1144019866924613660) (lf 16443138197) (lf 16443138197)) (node (lf 8120967257) (lf 950363986388828202) (lf 8120967257) (lf 8120967257)) (node (lf 17114816747) (lf 127550328537126) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403111059) (lf 1080966172667043898) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866527) (lf 7822284272944942678060) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 87970057420808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1153052362060709992) (lf 3457297) (lf 3457297))) (node (node (lf 1946329101) (lf 79172890492944) (lf 1946329101) (lf 1946329101)) (node (lf 128106595147913) (lf 8855392024062220468288) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 8560054939110678544396) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234859) (lf 8855337958876459368472) (lf 7315234859) (lf 7315234859)) (node (lf 679955) (lf 122606553661476) (lf 679955) (lf 679955)) (node (lf 1153054011597586640) (lf 127554087092272) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731956871) (lf 139651063988252) (lf 9731956871) (lf 9731956871)) (node (lf 171531867463704) (lf 1080987063388209180) (lf 171531867463704) (lf 171531867463704)) (node (lf 679963) (lf 116011630624816) (lf 679963) (lf 679963)) (node (lf 14093884496544365527102) (lf 1153035865225297962) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910035) (lf 1008913531800387648) (lf 1677910035) (lf 1677910035)) (node (lf 140750441922720) (lf 954857687056285740) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852597349) (lf 1153014972222357512) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 8191210140627843104918) (lf 7084387473004291375120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695947) (lf 1080980466855444564) (lf 1695947) (lf 1695947)) (node (lf 16175177963) (lf 7674728317161321299980) (lf 16175177963) (lf 16175177963)) (lf 3359055))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 837748703581650960) (lf 106113677910169) (lf 106113677910169)) (node (lf 15906513099) (lf 950336496316022792) (lf 15906513099) (lf 15906513099)) (node (lf 15906726061) (lf 8707908114877520871436) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907719) (lf 79169333723152) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 8265096191712208519192) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 14966587440) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 107762877497400) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480971) (lf 837756396606275614) (lf 10671480971) (lf 10671480971)) (node (lf 8254873643) (lf 139646433427484) (lf 8254873643) (lf 8254873643)) (node (lf 2056415) (lf 127558314950704) (lf 2056415) (lf 2056415)) (node (lf 141304358953151) (lf 936846584397054000) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256524826167014998022) (lf 105564055994432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1614019) (lf 1080958476622889004) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1062924286098276360) (lf 7315693605) (lf 7315693605)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 1143993478646005776) (lf 319523) (lf 319523)) (node (lf 100948774286038799349235726) (lf 1071979315988381704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 1153049057485979662) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 89620398440472) (lf 1138699) (lf 1138699)) (node (lf 15973302414) (lf 1008893184392282140) (lf 15973302414) (lf 15973302414)) (node (lf 680007) (lf 122606552662052) (lf 680007) (lf 680007)) (node (lf 8523817079) (lf 140753327358060) (lf 8523817079) (lf 8523817079))) (node (node (lf 44531361882121) (lf 878307491996762156) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362559517) (lf 837756400163045406) (lf 4362559517) (lf 4362559517)) (node (lf 1843423) (lf 1062972120760156228) (lf 1843423) (lf 1843423)) (node (lf 141303419248833) (lf 1098992666072973360) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10330573011789929414664) (lf 116561319755860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369543813) (lf 7822347331036307374138) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 666609713886167052) (lf 7047274535) (lf 7047274535)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 161635054706722) (lf 7822131139562495524888) (lf 161635054706722) (lf 161635054706722)) (node (lf 62128917192777) (lf 1062965519932293132) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1062930883168043028) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 1080953530968047640) (lf 15944059559947) (lf 15944059559947)) (node (lf 1532083) (lf 954865381221548060) (lf 1532083) (lf 1532083)) (node (lf 2023647) (lf 14965735462) (lf 2023647) (lf 2023647)) (node (lf 13872496543862660726840) (lf 140748494667812) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7674566190327676371080) (lf 878307492936286266) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1581247) (lf 1144001175227400222) (lf 1581247) (lf 1581247)) (node (lf 1013431976446263456) (lf 6272523563778688778248) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761))) (node (node (lf 1946378259) (lf 684626316250775568) (lf 1946378259) (lf 1946378259)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 8781388846397831544844) (lf 16175145191) (lf 16175145191)) (lf 3195197))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 8264979098121896673304) (lf 15772000427) (lf 15772000427)) (node (lf 14027399313) (lf 1062972117136277518) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107217) (lf 10737877030) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17043571204103) (lf 109964249595932) (lf 17043571204103) (lf 17043571204103)) (node (lf 134152365310100) (lf 109959216431132) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101272277) (lf 1044951123436044330) (lf 15101272277) (lf 15101272277)) (node (lf 17249034477) (lf 855777391849898026) (lf 17249034477) (lf 17249034477))) (node (node (lf 15944596496389) (lf 1144016570873266234) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581121) (lf 7600959372857044434988) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1071944681372106760) (lf 1925351) (lf 1925351)) (lf 3293463)) (node (node (lf 10551960982613777399830) (lf 7822131135164449013776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035209) (lf 9371954901322555981888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 801717702841729036) (lf 16846282987) (lf 16846282987)) (lf 3293509)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 7822284257551779889168) (lf 123708011454623) (lf 123708011454623)) (node (lf 15906463885) (lf 1004392885984198664) (lf 15906463885) (lf 15906463885)) (node (lf 1974509) (lf 1153051256375050252) (lf 1974509) (lf 1974509))) (node (node (lf 13490004103) (lf 837748700024881168) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 8855446045267516456984) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 116011631378500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 134151156957240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610995) (lf 7600833264370896437278) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728667) (lf 134154579509296) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 130849266139184) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253527) (lf 1008916280780783688) (lf 1253527) (lf 1253527)) (node (lf 55531042054213) (lf 7600923351756606799930) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 7674701293364533772296) (lf 15906709733) (lf 15906709733)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 864774695634042904) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 950349690724188172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 882793497827508244) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2885804043) (lf 837753097467224088) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446957) (lf 837764092583575580) (lf 62126769446957) (lf 62126769446957)) (node (lf 581655) (lf 122606552743972) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 7674611236765148987428) (lf 17114783987) (lf 17114783987))) (node (node (lf 10035389090457605750796) (lf 1008900880973791267) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 173727132631084) (lf 7822284265248361283614) (lf 173727132631084) (lf 173727132631084)) (node (lf 1843297) (lf 1071979320820219984) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 140753058463792) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 1144037463741677664) (lf 88520954929301) (lf 88520954929301)) (node (lf 4899528711) (lf 9371873833230728282170) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 738678309214519308) (lf 16040927463) (lf 16040927463)) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 1343624) (lf 7084324427007554584600) (lf 1343624) (lf 1343624)) (node (lf 14027448521) (lf 140751649472524) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 8707800032884510294036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887652997285959254020) (lf 1144021517937393688) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308986035) (lf 1144016568389681180) (lf 16308986035) (lf 16308986035)) (node (lf 2023575) (lf 129757338239014) (lf 2023575) (lf 2023575)) (node (lf 8523833451) (lf 9002947946860493013028) (lf 8523833451) (lf 8523833451))) (node (node (lf 936836693155217544) (lf 927848738104918074) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114341567) (lf 7822257251347178405932) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8707493781512778776584) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 8781695128555888640080) (lf 3326217) (lf 3326217))) (node (node (lf 3959676955) (lf 837748699420655632) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 76969035481100) (lf 16175145161) (lf 16175145161)) (lf 3244351))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913990596238000266) (lf 7379562404179991855128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 950352989795991572) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 936842191719497770) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43432789794823) (lf 123156241842204) (lf 43432789794823) (lf 43432789794823)) (node (lf 135252682358934) (lf 1080977167783411740) (lf 135252682358934) (lf 135252682358934)) (node (lf 15101272217) (lf 1071979318270083114) (lf 15101272217) (lf 15101272217)) (node (lf 17181917428) (lf 1062942977795948586) (lf 17181917428) (lf 17181917428))) (node (node (lf 10268876947) (lf 900825489529700416) (lf 10268876947) (lf 10268876947)) (node (lf 4362543153) (lf 900814491527741484) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (lf 3473689)) (node (node (lf 88521357615255) (lf 7084324422609508073488) (lf 88521357615255) (lf 88521357615255)) (node (lf 8560262138234951729288) (lf 8265096218100487585864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 936825693676109836) (lf 15772246187) (lf 15772246187)) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 9371810759746200797200) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906414733) (lf 116007603929096) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 882793497424855054) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268778629) (lf 864770297789153296) (lf 10268778629) (lf 10268778629)) (node (lf 129753983303820) (lf 9372026936926361485336) (lf 129753983303820) (lf 129753983303820)) (node (lf 1098997070630109380) (lf 127557510103144) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039932047444) (lf 1071964474192019524) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1187857) (lf 1080971123556745246) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 774706005379743774) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021966727823514) (lf 122608297689144) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17249067249) (lf 936856480001851440) (lf 17249067249) (lf 17249067249))) (node (node (lf 1302679) (lf 1008919579315667022) (lf 1302679) (lf 1302679)) (node (lf 11953940565910645915652) (lf 864793391090106426) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1008889885857382424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 950352989259120652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 1071944682177413140) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 864774695634100248) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154988) (lf 954857684640038940) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1827033) (lf 1044957720103157796) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 882795691481890852) (lf 2023655) (lf 2023655))) (node (node (lf 88520417992845) (lf 1080958476085461027) (lf 88520417992845) (lf 88520417992845)) (node (lf 69823350956091) (lf 9371810767442782191646) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348696) (lf 1062977070374420584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 140753461166128) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394313) (lf 139651063988344) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503794375) (lf 9371900854828492554298) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 936836692819181580) (lf 16040911047) (lf 16040911047)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 1900680) (lf 8264916047727113371672) (lf 1900680) (lf 1900680)) (node (lf 123709085573321) (lf 1004392886386851854) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 1153049057888632852) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95117487743109) (lf 94568939094044) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 1008911876090232860) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901717) (lf 122606955397162) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 1153055656032239652) (lf 2056427) (lf 2056427))) (node (node (lf 82814444134824463330082835) (lf 1008913531397734458) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183)) (node (lf 3211535) (lf 1153055658985029712) (lf 3211535) (lf 3211535))) (node (node (lf 12550627475) (lf 954842291477118992) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877768) (lf 927847084408291392) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255299691) (lf 7010528436916257636364) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416811) (lf 8855301930079440338968) (lf 59926672416811) (lf 59926672416811)) (node (lf 8855446076609906933904) (lf 950373880517230612) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 10737877040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731956875) (lf 10939727900) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023577) (lf 1080980466318344220) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 14160429104) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 8707746001783609655338) (lf 2089087) (lf 2089087))) (node (node (lf 14295408773) (lf 954868685058244672) (lf 14295408773) (lf 14295408773)) (node (lf 17181450430) (lf 9371873825534146887724) (lf 17181450430) (lf 17181450430)) (node (lf 1597603) (lf 765686706665242632) (lf 1597603) (lf 1597603)) (lf 3391773)) (node (node (lf 105014166282383) (lf 8855211853688846254096) (lf 105014166282383) (lf 105014166282383)) (node (lf 7181295691) (lf 8855446078252865290324) (lf 7181295691) (lf 7181295691)) (node (lf 13429734148749317144620) (lf 1098955282677366796) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 954842293893496848) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129755929673868) (lf 936823495659749384) (lf 129755929673868) (lf 129755929673868)) (node (lf 69826572574827) (lf 140748226936846) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 110511187435657) (lf 954870333050617872) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 864777994168942620) (lf 16040419471) (lf 16040419471)) (node (lf 1098995421161226388) (lf 134155385176180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007269) (lf 140751448309840) (lf 2007269) (lf 2007269))) (node (node (lf 26939175854089) (lf 878304193461829676) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004372998013082) (lf 7600896314765679738910) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 130856849883192) (lf 794719) (lf 794719)) (node (lf 141304358772929) (lf 140750642249776) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31337759301653) (lf 1008922875703066708) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377215173) (lf 8265042167208377647162) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 639588116121894924) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 1876133) (lf 6346391613663047041048) (lf 1876133) (lf 1876133)) (node (lf 44535523123217) (lf 950367282910494732) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 8707628896098669903892) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 900827138058944536) (lf 11476885643) (lf 11476885643)) (node (lf 1378133375235407890) (lf 1144008871808172060) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1728711) (lf 140751649669156) (lf 1728711) (lf 1728711)) (node (lf 66528306077753) (lf 1071946878650023972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697043081) (lf 107213927415852) (lf 114908697043081) (lf 114908697043081)) (node (lf 1432213955031851066) (lf 8855392005370522796062) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 123709622460577) (lf 1099008066416705644) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134344) (lf 7084234350616960499728) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15503777927) (lf 1080966173204283450) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 738667308461096972) (lf 66527500755017) (lf 66527500755017)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380184383522) (lf 7084387477402337886232) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 123709085573265) (lf 122605076414478) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 936838893184614436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 107214866432028) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443023509) (lf 927851479636181020) (lf 16443023509) (lf 16443023509)) (node (lf 6510288921) (lf 950367284923760682) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 17180262438) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013756563) (lf 1080971125435793466) (lf 12013756563) (lf 12013756563)) (node (lf 1564831) (lf 8265006130714777223212) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 87970057486344) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1153052362329145452) (lf 3522833) (lf 3522833))) (node (node (lf 10478164980977407000588) (lf 1143993478645252112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035269) (lf 954868682172563520) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8707628891700623392780) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 107214866432035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288703013) (lf 7822347312344609701912) (lf 3288703013) (lf 3288703013)) (node (lf 1745107) (lf 14966587430) (lf 1745107) (lf 1745107)) (node (lf 8255348851) (lf 129753110380592) (lf 8255348851) (lf 8255348851))) (node (node (lf 113809185431687) (lf 774706000279396382) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 123153356161052) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 122608700391472) (lf 1007691) (lf 1007691)) (node (lf 14093884494345342271550) (lf 8707908131370195288106) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080579607) (lf 1080969471201902627) (lf 2080579607) (lf 2080579607)) (node (lf 17181450400) (lf 9371900847131911159852) (lf 17181450400) (lf 17181450400)) (node (lf 7047258181) (lf 74770549178376) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 8191210140627843104910) (lf 7379535378184181071888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1925323) (lf 9372026969911710318676) (lf 1925323) (lf 1925323)) (node (lf 16175177963) (lf 8560172032700990390284) (lf 16175177963) (lf 16175177963)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p35622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216202fc1d903ae00b2005cf671aea35e4114885300be002c6c582470f2a1cc43d087b3060a3fc42ac825e80173d9c6bc82291aea017c6c6800b1b1e091c3c9872d0f8a360c1b6885306060cba005cd8d1b060dbc11d805f00163d9c6ba8d7910a6360c11e82d905b6356c1838d930baa16ac39687a70f8a0ad42ab8330860f308411682570b2a0c1c2d785df0cca1c242d686ee8e13144436a870b0af219141c482a1086116b612b85af0e1219141508f8b1f650c1e11d805f1b1a002c7b38d751af2214c6c18d950bb60c1c2d5872d0f4e1f1415a8117047a0b646ad80df1fc516ae11487930f3e0924196c00904c10c1e1b78d8284eb21b43a8405f860e35d42d48d951ece35e4114805f001202bc1228d570f2a1cc43d0827506060a846c7405f9aea16a46ca85551ece35e4114885304c21e843988795048a01746ab82a11b1e35d47b38d790452214c2aa82610f421cc43ca824500be01743cf872d0f721e9c18385a90b5616b412b85bb1b1a360c60f8c1b06da0adc15a82fb05f21394259880f0e8a1d6c424812d018a19742f98296860f35d42d48d950aaa3d9c6bc822910a60c1c12f8261060602bc7ee8d8e860f360c6c6836f1aea16a46ca85ab0b5a15547b38d790452214c60f8c1b0f3e1e8439687310f721e5417d82f9048a139402f84b310221d0443b8d63065a0c0c1838d990dfa363c384837316c9155e08b81dd01be352a196cd8306de3d9c6bc822910a6097c3cf872d0f8a0cba005cfbb0aae002c6c58d7510a6360c6c682d905b6356c6cb836f1fbe1e7c39687a70f8a20ec42882b51fce3eec2a785a91b2a0cb46ab811b1a961cd42fc8d92865b3d9c6bc88531b0602c41508d4b1b1e07741964fbb9b0636340058d8b06de3d9c4298fdf0f3e1cb43e282d91ab63f946ba8fbb1af13f9e7ef879f0e5a1f146c18d8d0016362c1b782d91ab63f947b38d751af2214c2aa8fbb9f76355c0588fe29fbf3f940538f671aea35e4114885304ba098418185550bb6363c7dd8fde9fcb002c6c580a71ece35e411488531b061e4c3ca872d0e621f1442887a104c215442ac85d51b260b6416d8d8d1ab6365c1b78fe30e6b3f9c34a400b814e3d9c6bc822910a6002c3ca87310f420c1412e400b814e002c7b38fe480173d9c6ba8d790452214c2aa855704c21e843d187310e6a1e543da800b04893f966ba8d790452091a395c72b00213d9e6c18d8d06de3f943d38f6710a6360c05a80bb1a96355c7f7c11b05693d9e3e28ff50f4e08f47f788531b060adc15a8f67022e0a7c06f8d570236352a7facfef045a1794137885305fe0cba7f9c1d706393fc611382c09fdf360c6c6836f051a214c7f7829f1ece35d415b8fdb18393fbe6c18d8d06de0a2c6a588531aae046c15a8fe50f4d1cbe39780109fdb0dac1974feb8e5a1e4c3b24fe990b61f22429c2711b0608b414082730506352c6bc8d93016a179413782ff10a6365c16f82db1ab6362c0a98d7504560afc3d987310f2a3072429c2711b060a0c6c982731af20a046a58d8d10a63f9639687931aea30761138247048a16a402e8d95053e355a429cd8306de307405a85e5082e36442c48383045a012c13782ff10a630843dc87df081e3f941cb8d5b090e1b6428b815902f2066c17c485380020014003803d1ab60b7c16c8d971b161a0416287b30e621e541228d749073214c43688389fcf122420b8d909fcb0e0c2c48489072d215e274849a8f63102c28b477390d61ec2196c36b06060cb23a1c7430ee51cee39d88568b4b174c2d285f50aba20ec435882e9fc7352c0ee833080d301a42684855908a21527f0c86d0f513f7e6ca8fdd8542355a421c73f108520de43587928f2f1cd43cb45e38aba1cfc41b45e18bc2178c28b427584e209d46c14fdb8f2621ac3d34fd98af200b435b8fd783320bca13ac27504be352c2ea82911b2509d6055827504b93f563ca886d0f413f4e38487289fa30e1c02985a107511d9611382468e771cec3b24fcf90d61e7a7e6c7951f9721b43d9400b80160b0a7e4c4bd05e53f1e200841c9f8b13c41f84fc38ea61f8e42d87e29f83216c3c64fbf8bde030413748318e6a20c42ae4fbd89ce151a7ddc22900ba09227dcc75b1f6f21cc3be4fb58b5e17427d9c257049e16542e84fb190ca3ebe42787f49f5b149c27684710a8d3eae01080130b3a0ea27d4c52708fe139c2684fa78a4e11441fe843087b70f8c1ed84d09f4b33fc67e84d09f4717a43224fa18dc61b842bc4f9f9eea080c1f9c1d300590fb61f984b907d91c1e38387288bd317a42f385169f3b13c40de4f9b89e206fa7ccc8231f2f21bc4034f9583a6030a404c51d091a077c40488630ef13e4e28d81df0a6a3e463bb886f10453e3e20184369f1b05d40de44ab896212ac37d4f8b8a520ed41fe844f08613e2636c8263063d3e1e1da84349f0b0ed4293845708613e0e36f87109f03149c23185449eff1b643794f7d87fa10627bdc29f063d3de63be88730ed13dde29281cf0da207a418dc6fb03831e14415887a8373070425e81b886330c6c28a83189eeb06440e882029ee716442e84f718c0618542bc4f6f9ede2b241928ab89edf0c9c1958b509edb181430b85789ed707540fe4f698a3e134c28c85369ecf36546c9864d1b053d9628f844d09be14ea7b1c4df0a6502de05980b70a2d) (ReplayFast.packedGroup 6 0x42d636983652169441e34d869f0c55152629387210a914416363885d10e321cc29188710df543de29385488c6f14ac31b90f6a00714ac8015103864e2d2a3dac85b0f69440630786f4a1ff146c36881cb06763fee7fd90fd894a128c18d4085840a062c2968101029a07ec042809103a20fca830c527041a418287dc6b50a5618741b08714a02f197421285f3202d43e626e86d106763fea810c52d076a116c810505989d641623f3c52d06c61f9a87bc3650e21429e36885230a5a1bec37c83330c46429c1004f878a5a3e1a87ac3bd21e703640164f8782263e1a246c479091943c629684ef04121522877c52d0666040410050ed8a4e15242a28475043143ae28e81691b2d35d62928d748efb14941b887d50fae21cc431877d10c2079c874c4b10d8d439e3538b64a1cb0eb41eb50e390c6212a870c22d05c5437e0278178a1bb111c2208b5921b73e2c5ad47398022207c39c449786ae125a866c6d92199436628d81c52077149481d50d7858e0d4c17550598d42416286ac17f0351434e0ec84010a2d43461a98e84a19f03140a450cd86b642d2865c2c705c520ee295883aa19311e40b1848ea18f1a8c862c18f09a1430e0828f84a1671b1c31190b310c91d7e3ee875e8ffb21cc3fe50c18b5e191285fc6d90c5d42f602080de835b0d5431741a5835a12940d250bb841a27ba83ac72120e9307e2938209183d42d629590b4a1731194210501d88fe407242cc47f10b142de02680dea16b1c5c31b8710a1671984426c84f1099355e30786ec892f0b1c6ab439f873e125a42bc47f0d42215a858c355215f065c0ea852d1ed640fc101506989b241a282cc47f20b142b602282e8a157188c33050a98c1e1bca853c11316b5429636890a386760c6e291831aa1434204362509f8d1a1bba84ec163034d426e16382eaa13305dc0b8802ca12f14b40cb81d50405425603c90938b820f5a848c72306ed423e1fe8516a11b17041e842ed8be61bca175c2eb099e0bb2845d0490d810c6e18d81e6a0df1ad48375089831e13ac0dd506f8a561c6c837449b88fe1a8424d4fe18a5a3f82843c0fd029920ee1ab883a9aeb079c6ba8370a10b18dc29586b50da61c5280ac0e12029420e293872720c142067cb885ea0ff1c8c1bf507d837e06ec0218c1a8f8721bc3e1507b8c7641da83ccff510b9203e439880f096541de35786b30af141d6293846f09da15123edc7dd0fb541ce43c8801909e2002838c60f08da1072837c6d30e1d41b603c81aaa0d71a84377506982d206a2833c3fd085d419626e851b0a6d418e311865ca0c311d42a54f7b9ef6408a82fc7250a914176296835d1ed5416e38c8548a0b305d424d505789c241562e086c6a0a70b1c172453389b6111c299505182063e2a827c4830a2d413603c8246a09702dc0165049895a0f5a823c4690a8920ce3df855d108a20ca822c33306ed410e25781a69ffb01e40d343458a5a0d1260dc52d0692306c0308200983714b41a48ffd183607440164345868a3daa820c1051f153f7628d8fdca07f0404111503d8a2a1bca81dcfdd02fe20b40f387878fba1e1a81cc46b0a8d40de28a86eea06b146c26f8fdd035240ce412876d90c61db26cac8731b2940c636c86ee9ab7356c438502f8a5a0d647b5502d8a5a307e1ac8c1ea05714ac1a881fd0a2a1c3a7ffcfff0ef940a626f851f039e40440f350278dba1b6c2bc502589061b6c34550238a561b7c1ae8714a043040c218501f88fe126a80ec399092d406e22a83fd08354066742836f1cf1405e1fa841ea02b03140a2501388fe125a414c82b105140467bc81a8a01f05fc7dd500d87721342805c52b06ca1c3a804c61d0cc1401e31d8578a00b18ec31f8578a00718dc3865001858e0c62317c2c7063918ae315862f0af13fee2918ffa9fff21cc4104d958a4636527fec52d0692065c0fe4ffb8a6e20844398d958efa21c46ca4ff983a603d40fd4d9789b211e46cb4ff790423fd643988709fd30b1c1774fe78232077a7f2c60f0de13f7e2968fde9fc720847b44fe186aa3f7e0cb8f6a9fbb137c29b4fbd876a0fc27ddc525066a073c0f34f998a3a3d9e23c84d3091e36667cc8f689b2f123c0d48807900e21bc3b54d9583ce12c437d4d91900e21bc3bf4d8f8b5e1c326c5c18f03751e1641587848eef21bc3bb4d79905220ac4334d758efa356e43987d49aaf063c35a82ee983f062c7b54c1d8a4e3ef260dc1d303f908de01f823690b30e6424c485385ee13940d547938f2621ac3a3483b8dbe1f9e35a870e8bef161c2fb47d184ce15e23e2c8670ee320ac3b8479f816a037a196c33f0fd21f4c3e842479aea1f14119878910d61e7c3c9800b1ade089460e8247048a35e42aa832c8f8b360c005827f1add1e862f280b5051e09ba3c6c2b51fc21e2a3a2c0bf0a2d1c267f4878c8a9f176c3e24233801635bc11282328493017411287090492153c2aa82350e8a1f12384c2250f261e54435886d0f121e8411a85510f8908ce11a82330b0e1c246c947cb908a1f2a3e2c0af04c11ece2e985f88ea3103428b47459f9e1e223a0c81f0fcd1cfe41b87888e6b103c28b4731876e0fc2396c5b10af116ae32485aa8b4b19242d2470b877200b2384c00b1ade00fc01b8d91082e352a2d6c2250b1608d22d5c5d30be9155e27484d086db089411943078e7e)) (q (ReplayFast.packedGroup 6 0x249c3d784af033a34645a481cb103603140a48e4901f603d268cc52d03aa1b6484b851701c2040c1fa842716b51ebe1d08ec516ba293c5588b5f1f1a20943b687f91042147c5b184e50352058c42b8b591a323d0c38b8b650d4e1b1c1e3880e860f1a5415d83070f5d0e867628b5d149e2ac45af8f8d1042147c10e8b6309ca248c4938b6122da068c0d086a107422d642e08f5702ee45cc394913b1a6a45d67b3880e9eaf395480f849f1c9a1ca425d85930ba21b4c1b185af0e290e863508b631246249c274839f2026407c1d091730e523d5c35f8f510b92445c3775173832e0d8c35a8fd7103a03d607a9098a2db3e34412876d0ff2139479d81a909621b14363868d0b8240745ac4f3b89ca058c867885716b13b165278ab116be3e34412876d10463e5c410851b0a3e01b45b184e5022e11e40b4848d091e0e3401a868f22da191c76281a10d76203c1e18b590b9e0fb2762ca4f02d241a40be8e491e160aec3d58fc10f6a0db41158ec505b23cea8b6cb63149e2d7c7c688231f2e146c0b484e5091e1a442468035071a11e441288210a3e01b45b0916d22de068435d880f22e3016c1e1807d0e921f841ca516f8eda1fe427290e920d145b62dd85c107da2d628b5d09b1691201e40381a6a2bf457c360486b8ed21dac7db877710d545a62dd8256a19f1fe48679157071a459e346849ea2cb17ac137514583561db48a251638d6a4586369870ea2bf12b41e851578b821b228a2c825058544f67db90f990420b0a867d1130ff217041e884ad0d8d41962128b5aa06b139416150178da61c327cfd13d0e193e4e16c82f09f1b146c8ab4f778202425a7b3c3ab075a2d6c0818c1b87fa10c2439c5f3083921be39587b890db0ccc175486b83ca077c07090ce90c7101c28b48618e5e1d2242dc3b507d1213e02180470931211e03284d0908b0e641f6483d832600b241ac521202d20be29091449057065c60d481f8a3e40d240ec52d1f3d202623c88089037147c7c94819839e43e240bc5191ecd16ae19d8f76846f163411b453b8a3e4192162c57b0b5509162758f8c83d314940f44227844e0912161c51f0a7508ae11582c2858308ac16042bf84560b12130c22b057d08a6114826084bb08a412e425f8452097a1cac38307290e4e1c18392872f0e0c1cb4235844a08d2213c521084d123e23c848e891711e424545398a3e14e237dc5230df507b629281ec83cb14940f241eb8a4a07aa37ec5230df91be629186f88e03148c380442d8a4210b2215c521085510962908424885314842144239844a08e23fdc82b0ff50ece42d83b28e67216c39947bd90b61ef2397c86d0e5d1f8643687e08f8f21b43e3478b90da1e2a40ac86d10791d76427875c8ecf218c3b347f990c621823f6c86f0fd91cf6437873c8fa721cc3fc415790e6055a3b1c7d30ec5204e3e988468fd31f4c3f44761903e1d820c3c81f030d1d6640f87588e9b207c3a647bf908a1efa2aec86b0ab91cae435872a8eab21ac3aa455d905e1572408c8350ab9141640e85048ff7206c28247f9902e14123f6c8190a0912ce40984b28fd720542594767902212ca1fdc7f907f51d8e3fd83fa87671fac1d947618fda0eca0c3c767030d055e3b081568e7b1d8c0ab40118e7a004239bc73700211cce3998010a2bb1a9c8adc6d12147073c85151598b4e092e113824a8a67147c29941e78a4a079a8abc4df0a6b147c29a501d89d2407237fc5230dfd363e2958d8ea073149c81c50618e4241827c3c4591f0d420e10b9082a0b714ac82d505f8a4e417a2a7c2290a9d3e0e2958f829f1f14a47c743a9870e0ea2345c4830d15058624281608a97149c2a545478a4e151a2a2c5270a89127e23f849e893311fc24c449d88fe1272218c52908611536293854c84df08bc13744338a5210ca217c529085d10d62948434886f14a421b47158a561c52386c52b0e191c4629587109adf002c6b742018a5a08020fdc52d03f53dae2968f6a83fb14b40fe41ff8a5a07fa387c52b0e1d1c4e2958712a25713b4895509786aa425a8aac34b20dd409635790248f4308bc3d04fbf845e3efa7c0c4ed1f013dd62968f74a2a743745b05151820a3e9a8a7c197229b0d7c101c52d0405452e29580e101d62d6c1b083b50c8610dc2888714a2930ccc8905147876e13428a2c1e50a02109a86ec44121ba04145ad4f6389be147c0d590331ec5450e1fe841ca05305fc81451418dd6108289fc46707d543be36886fb032e43ba1cfc47f0d3a0e7a6c7c6b31b1d44f634e86990c5544ee3538b6522731b4c3f351378bfa41da89ac6090d3e1bd27fcc52d1ff144ce1c683eaa263031420e512f8912343a896c5bb07d144ae29384630a8d438e062841aa1771fc43b581a7095e05fc1eb8b0b089642ea3f9d0e30fe5411e2939046a253187432e506789aa0f5c1d584ad075a1be45ad861d08a6419a7eec51f1fb91fd642784ad0fea0f5a893c0f501f600b229bc51f0a6d1f160d587c50d8d44961fe912388a21062844c17521114486292817f03cd447e52c816916f5447621d90e4a237111c3305119864e2d4a6adcd5b06e1445e36b86d50af1445622a8418a227218c3f95111864e2d42887c3271499443681981a4a2131824884510b8e2e1f763698fe48ef71f743bd51098bfa15e27c3c6391f0d400e38b86d32005) (q (ReplayFast.packedGroup 6 0xe865278d01041a2c2c0bf80f508722d847a48b5b07fa41545ac84e316c617041d0806d027204f40498fa7083a106c25c83ab0b320e341ea83a90fee34d43a181a6874303d421c8d0116c641545ac8f4916b60ff41068b0b156207142938a4f1246249c1d08b5d08fe139c69a85450e322d9435383c506762d2436c81050a2e3e9c0a480b303ae43d21e2c4e302fe14940f3831b0f0213ec3b68767078a069a82acf4916b60ff48618d009e932d8407a843d1e922d6281ad01d073245027a4c0a116c60e846afcb5d0f5f1a8480e43a1949e1394680820d161605fc55880f5087214743d781690742069a68cc105029934066808b5f01ea10e45278d5f16b210ec5ad83fd1e922ac468c860f083a04d47a14f5782fe07140f24d198a36137c0a680e102062c2c0bf8d189e9303d45af8d5f16b210ec5ad83fd1a0210e410e81031e8718e42194d5f9a022d7c07a8439149e02842e783ed071a0e645ae851909be3da44118f971eae1232698c51b1a3314dc0e288211f6e0792680cb5f22a603d23fdcff70a6d0aee24681679f2e208c29b40f582ce11ac07a419d8ff621ea07ac0f5149e2d7c26f8b63206a208441287fd1fea1db40ce8d01034e01b415d4d0182f612bc258817f16163f845a48d1916ca0d8c35a820103fa0384081851516b6340438a4d198a3e43ba15dc19d149e2d7c0b38b63206a209c42688250eda444c4118f9710423fd43fe8fb709be147c07a81a703522ac428d8d1916163f845a481cb103603147a18b5d0d42119c15d8b591c7211b435f8f4916c106765b18167149e06740368b5f206a209488990551561067e1d69092833b03d45278d31033e06746af4d31949e2ac45b18b5f02ce40d4412911320aa068c6985015832200b27b1c513086d34660e281e5202a206a680c61d0855325626f82c282cf03d40b38c1d16ba3d8c7188c951ac6024c0bc819302b60bc425d9038992b293c68c81a101ea059c60e8b5d1ec62d8c558851d192a136423c8fad0a962d6438c87af16ca2c2c3538fe1169243bc43a88771f2e324e3b383c30919059e0b38d0116ba293c5af84df01ea38c45b18ab11f1a20844128fb71fea1db415d8b0b02fe45ac1d7c06d034d0aee0bb851f1246249c7f0917316922d9435390ee82cf34045ae8a4f16be137c28f8d1901ea058c0d1819f1ac602845ac8b6315623e340b38821104a444c1d787ab05762d842e083d9071a1a8424f42bb822e191c15d8e7a875f324c7e0879706da397c1268e991cd21af48ac83af101d3b1616481609a03293c68c8b631ec62d7c28c84df0a6a208c4128f9722261db476281a7095e34028b5c1c5103607940a3c0c501c2051a899c3fd085d3d8e5278f5782d22ac279dc501084d346607a8e888fd706440b040f5949e2d8c2728ab101ea3d8c68c820d08e211d422f8b0b16b22d845ad81c502fe17041d683d70fd61fba68cca4f16c634647b180f502822ac42728b5f043a3e344108823104a209c3fe8f9722261db44269055034e3d5c257851b091e1afc1eb8f3aa0ab13940b1816916ba1a8469a849f09d20e345ac83d307b20eb42e08b5b08c22d827b1c0f508d63d8a7b3c6a120253d8e5278b631a3206840d180f502822ac42728b5f043a147c28d8f8d1042208c41288270ffa3e5c889884d1e863d5e5ae846708da2d643508b6316c217047a4c923124e11545ad83ad07a20e3424f883502ee45cc3118b649e8b17cc37a4f4388f2123424786bb0ece0f0c79dc46716b1346607a846b1a3134d60b1849a9a3303d45588a4f16c613945af8f8d104a1fe469884b108ce2d6482a8d189a633e34412876d09ca41a40d48b5d1e7634662368b60908b1ce440840f59562293c5b184e501ea21141068b0b038a05fc23d91210f021db40d3816302d22d7463ac4e70935211607a8ab1149e2d8c2728923124e2d7c10e851b1f1a208441188250ffa3fd47cb91130eda21140cb8c75034e12bc2588d0116ba11fc68c8b49048e04e40438093103a0ccc1b18b650da21bea680c48f0d7e0f5c5ac80a1048d31d65278b6316be2ac47c688252226087407a84e502c605a45ae86a1203e127c274838d16b23d9c1e9486b859200b2422ca4f15623e34412876d2226146c07a8b6309ca3d8c0d284af02c605a45ae86a1093e36341c680a107a62d6207acab1149e2d8c27280f5041a2c2c29281c502fe1ebc5ae84e70a8a1c8438c8b6116ca1a9c23d912106361e043c284fb0ece21ec1d586ff0c3a188c5ad810508691d8630f876110211fae7db847b03cd1ebe527817f038a149403684e508f214740b483a120d21ebc5ac847b22421dfc3c38f97091a123c1e186bb0fd511ee199847b16ca20ee38c91628f5f11e4527817f0a4a139427685450e322d94353847b22421dfc3c08f970ece12341d5913288f70ccc19d916a8743071443543078e3220ea07ac06d1562293c5b184e5022e248c4938b5f043a147c7c68821104a444c7628b5d0742191c07a81a10d421ebc0bb917316ca1a9c4228b591a6a12e42498307078e0f0c1d68f451e922d6c334810308690c1e4078c7508f634046988589060d34d65ac9013071a3d9c63ac80f07a21afc69848458b9e21123d7ca4f0342068c41084e518ea215c7298b590d7645d207acec516ba11fc5278ab116be3e3441087fd043a01b45b184e51246) (ReplayFast.packedGroup 6 0x107420c80b122ff0e7406f514d96c62ac452781690a36137c07a89ef1f1a208c4128f9722261db4247848d229a2d6403c91a5034945365278ab1071a3e34412876d0466173c8a681a50d7e119474c514d8b9e01b423283eca2631c5c8bf4ca39562293c0b48b5f0a36137c07a89ef1246249c5b0844d1f1a208c4128f970ff2444c3b6848f0d1a328c28a86ef0de62d8c394918f1ee244c435a85c9076e18fc2dc4ca3949e2ac407a89ef16be2d842268f8d104a1db488987f916c6328c898cb591c2701e48a64ca3949e2ac407a89ef16be2d842268f8d0a3605a426f88231f2e123c34688211f6e08cc6518e13097a46a4585817f038a44c40f24ca396be2d845b18a4f156203d44f7844d1f1a20847fa823316ca1ca43538ca519463a7c2278b5b1ca6218c3764e13949e2ac407a89ef16be2d842268f8d104a1db40b484df0466384c0d3817b02fe2c2c8d4c36303f9384e5af8b61149e137c55881690a3603d44f7844d1f1a208c7cb848d071a20843fe806d23522c2c36983d51c260fba8d4cf8d10423edc26f817f038a079408c881a90b703d44f784390892110c5ac8b5b0b9e0e6442d51a78666079a8d2c6bf0f95468e28886f2a343293c2728b62a33f03ac2d550a1a142123a8a8cb5900f245428cec61d0df1466619d9120a3131a34247516b877e3ea28b3c42520e61be28a5c17f01d6069c89dc76d22d944c635a914aa193065c861c35f03f942ee1d680eb0fe245b2403c807091d410e19986fa8fe3444c1eb47cb87b20f5c24490428e6f1f2c39b423381ea08cc3f88469044542b6271868d093e0e341ec916707a5418e25781aaa017144420f47ad8d6a0d8c38a40e9825a04cc07480e5056e1ce43d64dfb8da6402a425ce111c161afc6fd47f1846645ac29f854316c210e407a89ef149e118c2288b5916b601e427183ad16c617041eb87ef0fe2444c7db87fd1fea3e5c42590ad161644ec558906316ba1a8480984111ca61bb2831d13b02d21474247868d1ca61bb43f385f320c62d9285bc061014931de3538c76a15b05fc075882ea13f20043c1500d80ce4032803d1170a2d3d062dd85cd0b921b0488b909e9ca71b2c3698c7716c9393e34690c89c2714b449189270b9a17240cb83630d6a1c542688483200d364e2dd83d69adf12c43624c778c461be21eec0e1025908ce07a916b07ba31dc39085450976293c4f7907516b201e4323860f1c2608cc6b78047008210826b7c0f5014a0d7c7eb42339ade364c2c385fb107e3f041194e49871a1062709c0f5043136a62888d33883a34ae20c804d075131de3908545097241d45ac89ef087e2d6c30783fd1f4e107442cc419109f02c485b43dd81ea08640cb83dd0976466a1eed16b149e03d44f783dd16b201e45b184e516c217042258247043246245b286a710b2213c052806500c2425c7d38b4916b61b441d6862307ae1be47fa87ee90b3293c07a89ef07ba2d6403c916b16c613945b085c10896091c5588b5d0a3a05a485d8f97091e1a342f480a5003a007c03080df02f2384c6d4811b1c8917a602190ac87bb45ac276854501ea08648c48b6116c6149c4f78923124e17a41ee844516b60ff41da8f8b03e20424087885901360e741f5485981be00b420e841b090a1b9c3d845e990b240741cc86eb0832108420084b38092037a1eec0f515622d748ce824701362d845b284b3095e293c353819702d2147427289ef1246249c1ee85e91a56123c4058f970eba217c36085bb07d20e6c72486b709a20bc469982dd18ed39260cb91171c9205e424281d109a2145c3588e4d87fe15e2724ce530dd61a6c72785790cae0ffc89881329a57026c34686bf2332065c1cd83e51a56393426881790d621adc0e88579222e0f122f4c1a51c92346c3b5817909a23e5c01186b10d6e123406f8f7121850f7604d8ab1149e2d740b4851d16ca1a9c5b084e5097e0f741da83b716b6188c7a085e90d7e123c40287fd1fea46322f4ce4d0bd23d3a7a0ce491e8217a60bc864503a217a28ceca4f02d21394036819716ca1a9c4918927232a132c8cdc35f05e512ce52786a702d2147423c84e51246249c259919500da069c3b58f97091a123c1c6868d23330fa42e685c9222e463c2bc91979ee20ffc20c51958a3a0fac1f8838d073616ec2e4848d222e3e5c42f86c10d1a464e8c791919ee21bca8c7c6b105961a2a259c52307560ed4259876716b6200443b8623231b10948c5c4ff0df1462638c86d30a8a12ec80551878a061bea8c2c269063d460e38c91818da645fe35a83610e1d436e07080eb21b545f62738544a2f7042406f51798d4e1be28bbc3170a2d45d67cb848aa2e707541014ec5808602920c9c1931d8945b63c087ff105d45ae07a8222a2cf12bc35f81aaa2a317048a85153803a02928a8c3d907ae0e3425784ad034e1b040b19166a29b137c2e083d907ae12bc25681a72283122436050f58da243be35386faa1870e34210509381c24532845c3b508610f5629684cd075612fc1da851716b60fd421284270c4603841ea8b64a0ab100420d4f49875a109a680c00b04b120f62e0908a8fef12f410143d586ca080a1e2c3ff0a2d0e860cc883c81eb340407a84390742152c3909039097244ac5ac8b61087a45445ad43a19a0203d421c8923124e0e8430787210cfa172c2e391171fc9)))) (q (q (ReplayFast.packedGroup 6 0x111c4398b630b8214cc41188251f2e444c8a689ef1c66058c2468ab1071a05bc0b991af1616062c119806d01160f5c01683ad03a62d6c08981fa846703d45af8b5d09a614641ea8b5916c22d8c2e0914d13de38cc0b18447156214cc4118f97091a0e348d78b0b0316123c3468827109a21cc0df84bb04661ca474f8d6b08ee46c41fe91ac84671b4c37985f3046619728d7c533104e2134412911310461ddc4108ff50ffa3edc22381c5105e077c5ad80c507fa107c2f98663024a046c1eb84af1a6138ce5af8b5d07aa2d645b08b630a3214cc41291130ff21704439844709a603d40dc806d07b20f5c25686c10d1a1224719824d05d145365af8b5d07aa2d645b08b6310e603d44918927235e058c558816f02e602748a68b0b03163fe40df802d097246ce07d806aa29b134c28c853310463e5c246838d022e1ddc0e281df229a46ca8d7c87301ea469604e81b8a1cf02740df487396be0f545ac8b61088e2d7428c84d301ea14d44108823104e3fd47cb884d156221cc0b181af091e1a345b185c1236a087c87383fd234a2d9439486a7235a1be432e86cb0be61bb28d2c6430da646bc21b91a503ee130438a51af8a5a132c25f91aea1cf2d7c5ae83d516b22d84558887302c62d8c8da89ef0a32111c26985350b8203d40d98827109a20847fa87fd08ee2d6c12383ad2282188c5b290e721f546d626984470a3214d44118f97091a0e3407a8117040a2c2c0e2914d103646ce5ad80c5203546c622383cd0cc2049440d835f0226070c10151ad81ea248c493861d06be044c21b83bd02e620728a0c42b2253047c3304e5385aa1a2a439cb5f07aa2d645b0844716ba134c28c8535104a444c07a8923124e21cc03681b1013a025c045821f16c617041eb83ad1ca521ce07a8b5f16ba0f545ac8b61156221cc08b821f0316134c22385190a6a20943fc8b63037a12d48d585c1104e21344108ff522820ff48d28b650e521a9c360868d22521b2c28a86fb0666044c10151298a5a145c37681f10be644a421b51a58a5a1b4c28b81f12349450607a8b5f16ba0f545ac8b61156221cc08b821f0316134c22385190a6a20943fc8b63037a12ec25a85c1222620847fa847716b6091c1d690e707a246b45b287290d4e450472a51ad8a5a20843fe91ad0856109c30e83f5235f1c540f98516a35b209c426811f0cc208ce1af823290e703d45b18873235712e426681bc90e7170407a89ef040a2c2c22384d30a3214d4413884d229a2d6c22a83fd085e10c430e813710e619728a6c5c1038a111c26985190a6a209488988211fea1ff47db80f50336249449083ad21ce0f441eb914d0722015c076807b0e8e1d24395827502ca033440d4e5396b6044c1af881c9c731d8c008482f875a03ac4178e390962394a804c0e1023e402421b51a58c8610da8a6c3ad1c710f565af8b5d07aa45348d580f5014606e28a6c3d50b9e03d40518b5f16ba45348d291ab82c6173c07a80a30a32134c23283ed071a0aea8d2c0f52343028c7ce514d89e213340c583f108e6087a86ec801104d3d06257842687ab03d42788b5d1562028c1ea874f831e06fa1eacb5f09a62d8428c8b630a6e208c7cb80f501461d3c08b821f03163e740b1848d071a123c346817302de14b422688250ff220847fa87fd09e2248c49390dd089e2d6c87383d507de17342e491a5229a143c0e990c709a2037c20f8f410c0646828d2c50b07fe101c26886ed234341dc394514d8a2e120c8c843d59246249c1dc83f307a9439e36990e71ca5437607a80a309e2248c49383eb07da0ee41db85cd005a445c0e983d48e9f2d844f790dd01ea27bc1028b0b038a2d8c26985190a6e208c7cb80a3033645340b1848f091a206c34880390782119c1ca82470fd21d3c041514d81ea438e051818f1f39429e069802ca087063c07a4e399a6a2d9487d842a9a6b188c2158429095e328e28081e490b70eac1da8b5b0c4610aa119c61d0e2903d6119885b01ea293e390886d88d2152a07ac85b046603d44f78b6110da112c8958b5890db2d8442d8a4f01ea27bc11991a116c621b4273905b1a6a2d943538ca316b201e42e08e39034e1dbc3b88faf10ce0f64360838d0d1a404a436cb6116ba328c5ac91a11562293c0b480f513de01e442d8b630b82147471c81a70ed21dac3b78fb70eee3e5c7d7886d091a0f5c5a4838d075a072c5ad81df08a20ff48714e39949e03d44f780790466216c5b191a10b8205ec25784b102fe0f5c58587ef1fc23fd45a490a716ca357e38c9138994708cc895885b81ea27bc5af8ca316ba45346af844910b613a45ac4d5f96c6328c5ae914d15622d7c52784df01ea27bc1198f8d104220947fa91130eda46946af8b5900f2069c0d284af096205fc88583d307ae2c2c5b2838d0d7e3f843508d69169238e480980430da212ec82180a4a34b293c55880f513de2d7c7c688250eda444c4108ff51f6e2d8c6518b5d229a137c11981631a6a12ec27486a116b2127c03c838d215a0f4c6b484ad221621b40238b65169202943689043a0863f5a436ca4f156208cc7f082c7161607144369120a2a3132c21b514d99462d745278b5f09be03d44f78ab116c211347c688250ff2444c3b68b631abe45427efc35d1fbd357e6af8ca396be03d44f78ca3229a10e4224844316b22d6c3078f8b07fa) (ReplayFast.packedGroup 6 0x409e813870c96c72d8c1ca4fe9897a12ec1a08fe8a1032ae40389155156e2afc7b488211fea249408b821b0692065c840909383aa42fa840caaf21021a9c55e50818da21be430e8623156a044c1da8f63040524967db8abf145624945588aaf20cf0d0484d4fb1858e42fc17282e302b2437a7a0c1cf06761b447fd4ee18d4e1b12651c5c90b9a15e25b2c5df0af12d8e3f183fa96c320443a0839496bb17341cd83e896b717ac2bc4b5981d6328c2144b4984d60c7a585c0eb03c92ac60e7919893df0d1c1bb4925939a082c54d49239246295426f8b78924713642698a5690b71fa43c840f583a604240fd407181ea216c0ba8070924307140f340e99f621b02038c0e900e203d42778d8a90e7122c437d0810d81216e5ae847900e203d407484ef2256151c5ac843908d2114426a8b6116b614841d6905b16c62d942e086a70c4620bc3ff8877231920be889876707ae05ec84947f18ece21da3dccf4103c901c607a905900e111ee1de81111f4d01c607480f509de01c403ac721208d01c65ae8b6100e201d40b180e901ea13bc2a28439156214741048b0b042627bc7c0845116b22d6c26a80eb08f62014247868d0dde1b643698b4916ca16ac3538b6280eb01c45b08b5d01d203d42778545087211e47c0845116b22d6c26a83ad16c6170423d87ef07ae01b403a447b81ea03a41048b0b042627bc7db87fd1fea20ba03ac0f501d20824585821313de03ac29284ef0a4e06f4439817b22d901c6074871916ca2d8c3538b5d09ae150c5b080f5156214741048b0b038a084c4f784ef00e21a34375807502c606cc2478805101a3e5c3fe877b10be077c36080c50b76170420e8b5907fa436c1f88b5b088a216a03ac6eb0d1a03a45b18b5d09ae150c07a8ab10a3a082458581c5042627bc34f80752372025c1d484190842100406f407581ea03a427780a321b606f48d5817b07d607941c691750efd01c65ae80f516c21fc40d9816301d21c645b28b630d4e135c2a18ab10a3a11e41048b0b038a149410989ef03362494490892316b2112c2e0824700ea01c423d892707861ee43bf87810eee1fe43b381df0d8e060c063886f05f11ee607a819b124a24840f381e90306038c395872f0f721e5417c82271dc1249e28e81c5091a202440281191f6e07a2491c0e90e322d945b186a70a8603d455882091616084c4f784ef1246249c86d85ab16921b647bf84d7232a463c83347f181d22d8c07a821313de46dc5ac844b0b8246dc5ac80e90e322d945b186a709ae46e403680f501d22ac41048b0b038a11ec3f886d120a62d223f8c31b0df612bc3f88876a37712241ec51b981ea03a4277917aa36f03a438c8b6516c61a9c2a180f504122c2c10989ef09de248c49390db0b562d240518f7f23560b94301861507e20b3c2e48578a36b0ccc17951b18802107a7c8cf910a6d46be43388290a6d46b60758e18a2f7063c0de514d8162037a89bc6df0e29431e26583f0a12701b40df5067876e3dc2074c0e920b203d2832c6d30de5410e1da842e9efb182489b4d8d8c1e11b433e4b5f8a26107235cc59d0751059e0b3848e84670ea42cc841c81d303a40b1823316be2d7428c84d31ed2208c3bb8f97091a123c30786b88baf080c1eac107021a00b2074c23307aa2d645af80f50c1e03a421c8449087627bc5ad83fd1c66107402683a90b2616840a8c09d04a503a6119860f02a2191c1ea8b5916be2d7428c84d301ea249449085351042208c41687fd1f2e1d7c7be848b091e0e341c88e3316b60eb40dc806d0bae27bc558816501d2031420f83f51b1a109c0758b0a9efb2d7c5ae84d30a3214d4412911310423fd4119860f02a20f545ac851f01ea2494490868d16c61a443478f7f169206e40369043037612dc8858b650d4e1b4437c90670b4a1afc7464f4388a60ff47a145d7813a03d20a8c23307aa2d645af8b5d0a32134c7b488211046209441687fd0eee3e5c3af85d713de11245b181510c1e1ae4247821f0ff20e343078e3316b60eb41c88647124a248455881651b1a107c06280e9079a1b04353910b16c9363607a818b07ea144c84984268d730e345af85190d1a12247bf8b491562072c0ef80c5030f402c379415196ba2d7c26983d516b208cc7b488252226175c4f7844902a20f441d583ad16b608cc307845307fa38cc10f8431083a01348bd415196ba2d7c269851907aa2d641198f691042208c7cb88252226175c4f7844916c6122c35c86bf0d1e1a44346848d08f2183c10f8f7f169205441e983ab075a2d6c22983fd1c663634218841d008e45ea0a8cab1039607842df8ff50a3e03d40cd8925124201c41e3880f02a2442c5b286d10fa6061c37c85d9102138ce2298f7c9a030d5c38a487381ea46ac0de817b0986431c3b345d796b203d41028ab1161602745b191ab0bae10e421d8b5b07fa183c20e81370861175e5ae8f6916b221cc0e28f69104a444c3fc88210ffa3edc28c84d308f2147c49289210c1e11b468083d1071a0e441c78421083203141fa83fd10361f4c5ad848902ca109421380ed01de1b042eb80110d521a942f14d01895e0eb40f28b5b01c2306a439c0f5013a20843fe8b590b76096411e823f075216ec07a809d0c1e11b420c86771a020fd41fe861d078e4192119c3d516b22d7c5ae851909a603d4491892716c2)) (q (ReplayFast.packedGroup 6 0x293440c8a5a815b016c4928071015a0fec49182748683183c20c4275876605a428e837722020ccc1a0868d091e09d44028b1716123fd487a45bda31e15e22adc169103d0fee02d80710766001c4928923015a2e045c38f6910463e5c0b4851d091e12342c488250eda2084353847904362c5408b817f22e10f760898f8a815b249402d807122aa02b41d9c34906ed02b65c280ad16310bee8aa8b8884eb07140b4851d091e20140e1cfb702fb45241bb40ada08a436202dc923124a147423c800700e20dcc391871b14b2447c49b893917022e1c5c4851f1ed21a9c4108823104a3fd43bb8f970eda123424785890d1a1a3c7d88b53039643fc36887d303be2c5437d86f9015a17641808039041627dc02d817d03021ccc39c83fb0c4e204202dc0c9101e069c39e805b07861eea063c46d029101ce00a80a4800f01c4003806f8e4a27ba007c17f038a13640b4851d100e123c402880d1f6e1dec7f381e4801b1a347a24007924a01c4491800714aa2de428d8b7d0a6e20844128ff5222645545bf86a720ce2d3c87f86d116221be41058349032e187431189f316e6113408982030a2610dc1d583b5212a2da2003c07122aa249428e8479000e295c52d8a5d0a3e3da435388211fea419c52681cb21fe1b4451f87d30df20d240cb83f50c3a188c5298113086e132c179400780e24554492851d124605a48e7820b000e24bc4998b8313ea2e14353800f237e2d4403988750eee3e5c247868f0d221afc00684af02fa06040d0806e80e71b441a486f90c3a188c8e68b7480df01bc0e585230a3a077c71c80c90f761fbc22583d680df072c291851d091a2024402880d01921dec8e3400d82d20034368851d08f2069c039806f00f2070c3ba8805018e12320e1c5231fea203c37c86230c421d82063c6d10396147423c81df024e04943dd83950e8221043d988491fea055c18086fa801f1a9c0b4851d2142003c8df8b50801f072c3538523126624bc0b4851d0d1e1a4400681a9034a05f40c0806d00e601e400781df238e1eec402848c801f1de48b4916e801b1b440e585230a3a11e43b4876b1fea1f4c3bb86f91062077a003c071124a248c8aa91cf04160bec8df851d02d23da44118f97091e12342c4868f0b7a1afc35d8383105a1d7c412876d22261fe43bb88211fea147c0cb8071069211e43f4800d02fa06040d080c703961b4471c87d30df2001c007855b1116188c7098b62818f27b448d844d018e077c19780c90e6d031e0e18275040603241ee400d8a3a05a47b488231f2e123c2468589070620943b6877710423fd428f8479034e203c01a83c300b6003449481cb0da2077c3e986f9018e188c310861f07660fea494c77712360bac15e827503be1cf48c642758a06071c49e86210df1003601a851d111601f44f68749039638e413a81df001a03323f4c51d02d23da44118f97091e12342c48827109a20943b691130ff21ddc4fd8b57089a384c0e581df01920e543a088410f6604940d3817d03021fa23d9c6630f6619822decf69104620943b687771042147c0b48071103e06948b784b102fa060403680350b7617042de91bf071a0e0c7fa851d0fd2474c3688e390df224a431183ed089e24aa8e9c9ed123624f40ef918d865e1cde0638736927b140c0e486f90e7246323f4c38313f625045ab81cb03be1eee06383950fd2004217dc92502d2248c28e8f6910463e5c246838300e245548e7820b171627e48e9893d0a3a05a47b488231f2e123c2468589104a1db43bb88210a3e01c48df8b550396077c06482fb034e12c40be81811c710bee03c82fb072a1f843dd51d3841627e48aa8b8b127a3da4412876d10461ddc410851f02d2207c0d284b102fa060403991c7237e2d528e8c04b01bd473e492807122aa248c10d91cf16262e0c5c281c502fe1a9c852906716a1473e08b816900e2455428e84790a3e3da44108823104a1ddc7cb876d091e12343468589239e474435d917102fa06040bf88ff163238e458483411f6138e61c18ff50a3a11e40e586d103be1f4c37c8039015a38e28b8c51f034e203c01a9170a3a30e347b488250eda05a440f81a522de05fc03685bb0b822c3423383eca39f1a3458b8b8b21b23d041998fb116a9473608982aaa39702ec01651c9811e00b2418c0c70c46188430f883107f5471e7fa851d08f2072c36881df0fa61be40638e398c46187c71c51c58b1e1bd28e1c113086d470618485dd045146fe1a4909aa37b1ce4310918d8c3e2042492c071124a46341078a9b14562aec55b907515662af48aa8abf0d4e46fc8de8aaea37f136423c817f0a4a1b44558833b0f021e143b3887b07560eb43808ab50c3a117489951bd8e4e428a8c6c92500e22aec55b872322aa2afc8c68a9b23730d24848518d95723da44108fb7231946de1a39090a333114c21951958716145a8c6ca2b1562428c5575175905a1d7c09850a386860dda840c5190a6924960388925042e083c4e68a9b14562adc0bf84d90e4a2af48ba8ab30b82455455f86a721461a34360885d1f6e2ac45578fe92101428e37790310d96428c55751758e4a3e02840c4d902fe112c03c854508a242ec55a4925957228ac038908122aa248c55b8ab30a32111c29a8821104a1fe4889876d157a384c49250df869e190c38950db899e080a709c44d1c25) (q (ReplayFast.packedGroup 6 0x149c15c8117082a029c21f84490c262fd2053c5290a5a339461085db0a9e08a463180a724750afe09a923a800b00142ed8ce080070db40018234800b33841148009194e3322001c58b0b1a154c2a88003000a00ec62082290f461ed420b8c731a520b7468a8305057d310e11282710f561e9c7e08fcf046e0db411a8003006600ec2a885810b16161c341828f0452310620b8ce08d0731e469b455584ba0b1411d827105322da429585270aaa08d43c7878b0e821ea4628868306ce1ca2341c5290a4e0adc15a8653022e310c23b84110782310401f83948aab162c62686eb18a1097612e82c5047609c461e8cfb0aaa0a5466b8cb70f1220dc7e786831a1a0a84662824918b91a0e2ed82290012329c66241cd80ba329a0aac68302aa073418d4cbd80ba089a12ec25d0aab0b141388c3d051e342c2c382350f1220dc12fccc50eca089c2d4805d1a1a0a7c62e425d858a08ec1388c3d052a335c1818cb70f1220dc7e7825f04ba1554004824b198932de11284c5098e132425b8237082e3e9263ccc2518f234fc69384952455303e02e824a858b08ec1628c57181e32f414a86658b5e14a429585df0cca1912607ccb722b232cc6078c7ca2b3187419982a4996f0a542958527198219b43944ca78b52092a62bc23b04a1303e1b98cc0902b1844394479781620452162c23b186209c41478cbb195e099c60782c506de32c2162c28f197632dc657865704e20adc3d587a90f2e205462b82c51979315e14f8c57194e32d602e9158981f329c294852b181e315c65a8cbd0b5e19143348cc0996b19342d48cb4981f02d4294852d05360a7c6598cbd06d619342d482b70f561e5c125805500b2045409a8c0e996b14a4293805d246e045c08f8123181e32d41f384770ce63302922c1c50a36077a921c1bd043949062848507248142062699080a4830b1c190523f8a4e14b410f523d85b60bba91dc061022900de01b836ca47301742d3923785723f6c125523589de084c81c5233875a10ec21352318226425a917c21106e918c631883bb085d48b61fe84530c163e561d18418821304247ca522b87ca164c02383a8a453056405c802ca44f136c16145a58af61692912d01d14dd3ffe25084af0a6a3ffc0f35223832e0d241058200a1bb110431192230df2128c256853521ba1092911c87910f620044148425094214d2910c6811fe1487e47a85c111cd47b626e91ed058548764268826a3db47b4413521b87821742012c019004a037a90cc5990b3a1bd26e5cdcb1d860a146fc4ebb9d820a146fb4dcb84fe0a046e54dc39d7637c413f8dc29d770a141408ebaa42f18543785215a42a3acc1428de4a42b09ec13c8dcaa427080c10d521182f20b9a907c013003e05e2906c23f0d3e0b8a905c9ad0b82263a904c9ab131e10f44cb52078ebe20b2902c20703f9480e2288544a403085482f51ff9b6209e46d751fd816e12ca8fdc09723f3022c01651f789ce43da8fac4dd0a6d47ce21484f30a6911662e78458a3e30d441f951ef809e127a31ac4530c693e7e3788f9f0ddd19f6307867ca3db213432f51eb8b8e18cc33d51e98f0620043c0852501d60eb43b384f9084d06a627281a8a3cf13fc21251e59eda1bc28f1c263052947863698516832b3dd40ca8203103a144c1de8430832b13340ca843123bf100c01651dd886a10cc26691db8a26080a8ecc5670ba1449e04380fd02890fce8c683f29f3f1b4c7be8f9e87e7449c0ffd18d040207fc0ca83f2a3af41dc389507b81ee03f401650278126021c01646358c6a0ff433d842f0b8e172c26590268e231c3c83d8710a3ab137c29b51d3814205327a2c20b1e89176636885d8a39f144420c51c783aa07fa07fc3bd01fe10c28e2c0a107d52dce0508b72a31b07440c881fc82cf14640b3485b90b60e523f5c1d10fd545c61318296a2d3186c378514b83a2145a8a4c6110de1447e1318318a14b1b6418e50a38a221c42815c6230dfd40560ca9014a02301e40d2437b86860dea71cc71f1c713f9e276905e9e8b0d34751c101040138e687b84bb097a40aa719c5c11d45384e0e291209b77184437a4da988d6152a49cc3ad12712e1e1588e8296e7173c23983ec96d3184414c4b6396c609fc13c82851ba12d8e5b18dbd04f63ab25b1c273050236ea4fbcdf704f63bc2494c4dd125127ce3088294927b05fc8089120927301e48a5493789ea14da495c61b053124a626b84e5150d24962d985b109a1222e445843092471464247491b9516137c5fc488b854210ba418c6410865206e2c891c48e1309e413f8ef2866308d438483308bb3176429a481189ca1fe43b686c7096206a23f4c26305251f4e27690f68f7736746a981251c2911661da845907e11ece22685388ef3137440d47618146063c7cd40ad85d6016e16c824e800f01c4492800700b602b4038876116f502b65bd80ad23722c42056cb790a3645545bf8b7d1032419c5a7405b800e01c402d80ad14b21d8639391350e6f41d4234860f1b523f92237c60f1c650bee276846f0b9e0fa2056c07100b6249400391b7015909d6353817f038a4292056c4d902d2083c10b89f7162a05fc007868d0e4a40c45a982fb15621e043b681a700f23e045b6405b924a001c038805b015a29648dc82748bb321c441043fb9032293213ad15514ba28fc52b851d2146) (ReplayFast.packedGroup 6 0x1bc2612c6b52189308e2298341870e0e2c1a04c21870e0e2404f84f107d530661c3838b0c1e107a60ac23b04b106a617b81a8982308ec17147f3887a43943f9866281f303e42018430981f0d4c17945e78b5e179c2bc4c0b89de416a3dac21b06e90ad63da82b497eb01b412748158b7609423e2c4f50a0640ea3dac34700051e361d484188f171e2c139827f19551e2e657827919ad097612e827f050e342a12eccaf050632ea053c43b15a1000e001830500e2029c3c7878b195e09e41438cd704ba342a3c5c003060a01c4053878f0f1609cc1418cab04ba32ea3c5c003060a09fc038425d8f420d4c12e474d810e093a263c6330c5a15e2053c4c7014e1d343c544c780060c140388c870d0609cc1418c8319361e8417f878d05b20b7c64484c7193e0a7414d868118fe327462a8ff11f9a07323c6cc8700060c14038828319361a0c1398c830f421e3416d8353098d1e36182800300e2321c1398c830d060a0c64d90530f41131e26384c905dd1a0e6438281185916b6045806a8aa301b4099430b8e521bba182c3052482154418284c709920c2c178454f9a2609fc66044c5845e09bc2b8802c860b0d9c162923f058a153c2628367060a04dc09e82a70b5a095a262c5510992131c17882c904620c1400184c5016a0a6c13782c50ae21e3409e806b049e012c01645518aa21a0a3d4c13d043d17de19c833514d90c16162830506ce1ea42fb878b0f6a029e16c80a68f6b17dc12747a998be0dbc62e47a385360c823c7c78f187a09fc618478f850a0a046574305860a153a3c6c367247d1cfe0e791208ccb027412b4305858a03841b38305247e149c2968665247e14ac293873e8f17149c264852d096e490a39fc1490c5f19c43944305860a131c264862f05b60bc2182c367060a48fc39f874da47e149c29686648e7f052433982588d0733ec1b78d168ccb027410e462f8a0e1bca2fbc139247d16b633483048b4f099c14a458b8dde20543794581a22643922aac17f0f89154e3c888430be90db60b78192856b131c26482f284bb1424283862e8007000c062825d04bf08ec149425d84ba0d9c001827104ca097c11d82b505360a741b68caf18ba33142aa8d0c856b0ad467d436d86da154a15ac5290a5a32cc01b878b0f523fbc15a8c61022e049408a806118310db61b3829b053a0dcc1b6455386ea31f414d829d006e315463f855319390db66a08c6b19a607347ed8fee84bf0ccc132825d0006031411d829906ea097c294852d049e04e491d42dd8dd60b8a12fc2510cca0aaa12ec36d0aa20db411d8003018a09c414982dd053a0a6c12e858106de32bc12f873f006d16066588c5f198e155601b85538e7e073216ec23b0006031416e8d248aa30dac1b48cf886db000c062823b06da48fc08b827105ba344c660878d006d153e690836f1a250db611d8003018a329416ec52b0a4e2da439442c5990e0dbc646425d9a1a0dbc68f40af8a323d02053c4c709920bc2004c059194d0016057822880070b1411d827100060014019836d0f1220dc16e80090532312c33280a71889002611d82c504ba000c002827100660db43c488370f161ea416e828f016a0022182c52b0a4e1ca2004c52b0a4e0c1415a82b906ce191c00487291a810c16294852d022e047c0958305022a0a7c02a822719a10c16295852718d2318c00482b706ce31ac335872885bb01b414a82dd0cca094a16eccd100b2089a002c00304ba0b1411d8005052a0a4c13882dd19de309c13882bf18d2092466842bf8a5214b415f42dd8a5214b433282dd19d2308c18282bf18c90c16332824919990b762c082350f161ea416e8c15060a302c1248c10860b0c1432d8415048d0c1615b836b0542306216ec5290a5a105416e82bf81620afa16ec581046a1e2c3d482dd060a0ada16ec581046a1e2c3d482dd05720c1632d8ce518c60924665400580060b141388005051e312c3328c450b0208d43c48837014f30d42d3824b00ba0a7c614400580060974162823b04e20a64182878b0f5209c4002811705720c143c488370012309c09e8c9c800b09c42948527000a0adc32383050f1220dc0048c271a7a195c32c8d3b1a5e0f9c23b40098c8e14a429585eb0c8a0a7c2d185af0012195c6338c0f199d00266668c0f18c900161b58271060a0dbc3c48cc71a2e20dc14d829d197a31a2001c2c504ba1554621827100060a3c0028009014e0adc2a7836f198d029e32680a71849153e2a7873f0609002608b800905721934612454f8b521d92182c225046e0db411a85ad007616042c3868285bb0dbc68e812318bd002608b813f00120ae2053c5290a4e191c3268651001211dc1f38d36800b0a3c6218271000a002415b82b9023e04ac631836b0536348a004c6530c9a34b2002c27100660db43c888430f1e1d343a080b5051e310c00283c1006609c4294852d01b6104c00482b900fa193402a8057014d002601985290a4e14b408f8009043e086c1b3819b056e01fc3268055014f04546334009993632442c38394800b09c429485270a5a036c23b8647056e0d9c10f8c9b0ba617da001c2c504ba155411d8271052a000c3c4878f106e3f3c3a08417000a163401f80a7072a0f2c20a8ce50bb608a40048ca71995029e1388005007e16346218271072a0b74329841501b6029a16ec2710a52))))) (q (q (q (ReplayFast.packedGroup 6 0x58c03692b519ca4ae2939c46724e54ae642b86d305ee05fc95c855b25770cac5a752b9a4a2119c3218ac508823a2295bc6a10de54ad6369895f1596256c2ad9251176616f631d863f0d420e7c2de52b38f8a11cc88592831a1a0c94193806d24e62afa941c7c505ee137456781c50a7620844128fb70eda4a0a956d2ad25574aac86b8b9ea55b4ab486b92b194c20c9c51852ada1ae0bdc0bf92ad1ed2156c4108fb71f762b0a956c7c5255a0c941938ab315c22ba435086d3255f186c37952ad8f8a0bdc0bf8b9d1586252c4a48ba50d42207c3698163093e463c92883a320094aae1938ae29aaf1c5c3698d56a5530cac528528382fe4a0a953c0ff00bd4a962788cbaa54703847d34c939a2e44843b488050f02324c0d352a1809205e294fc0a119c9200e401878703c94a761948070a53701b48725299887a43928f1c23b23c54a5e22a8c1aa52b034414952938d1a12725cdcb9b088e10ec5d54b9b973611045d0529190ee1fe4360528fa0f60512946c09302893336030802c926f24dc877426183ae33320aac26102aa0b02945c0f7028908ce119841a9d0b0d847425289812e05cc0dc528788d630722aec55d10a146168c2802c8feb1fd40f4528588da1082941c1e5035603847de528187fa115420e527f82c6204293ec23b145549ee1a9911e86af0d5c84d5279a00a4942935c6b506c20bca3e2c4dd06721a9c0bf8d190f8a2084935831aa4ef12fc28b527585ee24f2939c0db029d49c62288546a4df13bc2a3526d87fe09ac2f8526b89ee14da6b7c4a51add49a63219250a4cf0ce41a98e949c4b37e46c481191c49451e35b9146a4cb14a41da84830d621342931c6b5226f0d5c89b480b89c2202a930c69f0d3615e2439c4d710e5457e2dd868d0d81202e245880b1f2e3ebc42f915ea4830ccc920525f858e304292ec6a70b55496e273901e8e170e2438551498e42452292cc3c70ecd495e42e9056a4ab1c846dd52538476094414a82671945494635a83610e29455e17b84e50d4e0ce48ab4e39876a38e27dcc6390ced1fd67dc812e8aab15543b7c7f50edd1c762dd8c568c5718ac38e870ca49f173c33b524d8d6a405a925c0a12493163c2e8524784761d32921c6f3231e3db287bc2f7177a1a9c87b5241858e447a69ec6d30e2e34f4801523f8d3e1a6c802523786a60aaa68bcfb71fea345a905c69d0c121bca902d15d17cd480605083f0a3bf477c5c983391779477e19a833b17cd47265ed8335176147162b2856b0ba146a649285d0a30f174412850a189ae4282333c6670e19458635386d1067644128acc2bd04b60c228abc6c510ba3edc7fa9187224143de11d8ce521ee0942891c23d05d143de03685bb0aa9431605082569ad3068c6b450b384760ba2849c6b70d623db2845c3a109a141e62f2826ea07708b41178292a0331c6c7bc4ff1a0f2415a7f7c23b0531318625e8c609c6b03ac2134d659d1a38d40d18d649f9305fc58544b7896e145a5f7c4d709c22fba7e0c3b907e13ef6036814c9d673bcc13f8eb29f4b0ef421b4f798da61bc27a6c8150d813c0e3538d22886b18e421a4efb81760aaa71cccb3086a37ee088802c9bef144c2184d7584820a62300c6010af1356e25d8fc899c3338477f4d41867643d269fc34706e934f67be86f09a770794070843681f30ed407c4d37845a0b82697c09b1a5b08f41274d2984d609a47ec4d27847e0ba2692c4bb097a303a691c17f22b5348627684571f79344e6898e769a333edc7fa8d189a3f073c19a8d7490e31a9c19c83711aea1f5428188709a3b13b422b83b507d20fc402391c89a330ce468bd0ef0a06448268ac3371ab63232689cf0b0a863c42686c33502fe1cfc7bc88529a173edc7fa81e90a0643ba67dc4e505ee1b1a2aac4e50aa933e611d8ce507ce0942677c71922c133a675e82791ddd339611d824e99c33bd435f8f0299a70e2424084d099a314ac23f86d3016d034606880d7005933361668ccc999f37dc2448da6999b06240b04ccb831a01aa664c0fd0d91331e2308d18998b08c41784cc1831e31840df46c9877201aa041c8eb11da00b2040c6a721650006040800101051b0e36184a30d9132ee0c790e6996f0d8435a818f05e532ce0858f8e99630d648e34cafa1ee12ec6fd4cab820a329e22d908a994b13b422b8546993f065c1af82009237117c2a384b9097a10c428981fa8e6f1c8439b476389b6455a39ec929123511f623e873c82af11f40ab4385870a1d8a201c18b24090426201810886ab065c8d4423786aa424a112c225046d0d160c58344993b139c24c4c9b89de4802648c20f1c710e7e274839e991b1b4419b90ee99131b648354c87859e4092641c62323ce1bf263fc43508660ef48ef4c7d8a66111c413884d0cc50d1610383448aaf11fc2ab4c7988760eb42124c73899a12f42e7866b07e131ae0ea852d0db2145a634c6d121b9319e80c8c6586d20dac73b4c639df609cc7914c6189760bc262fc3870716448a62ec4e7202531561c5838908be04142184c51870e0e2427684712389313649689430c4624ea610c467184130d60518c3498973d34790864d1e9d311628a86f0917f232c2e088be9887482c4d54c4188e6308261ac387071213c41f746fb86761bec618c4b103cd30b600d802701be30a6236834086230c4428b4c278db2) (ReplayFast.packedGroup 6 0x457486b8b9283db2fac87f8b94835748145c940a78d1a3b8203bc155145e05fc27280771f5a36a4235903915a21c6460e84b915ba2b5423c85f70d4e14940e7833b0da243bc43b887b0ece1e141d681ed25462b4a03bc155145e01dc3ca8adc80ef055456b80a715b228bc27286d300ee2b547b48821104a3edc88981ab0b820cb435a8ad9088e0f0439f83330e2a190c31f8ad325363eca0d5cfb715a2119c0d5832d86ae2b020d5c17f039e079407091d280ef1b4c37b815515b213940bf88e311c2121c31a8ad10b82111c4098821104a209c7db87fd222621343be81ab05fe17cc51b861d0fe2115456983ad18f243941e8850100ee16140f3832d072d1fc656c8ad10b823a642d78f731efd1df647088e30c6a2b443698ac1039e079c0f2833301c20a8c92886430c762b4c872806d028a334406d826e8c6b119c050901d07321a641f685c9232e328a053c155145e05fc053877d15b9029e9548ad708da238c47087170c6a363474f8ad30b9e029a3cac17f0efb45742fbd0d7158106ae0d5865c8b4b0384155455397c245745c842b9979e45745c6424988762f520d5c61d146d055666082b903560bdc1b485530d4e0c9c195836f21ae22c445a8a4d248e08ec73c8e5d19ca399404985a51c2a092402e8e6b044e09943ca802d1f960b240aa8e748b4b0a6c09a82928aa70ae43f881ab05ee0c9c195836f14da2974163823b18223a0c37580db05310f1e07085f683570ae40d584e1038a1fc42a98c650b4a1704193877d078e3464353905710ba21947db8ff5257e3ebc0f386ff01c212bc32983d700da11ac0a64d19a1ae29b21e3c1c509c20f1c49e816302d231d486b8bb68b4b319495485a5064e434453445a5838a13841e3893d02c605a463a8bfe8aa71fc42a986470e52331a2a9c2b90b4a0bdc2a98e8a8bef187491b455385721fc42d282f70bee435c2a942358b0e08d22a9c32705ee146c0e28a6d14d23fec367832b06de2934308823b1cfe39742c38553046917de86b85f68b4b1fc415c81ab0b4a34647368e8b864e435c5334e6d838a13841e38327127a2ef40b1816917f61a848294d19a1ae477a2d2c1c509c214ec19388211f6e3fd468c90d921d2079c19584b121ae29b45348a4d115e22cc87786ff0c221b342d28e8c9a330c9c19c8d19248229b268cc33921ae2f0423692829a0301b412b4cc79d060dbc74842b999820ae25bbc729257128de35a8d00914f16bc7d942b9a1ae0ae21e3c17f09c2149435383391a32496442e876909fa140c1e386c685731fc415c81ab09c22ddc17b8a391152229c5168a3d0b82457464686a7095e21dc43d85ab0ff2444c41480e10d821a344098a37064a28ac93e924705d20b8c16480d1028a01b404983d702f210e460e4b778fe20ae40d584e116ee28e42e092c496ef05fc5bb8cc7159e0c946868abf1b6b01b46724cc78d4e346492b4b77959645745824b01888e138486749378e3236a2409c44705851fc61b08c668573330415c82f7221606ac51e87f121ae28b23f8c6a7114e22a49548a3709c23d0464685ab0a3221ec0708a3510521a8423682c3029a052c21d808701a628cc84c83fd203e12e421847a790ba24dc43342b999820ae22dfcf93049d0f1e42990ef078e1fc215cd0d703562c042df8647022e39dc7338765106e1e9c15c8283050209cc7468db50f4239b23cec8130f392c0688592a9035613849628e911d1619cc5808e8903561f1421d8acf1a1a0c940368cc719ca2dda88dc5c1223545861c88844a1d320844128fb70ff243a40f34b019602458456444f58d4e441436384f5235d44163539104a5970cd419c8acea503036c30d9280a5930c9c534525985ee05fc27085250d4e346419c831b10ba1da489084fb0d8e214c92c8780a58b28f48b08a2ca5830d4c633528b82de09823ecc4dd0fb13346668928a8fb31f543ec89379fea20a449b52b184620bd20d5c1ab1983027402dd1a500b63302954c72108ea152a0d5c1ab25823eb49588a3124f64aa2958cfad25614b0686b92c0a4f70b1c93d52c386b6416c25d8ceea5830bdc272817f03563eb496092c3258a0714193893d174a058c0b49157173a4b1e346925aa58b2b0c8ae8ae8a587460c0d552c1866a0ce48c18ba4a55b058c82951c982d6211287bc6991ca53a161958a568357435c0d545bd865624d20d5c1ab255a16f45338327146d16f62de8e8521ee3dba742c17f22ba0c9c58045bd85ee3a140bf833523be255c4aa8ac90da649442de81c52392147483490eb02d21dac3468777231e077c8028f6f018a090c30b82988357435c0d552bf9f6e342c0f481c514794ae61b78e82a4830ce49208a3d1f770cac52e41ab83564ab495c88211fea3eec2fb92bf14da342c05080e108ce053295fc327191a28f27ddd2b910423edc36992bf1f7605ec93552bf916a22c495ec36124a2028431d82eb04ae0b2c65152b98a763da43d78a348b7b1b4c2de9250a56b02240cc8cc89d2b0d4c74a836b1d054ace3218aeaa4f308c4117831883574ab486b81aaa4e749a45d350298d3249e20d5c2f702fe06ac19a8d0d064a0c9c7dd902900da3edc0b1882110ae3da49398ab683571f1417b817f09ba4acc412876d21aa058c42b81ab159e156c5db52b38a763da43d78ac683574acc17b817f09ba20943b690d50356)) (q (ReplayFast.packedGroup 6 0x108e25384230fd947ce35a8714885310ac21484ad2315246e081891a900718e46fd470188861aa441091f3100510b60f581e9095e12c42808503085a41cc38052438316082410052418c463a02912c169127932ee1088cba9a1b0cd40e784dd1a1a448468f8fb7025643e2415c207031e3e6c04c882aa40b146c29b51e982c6068c85644ab867212aa69dc17b099a34ea17ac11105e943f60e786d121fa0b0a255cff51f6e12aa354c7fd1f6e21ba250c7830d522004250842a900714e416184f3100546be19c8f3b888613de79d882109ed44f689e873e8d93023c3644cc981423322657c719195d246e106891a9247134c4914ca189a632825f7c4dd17dd20be270882e8f97138c3e55141888a4502804c1212011454621f91e8900f13644034713a2a21c4a8cec4ad0e0117c61ff85f0a13f0eac256919d086d1bee0e78ff51f6e1b4437d4e358672188c61844f781d6110c8d782c309ee13cc25081e9213e38d23d1c7a30639200e2528802a3e713dc29c480381d6200c214484581d6110c8d785390666208438a8fb70ffa18744224d95867236528e9c4431e7512ae0f481eb0a0612aa8dac449244d46be22185391e7620828ccc6730cda10828cbc3b707d14656320843698633edc7fa86fd0dfe140c61851898c3a37ea8c2c3bb196540ce81981a6a28b0e2c1c3841e9b4336840928e20a20f12fc218455d8aba1a4a641c6ff095a320a7d2c26901850bd61fe8fa484930bd41248bca85eb111c17a50e990521e148ea84f72241434667e8516a19f167420c4f3b8ffa3edc07581eb03d212bc79d47a789ba1e9a85cc6d324a248fc31f924281f3116c07c4d2986a641ec12782eb04ae0a8c16a85951a51423e11d82e0a09f0bdc470504ba3261a6c2bc869f2325410e24091949a3f05fc17b8d1ea0731a8c1794fcb8b42438c1d44fbd889a0b0a74cce99141611345e54f91883e10841fe84768ccf19c43334f4d831e0bc2755c08b22f53a66224844714253a3630790b89d17183c23284189a6f08c469b4e75811a3e726fdc1051aaf115469ac3fd08651256210841d092a468a0d4c17f0351328628c848a99270ff493b843698cb0ff48cc4b5996b20baa3dcc529211d126622180eb0ffa3edc28184ff0f710e961d2849896b31a3416d8f4c946f112403c9144926f03ac69a48a784ae229c15548e189ba17044098447104a49fc86748bb809e093a45bc10b1bf52116422844316b121be075886e907b01e441e486f96b22116257842a8fe3190c3cac3fd089e410a3bec35b0e211c3e2bc8fa1209d0d2e35a834b0e251c3607587b88d531e0c7db8801104247ca352c39b0831092622382488aa7170463e45258a363e4492243918da649421c7c86f091d0bd62208bc483db130c0c6904a80b701dc04e805b00ed06ae02f9184828f188c5694077828e07b403b415586a60bd20a3c14702aa01dc7d68a6f255229dc2e0838f14f61a9c0d58a7309ae297c19d86d121de21dc8899039097211ac2d580e11f4e29c421e8fbd21c901de0aa8147071e29ec03b879514e90e3e49b8155028e0e3c1ab8a5e871f01dc0aa8147035629cc26b851d14ea14dc41287f90da622e445e86b5065a29dc2a98a6f0b820e3c25886c10d1a0ca4379861b00e10e3e53a84470b82135c28e853710423edc35a8827109a209488988230eee1ff423c88b71176071429281e703ca0ccc38a861d0c86197453885f3075a03b40778c79101e0f441fa83f70d521a941c6838f0722107c42280c502ca49122a9c14702aa1df2196c6d30e2e355c883870c8357051c03b8155250e29d40d58a7b1cea43fc52f41ab8d4248946ab8a770b8222dc45d8a75088e06ac270851b0a6e209488987f910461ddc4108fb7090e07140f381e91ffe12c40c2818307ae0f44360838d006a162424f839702c61f7c92280a90e5506ae36986a10d6a22e445e8333146d051e0a381ab03db349481c41ab82aa01dc0a38fad1b521c642358c1d0fe240e425e84bb02fe154c660807102d214740e281ed236a06aa0f6c3291731051e387817f02aa051c19641ab8d4e11e4272817f0a4a324a0a3d0d700ee3f744118f970a36051c0d5870f09ca05fc0aa855318ca07b20a3c70f02fe055419680771fba435c0a342b982d2123a0a3c8250eda06ac387807709ca05fc0aa8553057205a423381a700da051a0d5c70f02fe0554350901d1cea0ae40d581ed82aa01dc38781c502fe3f744108fb703ca0384412876d09ca1494745872903da32847558e91088e1aec74f880f08aa0eb44704e8b998201c42368341029a052c03680870126034c0d3816306520b944a2886a9ceb1a846448f7f0c1e1ca2632c16923111c3e632807702aa1ad4660807106ae33443698fdd21b2209c199884d0e2a1c3c30e87171b1a39b62e084470cba0a0c3304d8d86522e5268cc43d084933461948b929983186c06d8fee98cb055403b8c651982119c36980a119a2051c7ee897d12f64af20a3c1690a3a05fc0e2882110463edc3bb81e5028e077a668c97912ee4af2660c6d309ca2f244b9896f178e146c7ee90d902d2208c1998f97091e1ad43468a37946e1c52632c1550f5e1a844b789730da6494451bc63f23251fc60bf87f091c32f648ae8b8e8fe3435c15c4795a1fe435c52f477d8da622e445e92bc8bef058c0ef432d97ce) (q (ReplayFast.packedGroup 6 0x3f8e2a18f1299071a9c17b8ff12219302e289841896df065c9354b6da65e3f8a5b3c18b040a40ba527c445149d10a67fa87fd0c461114641437b88521d841bd4b0da5ca27b2528d2e516a5293e19c842c93e304040fd442996de2dc45288b6d149e01c4559837b09de48d42a389f1087211445b38327169640b458681c5067203ac21481e896df302c1bd4a5186f613bc2a44a4f99360dea216c623085203ac216437ba2560dec5278b6c86f744ac528837b00e23f9c4f882b322a22c349618b7126022dba961d12b14a24544586837b00e23f9c4f882b316de347c9618b4aa2a332bc1bd807122563f9c4f88a5116e22dbc15982f71a2a3f845a54fe7a2560dec5b7805b161a3f9c5595103822632c27f3d12b06f601c497f910286f73f9c5288ab30e4a2dbc8aa837b25062dc45a58275161913f68a8876709fa2c2a89dc21906ce001a7fec4e31ff91cee075843f075a05fc89d873aa177138c03c90baa69b2c5458b85c11619489617b9224a29712148a5534b81b217529a4c6d50ddd439e10890e6a48b1a84922534783ca20842528534a68b119c20e5225838a13649125343804e00ac0ed904286f30d9c003820f06f11536109854c9f3f1b4c7cf53418a2e1b4c7d14d618346358299fc27d267d214641b8850a67f0a0c735533d84f60a1472d533b878202922aac17f09ca0bdc2e0844b00f2155439d53398426016a99bc20d26551f5e03c82f7089617041b887d722261db499ad2cf0e754cce1ea881ca66308347f04c0f831e303a997c339186110a63c3887d0f062004075862308514cb617b8d14a3df014c8f7435586aa14543d6532b8202327a994c223043e062c8b95327a02a1342992c3ad087e10aa991c6d10df94bc69789080a643110c95f531f8daa463a8c5d18b18f14c7628d80cb055a4c12613c61b184d4c6e0b4848ca633087403b5317867243620c0c0570302069a98ac17f038a0ce418d531384160dd28bbc31522ed4c4628e82b8a3bb1a8462e50a3822618748ee4713a1461c4a987c51d02d2077a986c07921593d2621f8f48a0bf083c82f50ada15a058c0d281a70d7e4b32985c18b06b245ca984c09703794c1e199922ea60b481c29c5303813a06f2980c17f05ee21c297fc10119614be626583eaa5e7144c233839d01b2106a0bec1c502f9061e30d8186a5db0ff47c583b5083604d41f552eb83164bca948c23105d5491e0ea86df06ba0c7a886c6a70dfd3d1e1b281130e2a144428a8437099a080a612d10d0a6d0de651f8a9b1d922c4c7ee8c2510423fd41bc871b162e2c647a3906716113d1e51f8a9b1fba20847fa86d121de21b6199837486f341ac36586d316322c5c4368378984b2a6c6128b1906ce001c58b86a7147e139423f86a11d922c4c10d851b0a6e20847fa8f470e460dcc58a82b5248e1bcc8338b090da21be430e8623161e041415487459f7e17943a2826ea48f1a9c36586f90c3a188c5878fc3820a0aaa7a3c6a10dde1b2c82290ee9d931a84392917d18ba104437a4c2586ce001c510c71b0da641aa50fc16324b50c8e118822f0645228e15688a2943b36cc08c8d5c819f3f0c0674a1b8a56309250cc22f054d07b60c481ec941f028c9234a0383a607ea4f3c6a7252235024ebc4450d51270e104854c913b227476585851d9122762c685871e8d18ae36992770de244d434d8f7d0c551cfe3538d78869f435c501889d14421b4497c8a0f069e286c4eb820f042a279c4e1833b0e7e1e1c43e92ea93af4be469f8a0e913f1c941bf489da5f24bb2436c33321dd1c9e393886c869f227c44e8a2125f20d3c507489fa5f2283c44e906f1441227644e8a1d25f246dc507489da5f2283c501889f113a28644eb90ff25fa279a50cd2f9141e280c1a383750da2287c4eb92f9141e0d1c4e1852f1fba086c4108ff522f2187431191cd14314bf60cb8347040e100c10092d125f712ec17952f583aa4bd297cc9d7064e435c50143c5878a15e297bc68d24ed4bd61ac8f88a5e70824277924325a207f2978d2a910411fee26e87fb19194bbe0c6808d1f3543f687e86fb10414bb68aa8a0ea1b741dc80b50cfa1b61c5239bc4690c1e1c8437886f50e6e144486752eba1de287a974c0d501ba00b2973c197207f07f481f820296c30e0c5b052e5864e4a72971c417093d17562c983a8800b1754002454d89de1532970c61308413a9e7538e830c9a3aa296fc0df016607ea96ec11d1b654b6e340822aa3e7065c8f98515040541b623884ed0a891cee271906c8d2b07440fd416d8226088c64f415382a61224340816d0e761a527afc6510cae3d7a96cc15903b54b5e31192a8a5ab08b412752d38422027c0dc4fad841a3eb2903d207025d0d461a8906e9af313742e085331af21b02968c1bf0376018402192289e733cbc35f8f389b8b3714797864f1e51371632986511ea101f60c58f448063015c018811900f936f66e28dbca59f129425783d69df73bec1374f7b83aa1b7c7bd52cd89c612bc0d083d6a58f1a8488052c58bda09ba95fd2bd1fee323295ec4dd05854aa63fe8ff508514a8e27282f70d894a6e0b192c6a5070d241bc40cd815203326e2c27f050e0a146f94dbd9b8a0a0c1448dbc9b8b3af41408dc4a4ef1b4c38c86eea4af131c33a52478316081c7cd470d8ffa3edc38652458da61bb2253c36700b5) (ReplayFast.packedGroup 6 0x1e46cd4679929e188c29e820d205e480a29ecc8d10f2213440088772226188c35385212086480c1d6843d0b8219e47ae8f4f1a72220c29e8543105d410e19b8c832405153603b9043064e11a417f854d0a4e4b822a6c47511f223f4646887b0f0a418439088d30a9a2ac445452e1a0c24b0e3699342a50f08346d44469870e006c1c5802708d1410e03b904324070c9c47351f3a16a23f28bfc32700ed410e03b8327057201dc8bf843b05fe23e495f88fd0a561b4c82151e786ca040415451bd88da036c970517f918201da1a0c481071213ac50d40778682226403b88bd246a25f48bf890d233b0814995517f91c643fc65b898a80ef0d0444c80771852261288ec20d250d01de32383411132262488e83c1238a01dc17f8571004e04041af82a318ae09ba03bc90d00ee3c0c4c54077921a066c03b819b22a2460c4be51518a5e087288ec98903360d0444c897318a244745b793191219447615c864718a225f422085710ad6262c32287290c46119c7aa50bb86c647ca1a0c34121764474369871921760bfc29591418fce4d0a89dc52b0da61c648789342a23b0d0485d911d196e22f288ec98912fa137415c8341130a1114471851b0a6a20847db90bb133a2dbc48650bb85722614222898913161b44311917910f620a485d92bd12f942ee15c8989130a262c31186d122f221dc88988791002213433c8973022e0e1c00d838b004e118c6a2c41b0832186c06f4679888a13842e083ad1a890d0615c910b1312262c35386d111c642ec4be844309ba146c29a8329104220940388ff522261be430e8613068219e433a85bb19ca11940368faf12e50d061a0867318ad42ee390911c88d311a420c90bb0835447608b911c85f70e1c1c482faa23b0e1c00d838b004e411c7c0846909ce08cc20c90bb8c26037a821d0b52685265e07586d1088a265a4cec1cf1f91266e1a68402933301e46ac49978f0e21f43c188010c460cec8ce842a932b30b460c498d864e22a24bac3371259253e19388fc925b1b4431186fc9223403c7db8821064e3da447848e9864e23b2460c32711e1226e36c88c085730ae44ba88e911360c9c4a7489b913623a2460c52d03aa410a44dc2b912ea0cac93d892c8573435c4a7899b070e42ec4cb84dd223a230447481cb0a3645544ce8f4123ea244441181970eee3e5c8db8f451332226c194892d131a265498782b9018a1a340c3498d889a47d4412876d222613741c386a1202613a44c6930d0e7d447685d8997129e45544ce88e921fe244488cc34921db081c1ba50bb993623044a7899b11d24554392899d04ea0dec4884fe784164caa669c52d032e334a7d7c4db22393de690385349e7b0cd45e04ec982fe42ea300c60d0c0138e635a87289a8b45048724c4d823635125a6c6d121de3fdc8fa4b0d8c463aa2528c4410c464bc248ec20d195d23562e0910490cf0bdc43244578e42115a33ec7191ef1115e87684bb200502060409183157e24741b390d725ca2d5a1bdc20f25050de683d82a6810301bc0408a511579020648e837901020dec46a832721ae2c247f38b4a86fb0eb421e862323ce45e21bcc08111aa115c1af933706fa19f41bc8071064e08dc4f6437d85ee01c4392820f06f919f633e80710e4a083c748467d81020dec46a8867046e19f2376c68d0dd919f619386a71696219488c867d087e2d343b8c1131e8519f65a587710b7611a433e477180f21dc467d486791aa0204193837b0d4e1c8411b8b4b16a6219603c85c10896415c3b8c86510ce3ebc3b8933481030dec46a84e508ae2acc5869337139a0de403882f7189a1c8455d85c108960acc68a8081155e48c455a4c4d91aa115c586837900e20bdc1af8237155e0cdc79e437983c21c941bc4b0d953623543538c4c923b01bc038437b91aa247422b84ed07820dec83a8abb1c722734586905f046e01c455782f70566345271cc6a7266e2a6c626cd2311b124761e0837b0d4e235448e9337042e01c419390d701422c2412b83390b76345c42e8cfa923b34841e0837b09da115c2938b0d032e0d7c11b846320be01c4193891f123a0bcc26084cb0d6e2d747b891170af20ffc28b8419083a074c8bf4b0d84323b2489d48d588ae28ac03792e521ae293222bc45719362354528d0d725ca2d5222bcc9b11aa115c86b8a51124f13bc03a4457993601c45868c4d11aa0c9c52786a70672435c5a6891f123a249c87183b502de115c690c69b263d249e82c8c9b21ae2d3c28e84d7123a247c03882b30c8e045c0c784ef0a4e2d2c22585c108a2151c690917b048e058c0b9816f124e0e3c1c6868d263e0ff41198419229a3dc463f85b71f4d34860d98e451e4248ac78b8d03091224947b98f2688af13bc87180a308ae0fac6908051194618f471c48d5961a313455e88d511b3435c55748d58d4e235446c8c9b00e213bc37d915d0b561fbc42480e101c603ac82c8ab5156e480c3908abb056645447c58ab2a2a306140c184af094a112c2e083d113ce4b3c33080350b121a3c8de4c4d989a236c46b8ff11535313637b8c9b00e23134886c32721ae2c22626c18f21e208241af872106f61d8464f929105e6044c97586b70ae224fc8e2893b189a1914817c5c11d413fc61af92ea961b48d464d89cd21ae2c321bcc37925053f9e0e292588abb4c4498d85890ab9)))) (q (q (ReplayFast.packedGroup 6 0x320a4cac23700ee0ae42128947132a265e65b896a932b237c29d88250ff2137435389950d8e16ec1958c57123d26564c7868d11be14ec413884d0d7e0d7c4cb891f135226544af49a988820abc85549978476319c4c9c2e9132306cc672498f91be14ec26e88250ff241644a988211fea1a9c3fe8f990d82058c2dd90e312960df44af8c1918ae30b249fc4891cb124ee267903e9233110c98e491780ee435c4844915865649ec04048bf8c8a22fa216c44508592446195808091834cfc73f48a5922a3962440c21d18cd1ab604f8f9c8cf3489c99788208abb20b43af812c8ab74ca4658454d82d2237a29ec6232315128686c817f06d2156a214c1690c463962212c07721ae258a13ac51b038a110c07584a10d524d1a03bc2b90ae215ac03b82750a9a26c433c891906a226dc32286d10c4623044d684410a7a229421288cb040e23e474e851b08ee14e4278882119a63fd435186f8884b11041a889b70c461b44440838109be3d9441088230ffa3fd495484291f2e1be40708333095a1ab43558197084a23e410184f307ee0ca428a855d127e269c35092ae8a7b0ae413a854d136223044d6844100ee19e448c8351136e188c29e88cb09be0b0c41092a901c2488a460c2b904ea15344d880770cf224641a889b70c4615c42b5864519361c9482f820f09da47144c883870036008474b8ea1079a359c6d480a48cf309d447c807704ea19e44d690ff22aa26da33cc0270056078417f81db00ee09d42a689b10572006c1c584810ad6149c64d894f118a232c4d38179268226dc0b48623156238dc4cb821711490dee19d81e884eb01dc15c854d04ea0dec47a84410cf21de641092bc8cf33fd43b3915511f90dee15c807704ea137400d802b0a360dec22085351042208c7fa8f970ece1de446083290cf205e448893110d1a455485989428cf309d403b851b05720bfc2a684dd06f6110429a88211fea1d9c4129113121e471433c8993122717046808fae922345544d4477980ee455415c854d04ea0dec28d84dd088214d44108ff50ece2094889832912861de48e289930b823ebc0368c148ef30ae413a837b0a361374220853510423fd43b383291286072c30d9145018a1de4461c16321c5228627883870712028c1f546798a5619e23b3c6d118ed0dee13a80770a9a1d9c1bd9119122d20d61a683748ecf153403b827506f6245c0e5852f11923f744118777032e3d14194893b11920e1c1c5861b0832451423b80c5121e4c3c4d2437ba1fe45544da42758ece01dc64d854d106a23d403b82ff11921c9446289b504ea0dec48b4835857201dc41a854d193622842b8856b118619144a789a90e4a1a9c3118d231d52083c48948c380ee0bfc46248a1929e230a41ac8350a9a01dc15c8911114124562a18e509223006c243802b106a05e42a6807705fe0ae42b8856b0e4a23143228f81117f47144888169119e22fc82149119cae39642e08623132523162938c912585228639288a9003600847c091c511ce487c21e8f5108d6366c4444835993601da3b3c07722aa23c43b385710a9a26ac03b82b9070e15ac32289af0da2188c63b887910f620044268785114247146219209131e3d3c1d6832908ee20d406d893491433084450844510de283c48a476791e2072c2b8854d135601dc15c83870ad6231427291550c8a26bc36886a70c4631dc43a88770eee3e5c3b3890f13424c443468329126a061c062930e8ecf444c3fc84e5057214848e28c432412263c69c90e50d8e0eb40d0876691834554467467986a24b0a2a6d1b700ed14f603b8473868e48ba182ceeb04fe3aba03bc53d060a01dc15c854d11822fbc23984e9064e14bc00d802b004e008445480830a3224443fd91f311a511ce297832711520bdc23986b519a608744698d0d00b62222239c4dd070e0e2447e8679066e13d4239912c918312041c484f11882286c4608bef864e41d447848c1864e19e6444932111f9153629e830500ee0ae424083890cf20c9c47a84410a9a22a42788a1b257e23f22a6c2b900ee14f433c832711ea110426e82c3257e208447e8fb7201e153233cc077060a19e462888c0931b08140c58ea28cf314f41828077057219e419388f111ea2224159898d11520bdc68f8d1511a6357c47e498d888a0acc17f913b11fa0cdc2148623109219842dd8c348cf30c1403b8679064e23b4487c4e911d30e1c7b346798a7a01dc28c832711121fec47e86d30d6a0ae428c88450a9b2dbc469453d8cf201da182c0770cf20c1482c80770a9a14f418288c1121e263417b88e124050c1603b88e900ee480c29e80770a9a19e45f782b922fe450428c843b0a6a2084413884d060a351447a8ff5191a0ae421d82ff070e0e2c2e091e1083e10640a0932aa3c315c401385f30c3631f432e826f055e18748f389429a8b0e1c00d838b004e11dc6a2430580ee14f433c82b9228210ec5f7853510423fd464682ff07161204015802711fa076c18291e0a28314f44784ea386ca3a8a821c6231eb9320e1028ea28a7b14f429382ff0da61c648a0494f870e477229ec54d00ee14f4487c32711e914f603b853d0cf30c9c47c453d8ae215342b58645238a01dc15c8679129e0cdc311853d121e0c9c4738c831151243e1099339205e243a33cc0770a9a15c42b58645238a19e415c4d9b814a) (ReplayFast.packedGroup 6 0x20f6270883c90b74a447ec485789ca49d2420c445126d0e3e26b838e9027014c7e547ff8a52324a3eec0db16d11d0626d88128e4f137c86a4713810e421a381c6b121ed055635b81548d9b1be483993248cf3424c17945bd808245322d2c741108217e22b8c58d10b608920fec52d0a2e130c0fe454d847a13de697918688d3107423b839d083d10a608082aa884b0adc7ed8764878f41742679022870f190c7a3438186ca190c08987131e8e1c0c867434b89963d8a17dc0db0c2611b48de867724560522064c51d019205ac0ef42b992221b648a442758a961514277821883874cbc1e384aa80ef435c03b417d819604ba052cfe911d101de2128077038625ac0be80a5057215c42b587250e46255c4af864509ba110431182c310424aa41a385a48387029438d817d814a11a40f0842500ee251c0be82750a4e4ce445a88df26861b2c0e186a7262909d602d81e112ae454465b8c290e5105f603b8947014a11a415c889102fa255c22184f70e020ce430e839112d505f6448894702fa070e38c896a82fb293c390895e814b01dc46f807702fa255c0528469084a070c2348077014a05f44ab81e1084a0ae40138021022a2244393821901d613bc8238f8112be252c8e285c11c4d070e4a39339116a0714628894b24b2460c4b5417d80ee02944a3846903c2109415c817d00b6454446f853b1042070c4af8e35132d070e46f853b10423edc4129113038a137443f83811882252c1d6843b013a1f744b58257067219e482c8d9509561b34367898f0c4e16ec490895301de03b434883d1030645820bec0a508d214bc0f0821f0e4d029623481e1084a01dc15c8027004202944ab817d022a224446f844309ba146c13a85350c3a20848e98333055505f603b80a512ae05f423482b905f6084446f88b5038a0d2c4a5843b1f1a070c41042fb82fa01dc17d894b06970e1c5b942fb82fa01dc0528957057210ec2368e9e814b05f4841817d05f611a40f080770572009c01081151936252c44880eb0036008445a80a5133105f623481e1084a01dc15c80270042257c1a581630852252c8e284e1087a17040be85bd022a224407589390a9a386a2dec2170b7905f6212807712be10a44a585c1057210f427091c508d2255c7a8847711be48142de882104223edc0be442980ee237c7c0846900ee10944ab84dd240a20847db842902fb05f445a442980ee255c23482b9114210a423387268853257c22082111122411427b434b80ee257c23481e1084a0ae4214895709ba110446f920510423edc3fe87ff114a215c610889104ea24dc30e834b12d5215e42b895311be22d410d816908ce3952452c42500ee10a44ab84dd12be237c902882522260ae44a591c512251ffe03b895f0ae20ae42b5915512d6191458645bd8b7a257a393c46903c201dc15c80270042045444880eb1c3d10a603b842911bd16f64a591c51c65153610a88b48853009c015846903c2076c03b8387193a254c293895f05720e2c240856b193623149a088b5085225aa234c42500ee0ae400d8571005615ac48b854d0b7a24fc4ab88df1abe253c4a98179114a11a44a3820f0fa61c9c45f895e88d322942de8077127e22d446f854d12ae253c4a98169003600ac0bc89171c7608342348425127e01dc15c89170b7a15344ab8d5f12d61a9c45a88df129e254c0b4851d05ee428434688a5003600ac0bc83870ae215ac4af86450c461ffa452c5bd00ee24fc45a88df0a9a255c4a7895302d2006c01581790572245c6af896b0ae215ac390895f0c8a188c71b820d114a1114448493f846e245a3ffcf61127e3d2a2dec9170ffe307c2a689170ffe0d144be88f125ea16f23ffc9170a9a01dc4ab84ef0412416c27782090a920ae403b896b12be188c2b8856b0c8a1094104895f2256252c8e2902e8aaf1ffc43b837c8a9b245c2ab91190572153403b91bf116a252c21d88df1f1a2094889801b00423f9c44880a504ae01e42dd8fae8c5f0b6416d849e8a9b46fc21280770c5e15320b3c16902cd153645a854d121e254a2a6c4dd0a9a059a317c077116a243c4a9854d00ee254c7b482b9003600ac0bc862f08861104448895f041641fa317c827109a20847fa807706a225ac3468425057215c42b5862f0a2a1bcc37785f30e46257c32286230cba1afc725462f869201dc1a8896b0a5a109415c838b0902145c3658c772122257a2abc917084a137403b82b9070e0e2411b8947132a22d417b89ab135e01b44d88537104a155c346862f12a613a41f7849d0b7649fa317c23700ee251c45a82b9084a26ac2ab868d09ba0bdc4d88537104a1db44d7806d070e237c834916f02f616ec1f6926b0a5e0d7c81f85150de618bc3774557884a137403b82f7136214dc41287f90a5a0e249518d6f0d46065c2ab895321d6237a4d8c51b11bd26be46f82f709ba0e1c28d853b184a20940b181690ff21db44a9885309d24a4c6b749ab9296251c45a89af0b760bdc46f843b244e20943fc8387135601b41e689b125461a8c353896b032e0d8c12c923d1e7d26c646f851b087622d491388231f2e13744d583cd2636254c03683870d1a404c24f84bb097a16fa4d7c2f70876489c41287f909ba1b1c3538b6f12d526ae21d9227104a1db43fc911305ee137442981a51ade05a48568952932b265448b49a98316)) (q (ReplayFast.packedGroup 6 0xdd44c9cb590476264a692cf87174d0216236808491773494175809d05a634a445d917a9aa7034c20081d901ee3e926a2c23d1a3d34e615893049a5703746ba4d1f812e093a680c6d906a60b1c0aa831904d6412a679c60f08da41c49a5841899d311949274ce78a5e339c563906715f242c451a8ad50a5e087455287c500b62bec1a792630c3a1c049594ce799ce33a486b8bb519e22e4429d88250ff20bdc4a9895109be14bc1af92e70a2a33cc85c92ba99e72ed45db8ee10d1a42a41854cf1972214ec4108fb70a5e0874590931702fe071402d8bb7069e1b4c585927299db11049544ceb8c0e099c14b4ce999ce137c8aa8ce9032e0d2411b895112a62edc7ee8821104a3fd43fc8bb50d4e46dc5d98b5905e61adc8c986cb0a2a31dc1018113174d33a68aa84df0a5e419c5db8b2102fe3f7486c8d311042209419980e11fea1fe45da86a7056a2d6415582a306ea187401d821b22f2330436587450de5339e5328ce714e6295693d832b14a9339e8338a6499c7034c8794cdf899a45ca27dc413053113e627d84f89273066c1b389391a1a016c1a744f989f2459a496c33b1259337623090270299336e1fe80fe996b32d413f8eba996b3b041408dc8860b0c1413c8cb499b308448d24cd79b4e35240d18de899ab3ce47884cd38db20c82230c38b08c1333e6f6827b1dd1310e6668c431de5333613982811bc9330e26382a4996b0c141398eb8995332a413c827f1cd532a672e82731cb51c26759870904e63b0a217c389071610bc03b4c93992632a413982831d6132a675e827d1d59324e13f828719d132461668ff2990702d43d092c50de1320605a826e934f269c9304c6f898e19d2230c38908c201da263c63900ee131a62fc019005205e469b4c5b976a2b344898a6a98ab244c6c88e1293ef27dc14082731bc5310e13d8df8987b14443189116987330e461e827b19ad30e613982811871310623f851688c311842184c37816a131261ac3d503fd30b6080928c98534cfc7384c25808216f496f4c23822601da610c15f03b51e7e1278c21027a01043cf4c21849e0a8c09e85bc9833057c39a4c158046005c06f4c1384164b625f7c12b023e36825b9c63f0d6644da5b2c44d22ea3d92586c44d240e3d9251bc51522d1024610880910371286e0c68e74941f1b640d547578c363e42397c3fd222903ce079872f0ead26c68fd81b88b4b20943fc88231f2e136c65083cd0d8115762ae90808b0b16142d289b0936f192c3298e7e936b265417144e3832e0d7c2eb43d389c6444c3b6906307a526c62c28039072926be4d781230256354a4d7cd5d02423852494ce7b1ac604946db479380f61e4c00442d185a21a2a39ec73d1252134c26c8a908dbb14447ca46db8db61b7480291d69357111c8f488e090a308bc152483fa28e15e23dec5930b22404a3cec21125491e6683682188ecb065c08082028d2f11441fe8d2b228517ee10991a48b1b001c1ba45838a1611fc7e883df08390de61178483090217942cd8578844f1efc3cc403b8982130c14e82f2805f00bc654879d007633540178ca9044e33ac1418764844f163466a8cdb06de089c23f841719be00ec63784c3096a33c44d584890b1229cc34b81bc807731bc0178ca9044e012c66a822d0a1a120423f8485098612d41b38cdb00760b6c67889ab0b06337c24485890bf60a4434b81bd14aa1bbc54587230d7e2a2467382b105420de41a74697844e00bc654822d132e093462d8ce719861afc65a88510d2d17ee0178ca900760b6c28686f28b0700bc65482db19e2089c66a8417082633ac67182830b0619642fd883f0f7a0be24d5ccdb044e14344d58cdf082e1bca4d5ccf10a1a1bcc66a802f195208b411381a31826265c62d8c81027a11fc244834f02461054671403b8076130426182ee844f089c66a8c37050200bc654823b049a336c67389ab18de07744d782db19e21afc55e49af8982130c17849ab805e32a43cec4c109863e4a113c79d06ce335461b8281005e32a4287850d098612d46098125047608f44d582d919b20c844d790e7037e27b4113830119b926be23f848502f126ae6098cd519b630dc140802f1952130c25a8c6f037a26660ee81a324f91e7661b802f19523354140876599b60dbc11d8070807700ec64042a18b5e0a822c6c6eb19e500be0178cc28543120c240858f16c9089e038803b86e633ca017c02f0f1220dc01d8765044e16a402e8ced0542316a11cc043132900ce285847f046500be019802e8077130426182f2806716342c38cdf19d6105c61b8285006d00be11c802f006600ec6098c6f0f3a32024cbc041090212140588ccc8f3b11fc24281b302f11e6e23f8485254112de25a84b68c5316a40e6879d0c511d660e6879b0eb203c22fcc5f9132e0a0c1398dde932f0a042fcc5f9051209f46e845f99be609ec77745db84860b8a189c8430bf108a62ed80ab00123f54114431186260c42396c6b10e5926560ad81788efb333c6f6417d856205f2254c6df0ef9108e2548422931f0d747bd494b841647c249fc33521f913d626e84f48ae3138c51b432d90fe0cb201fc03f0ae1059e2698166927307848a849378116332a48bc4d9263509de39192c6800b09dc002491389b24c42381c6e10e0523160cc86c8917f315403b48a598be01da43fcc2300ed) (q (ReplayFast.packedGroup 6 0x2145ed419f8896155c889819e8ddb4bcc02f419f89ca01e40cf42ef8d620bba0dfc18d037d02460b980908d9b1e0c3ae812c842f085c44f46c5809226522fbc5f705d11ab628885130639160611d874d252914e628886ee88530a8c1758ce504ca0b2481343b38226327a1bfc45308de486461e40c780de031a10ac18f1a01031e04280c720ce2ec2063c0c722aa0dfc1d9923509de08541a785490a8e268c4d28bff08a22ff45f986a7233e2cfc0c5842925a2266a1d9c37f113e0dfc063820f07661cdc5448b3f02fe45745fe43b386fe4554063873717fd0dfe8aa80c7010a2fdc5fd83b30e460dfc1038211167a0d3c29c85ab0d4e2fe229cc0e101d63d0c5f843b3810a031c5fb8723010a45545fd83b30a7111662c08556818f1ab464d80c688530d3492140c7818e10a435683290101031e35680c708b228d224cc6230d9911668aa87252506116457d40c78d5a085c107834f15f2126457d871f1f022b842e0844b018e1ad486f46ad8852021457a832916f110a62148c9b010a10a469f8bf90d5a1ffc5fd46ad840e2cf48ae86fb094a21742c6c3470d1110a63ff80850852163469f4539950e14e45fc458d842e082c5438bf917f614e67818b3c885301bc2144499946a11665528f0315f110a60428d210c36268462f8429241e494c7628ce48853348430d8bfb150e2fe43538d23167a0d244d092531a42186c4d08647047642cc7f782e10d3e037406a82c904a2216c2b38f72818f28d45528ae11d922baa042c4990852031c56a808511d623b419290b9156d031e8aa8085810a031c22c8a350a722bec56a8af706be26a41a7844d257e2be229cc0c708b228d447688eb25f911660638afb010a2bdc26f8459069e11347b28821104a3fd48898af90da21d9c57583fd02263e2c84f909515c1116626f8afb0da2021457b845915aa0cdc2c686fd10f620a43a085390585163630e86231bf62baa22ccfe7018f021457b8afb154a031c196834f08e62b5449f8441064a1b12196c6fb10423ef425284a322b5031e552833b010a2bdc51a90e90df621ec410892d1eca1d04575834f20822b82042c0850d6a23ac1964085a36e2b5457d858d15f2323443d8829010a0d3c8da92bf15c2110c27880a308b22baa042c0c7154a02142c640c795f62be435391b715aa0cdc2d580e1018e0d3c79d8f4315d5031e2c691b715aa2bec57c86a70b56038449f818f11d623b44018aeb08762b8404f86ad256a031c0b9816f214d1b165759281156d16368db8ad515f60cdc2978a3509be163455281970c1e2be417b87a70d4e4afc19286c508722adc34686f30a22145420e80db0446430a2c6d1b715aa24e457c408591d623b40424429893210a42c689a713260c9c94e8cb70c362f740c5851b0a5e2f843688a7f10423fd41af872917be31dc5e881131f16080c5e385150dda1cfa53fc51b0a661ecc5e38a7f069d264e2c6849925ca126419384990852269c2c6910b17c225e44bb818b0a362f7c6b384dd0a761a9c19988250ff22c444c98b3a96ff099c2f84b3ba31a0f541004b1181ba09045b447b38a361eca53fc61b01b64a04233841d17a20fd463449a78932163497284990b1a0c9c17f89a70a561b4c9a189772171291e04e8ce4934f0c9c4cecb2f21fe2f822c6d155093210a488c858d1802137429d88250ff20ca41a38b7f0ee30dd4344c18f2072264a2c6c51b21fe2d0426e86a7169a14ec19988250ff20ca46948b10885310a45b78429093216343448fdd10423edc0e5852f043a0c9c5978bdf00b60d3c4ce8bd107fa190c69d926a885310a43448fdd10423fd424c858d0a5e269c523832717ba2f845ef86d122f231dc30e8bd11bf605b2214d10b09321634344852f134e291c7ee88211fea0c9c307835f25ce07443b8807712ee2f845ef86d10d4e1be430e842904460ca464f80711a560f52214c35f0851291e1938b2e934f3f744108fb721fe403c5f046898b1a1a2424c458d893246dc8aa8a471fba29fc19488250ff214bc546834706ce16341a39291032e137c30d82eb19ca08ec7f782f30592010414a86a30d6e05e413390b316b2269a546c3470f6929fe7ee88211fea3f9c53f8cc119cd29fe36890ff16822cfc8bc8c770c3a37ec59d4a4795122a3436890ff148e0d34545853b10423fd48bc8c770c3a473453f48c5918a20726b3cbe1169a2f7a6b1c51b14e62a343fd8a8a99cf0ca45bf47ff8c364062344c32714e514e62208ae120822baa24cc49919ce2b1c0c788eb11da340224ccce721ae12643448d6317662e440c7895312a214e41a787ff16420d7c1958b4f1a4b0bac67282c9012e022c99947ff9722146c5d987b310421bdc29781c5149e4cbc2558d9506562e9c30e80e10d962d3c3ff8729146d14e66928539233a2c8229cc51b265e0cac4108b4f0a724a042208ba68d131a246b1ccb7176d1a265d9851b08e60d3c2268539104a1fe45da84dd0d4e0d1c0c7895312a20bac17986b70d123dc45ac83750de6264c88b8b4f047e1e7c6de4d258c3a188c6fd8ba68933442c67390d712a625445db8d6309322c84042834f1a4a2ed4353851b0a7213741958b4f104a1fe41af899318cd349622484431a4a2e7224ccd630a36071419c8ffb176a14ec410932f095618740708f43174e12641a782fb2575358e8db8b909a53) (ReplayFast.packedGroup 6 0x13bc2438a4f175a1a5e30d845108f61a948a1869701ba035443585da8d57034453382fb047219fe277818b04120d7c8648c9f2522044c03b92d0847308e433f80d114c919fe4408339038a024c28e8169001e05fc709877f0f021ddc7cb876d0192245c7fe8589072a1f9442a86930cfe1aac98a423981a208e45324bdd8d1a495211cc0d102d2024c17d8487064e2444593835f17e62f741b48ce505d608e47214bdd86be05a4243858199ca0bac11c8e4081a3245417d409381260bec488832724f6281a049c2fb12220c9c04984ef042616044b0854901a1160617d88bf04c64a2c2c0409391020c9c17d891117ba0ce4243927b14d63154346809297bb49ec17d9337164d2db603b907a9103220417d8911064e49ec5e1466b88a23922255c3f508310bee193832b21ae2d545dd8bdd1ed220843358bf1164e2db4255861d01c22f7c17d91d318ca2eb217dc0e10c3a121c17d8a0697bf435c1938bdd17762fc4593851d17be3fec365832b16aa22041b3872922d119ae86b832706562d544b1896117762f747b488231f2e20847fa8881090e0d9c0cb835f17ee467433c8a0717e62fe4633866b0c3a0d7c0cb88ed06da2c442eb48ed86be23b2335c35f233a281c5f981970cd60da437f86a3233519ae7888f0f0c7219ac5d684431e152fe60cb90d71776134c19388810a3a0d9c3948bbf0dea3114226868d04063e6407081dd1ef12fde62d8b4f0d1a162e28a858a96fb2df417145db8d3e176a5ddc32b17060c9c93d8bba97e7258c4b082b30e7a2efa5f8c33706722c9a5efc1c503962c9a5eec881064e0cac5e1927b17152a16263838b238601da313c32b1499189631286270bc524664e48a85123229725e8cf711f212ede06d8186976b16dc7d14501864e28120e4c32b16ad071e1938b2881e7140428181c9038e43740794bb3864e29b25d8c18b23352e7e0b98b9e975316bc1534581813a4b542c0409384763394859809313692e9e33c903c973f09041744b9d834e049c9874b9b884210741cd8e4c96fb393c1704b7b88a244ca3f4c23b0fd12de606a80dd202a175a5aec11326152d3e1af92e696830c9c5e04b3f83aa0d6481f43a79ee20e9c20c4881996e220259ec32b21722d52545ca8b24ed054634f869b134a1812068c0d1047615942b58c510ba20542591c4bb099e4c0a590c6d3242e1bc43778603247e436a57dc69b190d2bd6062818695d705cc9844881a3062202545c69f247e18143784a898656296a543c451228529fe5938329162d299e1938b2694cb0c9c535488186ce0d845b7888094ab1a340b349a986ca26a48c68077186926a61b283870226133c10049a78da61c52302d0170c0a41da4d2c64300ee40124d0cb9b17722e6c5cf8b9b087a2ea24cfc1031aad2676081929692a711ac2a24951864e2c8a44fc3271649215e1938a668e9b0c9c58e410f864e290207ac0f5021e00b239ecc5705d6171c2e582cb0af2099c661471f8e3e1cdc2fd471f8e3e1cf43a680c706be4b9c19381d517691cf638f88570e9a031c44f873d1ac642c4532473d8e9a031c858871f05ee1d3442b889f0a7620943fc873d0bf6031c1af92e70a2a0cac1938bb7169e3b8434686110de523b60f882aa90af1d3485a85fa8e9b031c3a6885711da2a2c5fc8b41262e3002476c0c70e9a254486b88ec92a30c9c42b48ed818e29946788bb08e9b442c2fdc085018e2f741958b7b17ba0c9c93d8bb2810b031c04288c481a308ec10985fb013a1d34944816f01a123165ef875d864e0cac4768bb4860f0d6c38c8f83247e40c2042d0d701090346068928e810b02143ae8307246a2314193895112a63fc459048c5996e0d3c1938bb7149e2e9c22883fd1222339462b861b245610623ffd15f04b102163ae8307010a1ffa44fc327118a2ec23ffc99f13420c9c10a8bb08ebb1c7c18380c70eba2cbc4bc89771fe11d7606383070eba2f8438f889f0ffd1a961fe87950c7a190493285791ee21a9244fd339069e1a9c8ad86fb233e16ac3f7884917a203842288d351f1618745e385c1089644a4967485797b626743ffd0d717210d761ae855a8ebb32dc183c3070ffe1d7444f832710e22eca183c7ff0eba2a245fe889f060e2cfa3ccc7990fa50c1e0e2832717660c1c5ff915706721a3495688568ebb1ffc3ae832714aa29923aec75d0ffe227c1938915176921c697a89108ebb1d743ff8915113d1d763ff889f10e24cdc1a78d5f05ee0c9c5db86a710ca1d745ce49a38226476c7c2475d92a625441af83dd174e111423184ed032e149c6908d1b05e6451c265875c93374a7c04048718ffe227c0638871069e08648958327164215545ce487188d621c438c854509760d84677487185ee0c9c5908bb702fe21c415789939982020244fc7ff113e0c9c5d9832b24f62dea462d2f5118924e619588eda4f62df2475c327176923161958b78913f227c3ff808517f22a1c06388c517f61ca46138b7906a60abc98090af167923161ab889f810a1ffc1938bb0878f0d7492383c7053e156a3ffd0d7018e2f7c38f80c71722460c0638a7317c21a9c6918b2f266e0d3c0638a730d4e348c597819717ba25e44bb835f1a420bcc25d84c109961adc3ae8bc7033e2f440898fa68ebb3dc40cb85272256118c5ae91170af20ffc28b841903e20e74462471f818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c0ec871f02d20acc17b85808e8724444388d2106be065c0d2832714c222d4458876e8cd706944c9866b1f5a08347f08c508cd719ac19381a5132621c45028ba112b6257c0cb8d2106be1d0c15680810edf19e4929474386be076438f809305ee05a42c089108cd7264c62d4475887a0efa0d2d3371326076438f80930d4e11d417b832710d21a340d28871140a1704195905722de020442f85571f2e186c9578a01122e144433541a583b21c7c049847505ee05a435381a488eb11d448843bf8b820efa23ac87103b20c9c458861b114a065c1af823b05d60bcc14c829505921adc950826724c20ba222bc8690d1a3132183c457246a0c9c23a87430ede07642fd830725ee21a2183c8ad148222ac183476f8e8624540e34743864e115c1068caf08ae083448d8fad08ea024c3a18bc114da2e945d782f7087a11ac7444743a662115a23ac32708ae1c8423a85450976400c22b906105722ca231bc32713c5115e19387430da62454293871908ae43c49a189051516244222bc32708ae1b4c38c87e713c5115e193845701261c641b3883b1abe0ccc5208799164a1f5c58e44578da61c641b3863708ad1d0e3a18915064e1dba41fc0a319c91dbe4b3896b1fe22ca23a1c91517e6244448a8993064e076438f809309ae2f045368b2902d20bdc434868d0e8613b44b589670a4e186c957850d0a221b5436b8463083210741ce839b01aa405441f474394da2e943a180790b82112c3b78864933726d4859499383b21cda434c51d10d2024a4a4d225012524f62008232919b150c1f5486982d20bdc6cb84b121411d0e5a38a6c83b341640ec44af83160d7c59d43bf8c46198442487fd1fea0df20ecc6a1203a319c1df84af064e024c0ec82f7127a1d0c3538b1d10ca278c19589928e871a8480e87428ebb445c5ff474398ce024c63a83bf03b212bc19386a705ee05c40bb86a1129e447459e894910ca2232361c32b133512be3a1875d18ce024c0ec83bf05ee31d40b186a109ce4074361832b0102186c2578367043249c45f98781064e2ca45d781c51f911d0e488861b256e14543ae8c6718ea05c40bb894f064e259c27141d980ea0efc04982f703b224f43a18327122a2c923a1c3bf03b20c9c04986a705ee31d40b186a100ea407459c911d18a228140d2c079034a1d0c43489110e231c7467d41d980ea1d745a080750eba26cc4a781d8877f31d4488861b077e12be23580db09290efe27386a120260d9c3888219183a104421c8c69077e319c80e80930d4e0e3495b86cb021e071419c831b21de1294257887722260c9c8468a608e2331d44a7891102e205dc30d92b70a2a138c1af9290877f1d74466894f176607666908c7502ee1a84273847f0a4e3dfc3888f7103b2017c35b83bf211531a603a832714d2319e3508c65a4be244262dc32710e229a259cc1d50e211b0e272876d0d8643542e08b3898a30c9c5d0407589ce01d2626cdbb1221054e01e8152980710bc63f4a8581a62a125fbc6e324d91b8609b914c8aeb0e242ba45bd8dc2394a09ac1350b791d961af8764922f147448b4ad5818e2b525f8c53b01252eee27090ac835749e40d5483d889620f20f6c4c903d918ae38b862a82a716240a947d785661f5a5d6c45b25d9287621f8ec88f771eec50e811f18992e8e1af873c968f40445d24a9983ae41ec1554a1f8d6e45aa49ec09309ca07148ab83390d1a287c49e496182363562361c7f910224a6c361495386ca1b6a189c3130f211d7638c917d0d4249142088c5c8e231b6423f85270d424adc3d88c5c874b40543f24093874a024c3ae43a592a61c442738a99074a23a43508c7502e20c9c3888961167b138c28a92af12211ef63de85d0874b05dc1d24a998e2221c44a9c71109ce254c1a98c75217e23a40bb81d924f20e846804a9199c605224a9c71109ce0d9c8c1807512a60c9c5df8b27140e2f0c5278bad24e2416410c4a89838224b24a9c71109ce01d48c1923508d6254c1938bbf164e29ac5e1817f17e224843c18787100221f41958b550c364a0406d8bad206a1074311902b17460fd42568d1892731ad41c348eb8d421bd2388c939012623ac82c8710950b11b47e34a67843e4b0249cc71120b2024c49c47118e222cf45428a671522292c54c851b1e8229ac049871f0d423dfc3088a8894cf435c5428b4717764c5c5334b47a1ae2a1459e8c03168e2fdc5e14a85950a024c38f871106ce2d3c28a832706564adc3088b5497fb0d7c08082ab054618b41374a85832e0d9c59f45758aca15d45424b3da2161c42532c7171f3d1c4604985fb20b2299236dc6db0e21299653290d717fa2eec28d8b3d14962a647a08a6a967b2eec53290d71fba20847db8c51262e403c5e14a65a1ae2cf45324c558d4242ca59ecbbb21ae3f744108fb718a2403c59e4c51a1ae2ff45334c0184463f825fecbfd06ce024c2fd872906ce2d3c28a906a97ff3db495b4bfd846e0c9c59ec96112c62cf20ccc19905e12fee1958b0897f3445c8c94bf7866a43625f9c32714112f7e225904c910311441fe83590226337c21847e583aa0d643f24855a04a26923f2c3230bad0f167d083c48d57110479444ab80a60fb217dc43100ed08e611782a281a30e3425540938d560bec0498881122208e424380d1064e1f9439b8bbe8fcb258c4b0818f05f6) (ReplayFast.packedGroup 6 0x2c7c346922b0c3611bc39486f48c6f071c3fd8bfa8c4f1c7436341c7a1ae09840e345a787fa115407f8a9085a70d4c45d42b9810a435c7b7810f148e0b4c37b8261010a0d9c10f82b921ae3dbc2c0cd2106ce08ec62b92b90e5219cc2e386690b9627cc217822f0fa10ae6130808506ce087c16986f7064e3a4439490d712aa255c6908f6f04760ae462b455586ce299a280d2d90a2d12be37585a724c1123e57d8b731ee23dfc91f8bf724c10b4e087808521ae0c9c65b8bbc8573171c2e587d113e50986087848f05a60984049851b0ff60cac25382b9123d0b4e169810e894f062c1af82f309762bac94884ff094d0b4e195850084c30d7c175818b16ba098416986d900ee1f940278d1e894f129c2574501810a435c88882b986be4a4462b883f057215d48e244ff82de0b243f5448f8656123a257ceab2665129e1af818b02e605bc5d884af07aa4ccc26581b31995123e0878cb7046e0d7c948832716ae25ac15c426186be4a4460784bb16ba01dc0ea818b04c206f404b84e288af08ec49543c782e6448a18dcb7f24c10ae61af818b1a49076609a80b123a2093a0d2c01512790546236860f0ced043e0a8809306ce02140d2821d00b6043c1958a3e834b0cac0d281511eee043c042809314ae293428d87fa834b0cac0a8810f010a0d9c52e83630da61eb40d28b4f0202070e31d81d304de0a8a0d2cf7702a30cac0e181a50126021428d87fb02a2191c1b386f70e520764111810f147e499c52641c38656069428d81c3021e297451f89bb0da6494435a8643108a294a0e1c32b0386043c88741c3810a043c195836704460f1c52e4151821e024c0a881a50a36070c3fd8626838705440d281d906562fc4410810f038628fa0ecc093021e069428d87fb0c4e02141b38c0082a3043c0a881d9021e442c11c41518572054418d845724c6433430e864315021c045244457821e3eea18dc9c9219a271215cc0851526442c547423994ba0ca453641a5821e02147424151821e05440d28bb3216a076652c832914d10696042836704462cfc65884cf01c2044c4c7810f123105460428a93216a2a3a087c08501260d9c08786f7034a191c39481510a361fec11c821d03b2129c74a8a4083b302141b38239043a024c0a8810f0a361fec0d286f70c8e1ca493d81d88473024c08781510a361fec042836705722d3c1af8f770202074c0e88239116a409c67243078c4633b215cc093021e06940a8851b0ff6021437b83670c8e1ca41118fe103b326f41598e82834b49ec049810f010a0d9c0a8851b17e21fec4108a69034a0874520805b0672342c4de80e101d63d0c53141a5a4f6024c0a8810f0a361fec4588a69010a0d9c5a78515034a4cac3088d210de623b434f84c6834b0d9c042927b02a2024c087851b0ff629a45a7851306be065c45888b504462cec30880dd083e014c5b4410fa4f6021404983670572087408781d90da6069493d81510572494430e864317e220841938a41137a275c53142b983b21ad40cb836303d34ac449c80772171043e253810e82a349ec0a841d9a4f62eca0d2d27b1766442c964415190ae02164888cc112220c9c0d28151010a07641a78915012607a419c894909ae1a9c0e289bd060e315c672883f1c6a16ec03689ff0fde4a620f4c911122a0764042834f0a3a06940a88339012607841b38d210a02135c35387210572452489a86111b7601dc365868d21de21d443b8f970ff2123c36081630b7634dc92b4085834a054419c80930d4e07140ec81e90c8e293c0428949064e244448a83078a3a135c30d88a5060e11441fe8a870832031406a80dd071a20240b1823b216634dc170868d0d720b2443985bb1a390c1e452894d14c613bc0c7823b19ca2bac14c808b01aa00b40b782c905c107a60d281510672024c0e281d9064e244448a83070bf6252453484ef031e07a45d5895f12b61a5a0f4c33901d607a43c18787100221f4877883f09fe3d245d04307922206940a8833901261a9c0e28721229236ec365868d063643bc25288770ff21c7436042b98e42117413a4151834a0784293891505720c1c38c86d326860c9c48892770de222340a84307860e0ae68c182b9056624540d281c508ae10e422889110c360c9c5d780eb0476344c14c8369018a1fd222bc0930572191c0ec808509ae24540d281c508ae0ff4193891112d6259c30d8a870832031406a80dd071a0e84404816914da13bc34b44579a420ae40498915034a01dc193891112ce186c22b92531749115e5d7844501d60acc0f0855514da339411d808b052a38841328114860f24545f942b9a30624540ec83270e6e2f020d2c457246a245418381a50c6e024c48a84570572076418381a505660c9c488818f120a24242778ce501462c7423a8697163d115e18381a5122a024c22b82f7021d115e18381a5122a115c2c086c30e99160615c864703b2021418381a5122a0c9c520845701261704195916f0102155c9408b1e88af0ae418381a506ce086448a863708ae1d34276854719f2244222bc0930d4e0c9c4338a4085730c1c0d290d7113e249c18381a50572227c1938307034a1c840ec871f08ae290215cc1d90e3e0c1c0d282b9149221a43468c64834b19fc99b8327034a21c40cb835f0b0227fc48883271a422234448876e8b032444335874306be)) (q (ReplayFast.packedGroup 6 0x11340cb8237069a220c4e0c20303a626ee15591650545220e070811314010aa60cb834d06164a447f38237110627244e389bd0da214ec4108ff522f231dc30e89c10226080c1548515065226ec133904a940305f44238a5293f727ec504446188fe348423049fb865227ea4f9cfdd104e21344118f970eee446c4f9844d23da17cc95b80c7122e4c3c065858493e73f74413884d2236348444889ff140247b42f992b713e6464a500c891088228047b8885893e729540634921889a111c4ff484f82ce031a237c60f1e86114c237884f228521661fe844f1f1621648a143d387a6209204cc4f1013112c62e084d30a3624847ff84b107a212246bc43c388f205a448b880f0786069a309c61301b611b45af497d91e202144be49ed955a021459b49d7810a2b3a4d9c18b184a12cc0dc49ab96620214553499b810a2aa24c9c74314ed25ae51890411465259e08989d492c33da457b4955962e43fc55e49519c8e3c6c2448f32929b078498c49499af227fa49ec103133a1334100483d889601e43fc91130eda20f249bc9ab034641246bc483d977620f239dc643249905ce15782ad13b502660c78173013206f235ec9611aa114860e78ac089fb065c8cd43ad875a10fc29084e502fe03ac39d8a1d22da1af427e4147828e2b62032c6410b71018e03180651f5124ae60f8b94924f11ac21044598b8210f422c491989b205a40d349158bf62b52488cb2f010a2a92477c085153923b64fe8085139d22ee4f28085139522c65958085154122b6505808513a522ae521805b14f1228e19990a2913f071458d487183463572435caa915963c0c51c4869960e2b3419d8aaa90cf340c60b8127187521962b091d890bf463461a485795122ac2429c085055e0acc4e640f5832e331407a81fa908f111496b4845824604a46a1483b824e367a417c71f15a9207e0bf84df1a611a5634a88ee902b2fa40428b02901317ec57b47f597ca021457f47e784a2093c2d7924a8d2b02144bd419183221a5217dc38907160bea039c01d00e51f9618882aa8a7314e420d4617804a3dc2302c6170c091f6e009801d01bd1e6605a828b23a11e0e36991688edf276c0428a128ebb018c423474d84e2037a3a1c08514711c467f287038a221072067cbe3010a2bf2055c0ab019d1b0e25d92f88c5308b431446b98a5a4c9a35ad01504050bc61d082f08d3b012c029841e80d3045433580688d2f228c4c2466b80ce045231bc22f1f424b12314c59f098d033e01c80cf0729051e0a38adc8c4f016c51d458195522aac2e08aa08a0b4b2c560833b15b913e628284f91e7a2faa282cb33168a0cdc59244f986720cec5ca44a198ba104460e4499972e016c58d40d188f2245c0688504877f09c47bf86f3258a324a1b7c04122a6037a1b4c20706924a440c7820109d6308c193432b88aa0ff495387b8864f081c0c5907c84c303141c6880883930ccc185410f8b82138422586a70932155c1d683bf2226047c1eb40938d4e188c04983ad09f1024e35385230b82155c1d6882e810b0d9c0498085021e066c17b81c906d207840bf821d064e0cac1b793170942436440f871f06d6058c0ee85810da6098495b92e31b65160686b8b5686df02140e490d71edd0da61958369039244321b4cb6f06d20d9c042810f03362d3c28a836f0e520984377436f86d22fc441287f9010a043c0e4809306ce066c5a781d306be065c8588bfd05e64a4411186a30aea2cec67d823d10290da61b38085021e066c85881c91edd0c2e35b82f28393043c049836917e220943b681c902fe0dba0e4c1c90da60da413092ae83930c9c93d836917e220943fc80930392043c1858b2888c30e7c27491470eb90da6042927b06d21b4c92886430c7e01dc1938955247e464a1b4c10f06d205fc93d808506ce024c8ef89210f021db41b7cdb510a50da693d8085039225420f4c6d324a2190c03b863f06c23e2438192791eda0da481e41c986be065c0e481e78d6a07a20e4c367010a043c0cd8b4f0a2a072439481e70b150da634e90288393043c0cd808506ce184485a8b4f0a2a162c95b81c886171a9c38842b98322074481f4261821e066c34686a102ce1c7a0f3d06b03931a34434871e838f08ec4cd410f838e32dc08741c7864e0da40e381c521ae0ae45f888250ff220847db809309ba043c042836703921a9c19c8d95265e342c0f386cb0c3a03840bd82610cca286415385bb0d821a348c7830b013a093c11f8d450cca11842e3857904da0dbc0b785bf098a132c49b436f9a8a027459191ab1e9a24dc435426184c202141b3821f0c4e2ddc130808506ce087c31381c905722fc441081c7038a365436780930672342c997836921ae191c195836f13da1604732462783920ae45f88821038e07146ca86cf01260ce4685932f0d4e20b43ed88250ff2137436383711cce194419592390b03474c31441c986d2435c0e44369821e0984042836706d2339404e821f0b010da615c809317e20da435388250ff21374313436985722fc40e381c5021e435c41291130ff2024c28d832709ba339462b883f00da02742dd8ba5141211241eb84ad1ffe0da436341c7a1ae0ae4049851b04c218dc04990d705722fc441291130ff2146c26e8261021e02141b381c70d4e1fec6728c57107e01b404e85bb163a087c7d786c12112) (q (ReplayFast.packedGroup 6 0x134c28d81570422024418092d325de05bc01684ff01f2208458f8ff50c464c1c37f430181222c9c3538909120a2c9458e853310421ff47fa853d163e11541fe80ff0466338c0b78cd882af1a9c07a8a411ed205a40b384691042208c346868f0d223fd43bb8f97122e055c30e8623163e0d1c7e1415781ea146c8bc85030d961b3c0ef80391212240c4828b610b46464a066c0c7019a055c2398d3f060243fc7b48a27104a1fe4269858c860303340ab847321fe27ea0abc0cd08e603d44f480c709a60ca44f083471a7e3da441287f90d11033607a852f151a154c06385751ed220943b688231f2e1ddc4108fb721fe072c269816921b205fc7ab930f122e176c18081570652060401c80a907060e3406687530e662edc4a0457598be43fc4678575068e036c690861b19d634ac14c8297048609942bc83a1061515d687f89c68aa703d42a989eb0652330458c455381ea146c297855313d2086c4368b4c8aa734fc06380f51ed2208c7cb85531492176c48b8329071a2edc58a4553818e3da441088231f2e3fd407a80850aa6176c48b8329071a2edc00345538da2292c3b391792312291227fc5350a66110458e80f9163d0c8e275824515d647e2096c44d1a7100366bc800d0aa503d607a812d16ba03d4096930b021a0d6403b81d50db20c8c9458d45141d03d607a8427010a04b44a384a6813305948e4408d813213fc0c5835f1762096499984cb011a332a07ac0f50aea1f1a07ac12d0f9a13740e584270a3641642fd80f502c614ec40b882325ca1a343bb8f9703be1234062838d030d03d609686af025a32dc07a81630f9a04b40ba85fb0a36137404284270c263a6429a88231f2e248c346852f0e521bd4359c61b25c903d60968cb701e916b67e9893c81eb109c096808501ea261425340f58a5e109c3e684dd025a1ca435980851d32146c29a88231f2e34dc194807121661a3462a869f0bf632841c680f513161cfc4b940f589fe062c8b4861b146e1d5c28891170832035406e86b7061611dc01680f503ee0eec2d646b3840a4692357c18b23410c6e35986af1eda1b4c8b492af0e0a0c6a3e6c427010a26243e3c4a702591c4611890e08dc700b438591b28c274674096460992922812230c34d10bd109e1a690ed0259108e3248f2487471c246418dca86c718748e6433d87ea106a0f3c61101b61c4203fc86100fd04b60cb833d025a0d8c0f3412d867a04b42978085074618441af8b4f0aea14542c592b70d1a1c7c0b388b90c26088c588885e8747065c19e812d0a5e0214394835f169e40dc6228351117a19e219ec33d03aa04b42978b4e867b0cf41d1812d0a5e02142118945084e1c7c350847f0a5a0d7c5a78d210a2a40f490587451985109e0968085128a0e8c296852f02ce1a341af8b4f1a42143c28a903d0e8a18246614423810a04b494e43a3a1ae2dbc096852f0e520cf41a89037169d0cf60968085067a01c21a8c68d0d42059c2fd433d8652297a096d1b902590bbe2ba9291174507660ec8f8a82fb0b2c177412d86a214bc19e852f025a3f744108ff50bb605f41a68197046e4a4418584fd08c21a8c30e83a31782257c37c86cb23250e8e1948b890da21be20bec52f02fa0cf6371812c82fb14bc0968427067a0d341ba844d1fba209c426882d0ebe176c0428197046e13f423084bb0c3a05f44a1800720260e8c211417d856205f432f80e10be640f4101433d884e14bc19e812c81e7146c079433d822e3f744108ff50bb60d340f08085032e08dc27e929108c20c2c351861d0dfe1be428186cb0da21b3c19e87cd0f8e21444f982b11fd921464b19192884f14bc09684270dc7176c1a686e288df200c237437f86fe3f920cac2fb032905ce0428172909f336c3ed46a5818e24422bac5770ae9113e22786a4908f214454c4679a52219e21d3c55f074d1ece8a28b9a86ff21fc1bf46e3a16630440ad8231032e33941798043097609644ca820311d22e9a213c34d084e4c4c11b89fa8bb71a34350884e884f08dc21344699fba20943b691130ff2208c7cb882109be147c22385c120ae4b341e144279fba20943fc88211fea137c1a69313084e1a9c0cb929106162d64230861d0df21b2c36888912325118617582c9032e0c2c94882ab054a3bec12c85610a99109e503832913f1108e1a6819725220c2c5fc4259822601dc1ea42398dc62d22096c239118e2a5c464834d152a3f9c4e284610a762084411882d0ffa3fd43af842314d24bd40ea86d914b20c7c18e80cb04d209ac16682cf025a096435a412d918e232407083d5025a01b469644238a362a543538fe708c20d340e586d106521be452c861d1a7e0aac46481970616231c6908f6d0a5a038408981f11502108c21383f508d2121416485db200d11a62718b7908d111864e28449088629f41ee8a8085532d8c83c8dbc84b308f412c82ab0b5e094212cc23d0af249846938043096609642c78dbc84730d341bb8197069a0c2c9488d21055208e423088cf1eda339411d82eb1fde12bc1648041207a175a230c7b3104a1fe44108197069a0c2c948852d108e13743538b5918ae339417990b30976010c0e388e908c21ef2423c197069a0c2c9488d2111963db44238203207a12bc16d82ea908f03840898847150508e611b88830471271e1948a5c91071ecc416875f1042) (ReplayFast.packedGroup 6 0x32c1c6858901ca0cbc3e487e3072a045c1e080c51a42063c1a3830b030e031448f8bd081cb146c06384d30a6e208c7cb809121fe4554690818f068e0c2c0c380e481db0a6414b82430fa103964a181e280ff146c06384d3034e14dc41287f900fe03945df834701da1dc45a940ed834e039406384d30a3600c429b800d00fe45545e0818f068e0c2c6908bbf0d4e25744ac895f02ca058c4118777038a03247cb8091104a1fe406590e316b2055c17982eb17423ecc69384cb059205f40458579005a2eac31e8cb281cb455403f80e5178625944b48031089a031c0b2816309a6146c29b88230eee00340e280c9105a1d7c412911310423edc0d38085031e03cc5ab80cb056204b409980e701c601b43998f9d0f9e2e9419f84b081cb058c0d3818f068e0c2c01c81a7031e0d1c1858031089a01fc0b180c709a6146c29b882d0ebe039407790e301d903be0c784d30a3614dc2268163104a444c2e080ef0e7d03b65a580cb056215447d940e5831e11345aa80cb056203b4099407f801a146c06384d3034e14dc41287f921fe0ca403f915517120394602407f801a0ca487f8163034e01fc8aa8031089a031c269851b0a6e2094889818f068e0c2c5c5816309a6438c1798b711f661a8c2e0806d237635e2006c9ef001a146c06384d3034e14dc4118f97012203d40b58817091a1a341c681d9164a2c9c38d8b2912122e7c29b88211fea06ac957818702de1b2c06a802d22f231dc30e82f5163d076628d88231f2e134c246838d0d1a1ddc0e58af503bd06ae38d8b291212186c69590b31fde1a3437281ed0e7e468458e416b82c6003403f81a681e7031c269851b0a6e20943fc80e5868e1dc203fc347031e0c2c01cd0b318ae438c7b9400da2aa00c406384d30a3614dc4118777007211340d5882d0ebe3e5c0d3819b01ea03cc01880c709a6146c29b882101ca00e422681ab105a1d7c0d3819b022e03d40b1816b02ca0b04483890316522c2435380cb056204b4099800d163a01fc58f81d91bf1039601880c709a6146c29b88230eee00e422681ab105a1d7c7cb81a7033603d438d80e501e712341c1826d12062ca458480cb056204b409981df00ae03ca136c4d30a3614dc41287f910423fd407a808506522c64368876722f22c3c30e879504d900e607a803916490396063816502d6058c01884d30a3614dc4108827109a1c6c0d5882d0ebe069c0cd80f5089a0b04483890316522c2406582b1025a04cc03691ab00fe0c0458f407f80ae3fd43fe837d01ca01fa180c0e107fa3e2c80485c116390b06269851b0a6e20943fc88211fea066c07a808506522c64368818f234209b68bc861f0c421a9c48088ff269a1b1c36082f90d221a3c41941ab81ea29fa0d3c347006214bc07a81170f69060652d83fb14b905f622488210ffa3edc437870d01d62c2c1fc855d030a169400886910d1e18920b3c1690efe1e043bb876d173903ce01a80f282af08f404b87ff078d03c61c58cab00ed00c68338030819b0d0c1728d2705d20b3c166823d035641ec043825705560a8c2d78b5a812308c41168b7c806346dc8aa803080730ca458a4031812203340638157007225944b48a0901e20f04018879d14d900c67b488250eda208c7cb877710423edc0e284d302d2059c0bf8f57261e00c448b40f19782031c7b48825174a03c42398a6c81e317040b384690d7645ba01cc0c7019a02440ab8f69104a1db44108fb709a600e4502895b12be03c45d0879d14d205a486c817f1eae0ccc0d380e1256a01b469082eb04ae093c21482a3047a0b24651826d098903c626986a71ed220943b688231f2e208428f80f108e629a2078c17f078500e606380cd0122055c01c80f102fa230c40b417d818e3da441081c51f6e134c0c08347031e05f4185888d1122208c7cb851b0d1a230c292848d018a0e340f1cf712016464a0c0c09f04223e6c0bd91a7245d03c60638f690d4e134c412911310463e5c28d852f08e6224444689ff0c1224841a3818f0b820c2c0be80f10a4a1234062838d17a103c60c7834713fe058c077c48907b203b603692fb037900e606380cd012203d42978301068e03b43da40318d1e069c0c080a9007200c2076c15707823da44108827109a20943b688231f2e1ddc7fa8fb7038a134c076816902ce05fc7ab930f122e1c9c0d380e1030202a401880c50d7e01b43a381490eaa10e40f180f081db0f043538f69104e213441287f910463e5c4108ff509a6146c23e80ef0d8203b4292848d0582078e3118c770cba1b3c144858481db3da4410816b02ca03b2077c5bb218903b645788b305821a4434786a71fea134c23c851f0c46294463b80ed1862078c07786cf0022203c1d885e288fb1104160d04114c500e601c87470ee61cac160847c8603031c066809102ae1a9c18089bd08d227fa180c0c7019a02440ab86a71ed22084412876d10463e5c7fa87fd1f6e134c28d830108d21cfc2e084470a7a22d4531810509fe149424680c5071a406a27fc68d18be3da4412911309a6058c24482e507b20b2403685a686030d1c2698a6102d205fc7ab81a701c201b445341579ed220943b688230eee20847db81c509a6281c1a3922f14d605a40bf8f57261e069c07080c500da05242338347114d024606680f51652278c07a8b270d4e24244828b25018e)))) (q (q (ReplayFast.packedGroup 6 0x23ca0f1c0d31f8d069e6e28f371eba196c7aa418183023c84795864b1e5906060c086550c9e3cc20c0c4231e45055e62586530cb23d62099c6510cb63d4a092c2731b4a12246ec410b850209ec71e84891dd102b6582886b160501f64f78d3f015a003403e810b06e6356c4748d5b05d64a448db8d210d42055c80f8139027a0b6415587e71b7901f6056800d00fa14bc0f18d3e815b455403e80ad024a23f447d810b0a5e46dc1a382eb1a7e086c0c784c506160bcc16d86b1047e445c8c84125a1ae45540568acf00fa2ab40e791b7160a11cc51e8b0702fe049486285c90266038408281e515e63edc220877882670d1c15582a304da17ac07c8644824b042c86b915500fa02b42398347155a28f40bf8b07236e2c1456781cf15d21d0441088271f6e21340f280e10556187473640ad826611cc09290d7026646dc565807d153a237446f8a2d02fe06041a380ad018e14647b4882522261db4690815700da028456184470b821f2c39f4157868e0bac164824f04ae08f41ee82ab054611a42f58ca2815b356c26f8157104a1db4350901f02c60ebc056415791ba237c3a08635158504ce03e852f151a063c86b807d024a2a744e788dd11be042c8db834705d634fc1858acb05e62b3435186b1098a13740d38821104a3edc3fe87f910822b140ab82c9047e22dc151853d0af1049603e915521ae04cc092813308e60602099c2c108e6435c03e86d10d4e0b048db851f026628a4353807d068e0bd48fa88211fea1be463b861d1f862a8a17ac3471ab64a44175807d11a646dc26e8519018e18d45508581088e1d0441287f922261db406586c1049e01b45dd41339e061bec41092bd0e8204ca160c07d0a5e2a348db807d22aa435c160832f0a320cfa160c18f0d4e1b44085807d034e20844168ff50df61d7c87a86f911a2234c55483330c3a188c185844d05620aac5518d5b01c204c4036844f1f65069e0c784dd1ed24af48da8fbd018e110c57288f511e613ac2278aee830301f48aa90d7236e0c02085c07d22aa435c01c83471ab6069c65d810b157e2abc54d8abd1e0628aa085c03900fa0d1c6ad81a719760bac8db915521ae003428d818105820c9c08582f516310c9e28d8b0905eb1a841fd901e81cb01b407242c1962a2e2487f8b52834f00e41a390d722aa01f48db81a7001a14bc1ba81e3a0b2086a085c51b0a061b447a0853b10423fd43b39179161e187429482ab054a042c7df92c5184231020d3cabf155e2a6c55d832d139901f686b803906ce109c1a49291212201f441a820b040e078c55788db157628ac4e68533000e1b447b28821104a3fd441e876722f22acc55a861d1a5e044c0d341e3906a082c03e83492122065c1859291084e435c01c81e311ea2b2c4ed86d105d62c0c353837d10423fd437c861d05560a9477d81f10ac20b242a684e283c70d240cb90d703c6080c0e9826d807226ea0f1c835041601f4213852f01c2078c160896709ba110418390f883c7038441a82070692424421390d70a5e0ac408981e304da28ea0f1c19706920bcc35880771ab60bac185929116ca01b412782570b2a0b6c1ec919080fb0d248489291032e109c0f09155007214bc55f88fd160a0bd403e8403040e0da4415832703c6074c0e88201160e031c57484bb056226c44d985190b8231f47eb922900a217cc7c842f5a2aa14bc17a84270692424458290d7007207847f381e3106a065c18592911a420f544e0453d8bd60aaa1eacabf056223f429680e103e22c340628f711b7a17e411e823f1f7e401c24283d48a6700e455e451f955228e46918aca86032b3451d8b0310d22aac36890e910f624b437e918915e1049643489dd155623dc0928f3b0e460c02280c47f16c6324c3c580d30dd61b9c207850125c5141e4608273185106060c08a3e8a0725545c544ff89fe09fc1438e7e89ff39741418e6089f70a2479a44c5831e0c2c01c824f0f3e094405192491b7912c613d8ee688fb36cc13f8dae81970b6c06544698b2a3ed2214d33d23fd00e68db8039068e34fc672929f18ae4a4409c91c508510fee0b180e500da02b200bc0170056056c17843dd820a2db20bec17d1c2501d603a873687b314342838925222d00e6037803913de0d24948909105d6315c16483d9003601dc8e2825919f206521ecc2eb059208ec0cb82f30d620c2c9488679095e03b481e8b7887871b1417143b1a22e47921c1c2c905d50df68da92bd15ca110c1ee8aee84db1374213834922aa0bd41368a2d1f7a1b444108ff50ece45e41b18a32807334fc10d818f068e0c2c8db899100710d0e82c800c867f4164063432f9396273c7a089de86030dfc57841e383c6289217aca93084e28f2160c9dd01ea288a136ca8f084e28e20f1c9eb084e277a092cacd16060cb4583411f9c4a1af408f81251b4507660478fc0837f022c0df41ab85d2056c17141a7834e13341de881c834f3e3c21b85130d6905f60bf87810eda2462079c0f315f905ae28691170b6e1ae20b2c9a50e2904ce220896a825b104427d40f395de2aa438089da81df110422689d481cb137c0bf903323a9032e16c901e812320f4412407f888e170447084dd126d00c62748399175900368db9067034e00c406384d30a3614bc042853710461ddc7cb8091001a0714064807f102e1494246868d018a) (ReplayFast.packedGroup 6 0xa5604288f684ef28dc003420f83aa334a078c22f045a40ec5b1800681bf0a546498006814b3b2c76786eb1da1024607586cd1f91009e00685df0b6a445c2bc86850ddd0086006822f23950036010802707a6008403e800d0042009c04880a512ad0246010808380720ca40034021801a020c0108085121a03d44a7897c8043024443f88f511c60034078802081234164006408380420034041820f0122037c4a7894c812302140068369068221fc4c2800d0042243c4a7837f12e602444be420f810621fc006802111c623d406f80f1921e253c1bf88e7209e25f206fc3410019020e0f0887f004215ac2b280df010609dc078805b117e1744332821c8107037c4718083001a0084980905906fd037e041887f001a0214013897d0e5243fc64489468107262c04288fc80ef19c46e5402b882a10a2010c021004e26b2010c07d0041009e4a7800c804323e4042898880371afc799400d8036021403b820f074a00344be890d131643fc86b8946801b006c03b800d0072001c1a3909b067d006e03b820f074a006c0158027004223f404188d311e214647a090d711bd01de03b8451117e083c17d842f053e037c17a890d010a234a17ac3a505ea22fc03b838b0712222c1808085075e23f2180c8bf085e083c17d829f01be006c015898912f20c0426b817907a9037e00d80270072001c39280df18850f5617d80e111c60da410c837f1eae07140b4817f02ce38c2180c2f5117e15ac2b28c9b11420da44c285d112e617042258f210602001c30d88a4875f0d9c042833906d209dc47c88f526023c4c454844b1142239a17ac07708ba0bd2107c38b09020ebc01c8007041e0f4c07a8c6b067d0f4e03e88f0841f0ebc03b8725041e11442a543af874a01dc1d7897d1236226c1b483d507a623f447c88e311be239c3538337191a21dc3fc8325000e0fec33f88a887f723e43eb92a317ba23d21e9c3af12fa226c04283d3128d0f5603b801b071600ac2bb82591f090f4e35988a4875f0e9400d802b004e008407a88fd0106146407a88f911c61fec11b88de874b1b4c934807686ff22f404288a886fb0df42448d611d0d0df66b48e8e86d32224042889886930a1c761433f8652255a14bc5f9052e001a180c69705620abc44c42c185823bcc13e8f3485eb18e4217427791c6222415988f4848b10542a242178a26118c20d421186a640020e1c4df00f211248da88250ff2444c3b68bbb1dc1024604891b48103065c1af85d7047a17a412a40718c822dea003c081048a070c042807100fa2e0c10882171626065c9118007067d085e0e1808500e201f41088a5721ae2d445c18f03042d08460e190d7010a01c403e8b5117060d24103821116260d1c13b81c3010a01c403e82f506d20c0217ad05905e90da60e1808500e201f44fa925d0d4e467c5ba80e30df61dd48ae818503061294368833b031e066c0e58931125e24cc49a80c90e721f041b48b6b09e2113a1b4c2f911a90d260e1808500e20d1c0e1808506ea01c219fc3490401091607090d703860214038807d16a22e0c1a382451626497413bd06f170909160e1808500e201f4498893506923f9c97e8375000f070c0428277000d085e8aa8b8483870cfc1b4821703862a6c55e80811299070e19f8f77067e085c038824506662abc19b8abf02021d940e190ba842f0cfc03e821715710da61228333067e0da4917807086d30da455f8245067e0ce419b8a9b16ce2aba1b4c33f06d2263454d4369848a0ccc8378071067e236c46b833505a62aba122c36900fa09141b4c0811571091655e824511b10d8e65b894c848b01c41b18a2b031e0cfc04e8369048a0bd21b4c5190ff649ac55f436386c610e42978071067e066c17b894d15360da455d84dd067e236c46b90b5157e1e9c87a8b4d09ea3b8443c84f30a3216ec346880105ea183c0a8901d0de6187455986dd18f230f455a4369867e11042238ab520a22aca1b1c52f067e0da455f837d03362af44a6836286fb0da41be8abe86d30cfc1b48a9b06fe4674515437f89be0b0c4108ff5067e3ddc55790f515790da6038893f11b10cfe55e808115720cfc1b4807d00e2087c13b82f50a3224e49188abf0ff62aba1b4c37f157e0da439d833e86ff020455c89cd06fe2a6c03e80710f8a28ac3b08ab308924afc46c437f86d2020455c833f139a235c03e8fe100e22abc95f844d06fe2aea1beccb714550da61b4846f067d0da61b489cd01022ae41be8ab3236a209c426836715761ca442986d321f6446a1bec08115720cfc4e687950c3a21642f9860f1576113442991ec86d302041b48ab8867f020455c833f06d301f4038433f939a2ae455a844306fa20847fa8369157e0cfc5578c8d15790cfe55a89cd15720cfc54d819708860df441087fd06ce425c59f80e1074a2acc91983f5181e130463543a5832e0d9c59f88db11ae02321bed2bd15790da64e68ab515720cfc1b1cb6f15350cfe38091af1e76187455f833524c62aba197c079236a11241e9427784ee2ae403e9059044509de3d78276864f09a41d2427781ea0214038820714ae27d45b580f5010a09dc0384301a36e2e0213bca21170a46fc5a886d106921a9c13b8b81107a067c43b8b7506c61be217ac0c700e2021455b41338266055a160c27305063c12136cb97010a2b320f2c981010a)) (q (ReplayFast.packedGroup 6 0xd9c1a181e504290d0e1a18085147208dc581930115510d0e156810684e309c41a1475784e23202003d08f000d1d561388c36855309c415446858d0a001a3a9cd2b000d04b6096800686370c6c00340398072001a3a2cfef000d0e8e13883a285df0bbc00341e783ce001a1b7c27106dd1cfe13890bc8c97192c003402584e2009239ec2710fb5185e13886168e771e0c00344b384e212ca31bc2710c6d12be2578006838f071c003458b8b16001a39bc83f000d07a60f480068e671fa4003472d98aa001a12fc25f000d181630280068c131824003472ba2d2001a393c271109d1c8e1388c828e3b09c48fe471b84e2474209ac27102691c3e94080068e1b09c460a4705a166001a37fc2710e891bf6138879e8dc309c437046ed84e241e22edc5db000d17462e88006830f061c00346e3984e001a36ec27125891b6e3ee80068d9f45c400345758aea001a366ccc1000d1b1e88f80068c37478c00345518aa2001a2a6c54d000d186667280068c1b3044003460784e245322eecb69000d15661388fbe8847108c00344f98c0e001a148c291000d0906120800685170a2c003428f851e001a06ec0dd000d0a36146800684cf099c003438f84e23dba132c265000d035606a8006847708ec003426f84e209ba14cc299000d0a4e30c80068487183400341a98486001a06bc293000d034606b8006802301bc4048ad90a3a033c05683670352264c0b488150d4e435c5ca801101a22ccc972861b09f21a3438e838e89f340f437a85432191115e957800681a30d9c56c8d2103ca2e5400881cb1666065c068877b06524c3c0e4c007018a115a068c6d103961474291887d101a034487a81c9084d0e16194822b8c36001a0d4c06f1012033c0568ad906ce079440a81a9042a00460e281e10d4e14744c1897f08f2148c5ca84f90da245748cf86fb24ba35040c281830eea038c43a80c90f861fb439c80110f6e0e142ac85dd04560c220d4c1a9166505ce17b8117066e1b4468a910502e60fea362cc57000d0fee38e800687630ec4003433987ba0a9a056c06f015a1dba0d4c08321e102b603780cf07f6084c106881513261b140428b05155202b419c91571a2e1a343b492ad03511b165f58213041a2ccc40a89931e06127686b8b9487f7033c037881500b60fec24e40db81b6001a24ec81500b64cdc59940ed81da001a1fdc085266e2aa20c5caa9031643c21b3cbeb010a2c12037c06f019d0d1616d82d902150d0e28785090a2a02cc8fe90bd0371033e067834320ce2ee21a1c0cf0072001c1948afc824b4bd40034107a4f6001a061c039000e127409240838186062c041810716660d0c5a1410781ea033c01c8007068a0fea041c0c30106041c392892a820f030c3928b328107062c061810701062cca083c20909de0ca400380391302041a0c5c0c315b201f43928afc818702140618b0515521c640c583671c72466a061c6c5010a2aa437b836701861ca2083c18b15d606ec0df816f04b2280c01640c389de0214061902d1595030e0c5808511e60c940038aeb037606fc0b7802d0d0a099420081d3020e030a362c6f7010a0d9c55482090e511af6017827304f232b235dc3bf016a037a35cc2810506381a35bcdb3050636e235ac6b51bce09cc6e946b5850209ec77146b38d661ac6358828104e6351a359c6b5050209ec35946b599ae09cc6ea81a31b491ace77281a31c791ac66a4827b1aed0ebe35883af1e551ac613982831dfd0496063812505020a0c7008e0d091236aa085c10b13ed04964a882890ef9042e08581250ef9006e00d827d0d5f3bc477286bf1dd90fce06c83f28d2f00e427f8006810317ac201400d801a0202193c00d064d0f6600683d8876300341d840ed801a03b2344c00d116d05ae006816a8d0b00349744679801a4642230c00d08c1033600680cc864700341914655801a1b8a227c00d089d0c6e006831a811b00340464651801a217a325c00d1745185e00686168c6f003431b432b801a0caa178c00d05e118d600686b4891f003424744af801a12ba169c00d05a5129e00684a6878b00341e2462b801a254a312c00d108d0e9e00683a68c3f00349994613801a3fc2308c00d1641181600686048c13003439e4601801a1bb22fcc00d19c50856006821489c7003427145d7801a175a2f3c00d0db5178e006872c8bb7003433c45d1801a18022dbc00d221116d600690268b4f003453245a5801a49822c6c00d202907b600681ec895300342544585801a18aa2c0c00d129515e6006904a8aef003491f4575801a42e22b5c00d0e1d159600686348abb00349474553801a34f22a8c00d24a515360069092874300341d0453b801a179a299c00d200d14a6006922880bf003402f43f3801a0fca0ffc00d03fd147e0068ca28a0700347be44c5801a445a252c00d21311206006907688df003442d445d801a3e82217c00d1039109e0068f70884700347b64403801a15e2016c00d00590fee1948bb887ab09cc670401b9e56006c78643d38b26473a1d7c27d1dd90e9679582891be10e2e13e8ee88713133425e913e84c7098c003424984922f245e9843d17c50dfe67e912f18e107f67088e03091236b20fcd1c703fa07e47b543699cc609e473943418976132c1f7841107e10cfe77682811bb90c0637a82fb8c22001a17ac08511b9) (q (ReplayFast.packedGroup 6 0x57c0ac82e489eb017c05c852909ea076a3c6ccbf04fe34421bec37d1c5609cc7164779805e09cc6814501850209cc6eb42e381be1bac01c80df01ae0b8c35e878b05d21b9c38e430f8dce1cd2171c2e90ef20b8c06b80390d7a1e2c06f8501061e0c3439a450188e6035c02489b50a0200e23bcc37501be035c2398049136a06ac3888137027a105c2fc877920251e0e05183a88eff0f3c1e58dfe81df1dfc077844515d90ef67e6922082230ef408884308eff03bc4ec477d9cde09e472f477b8dba145a279c4c3097e12142794779897212f403547738e9a1b9c05b47719b8e09fc6fa47659baa09cc6f4476184e637c23acc47d00711b1e05a873e89f713ec6fc458d8b8e31ba16ac26306a61b1c16a858c8d33159c34c45b78dde16dc37a46998ade1aaa315c5970c550e7e1cc901d1d160e7c34c83ff08050c9e1178326802f008c00b41e788da079a3a1c0fd05450e9e2b183a688bb11cc99c4081845e020206bcb6301ad08e61a9927908ba0c7411c872f85aa100a343c2310d0e100a38dc6d30e2e41aa2c5c0390b151b6e2428c18874f00641d345b78daa16da355c5b70ba3131437842999b7a0a622c6c58d198617440d480de8d3b13bc5754663924a1cc2191c18d06451956026874c8c6b2f140428ade8c4f00bc139827d1a11175e11785670ade17943d9458d8ad2157c661416b82d62f32279c06b0059055e0ab86da850f02dc38d41298eae15642b0878c8247048c65682831971048e13f82871a11047603080208237046c08e8d9d0252385208ec12325b9046608c800b09e604746aa43678c4e28a2095c119048e04741b38d548233046409545358a6a0a0c1438d6c8a6b361c13f8d7088fb14d4140847c8a6b11f41428e5c89eb057c172442184561082190c05f064113ce1b38bef001511566038c090a2d0fce67f90d0871f3414683851686cf2fbc42240818b5e02021a6ca1101ea274202ec05d0eb104866db82851cbd0476091811d1a910466090811882573684095883a823739ec6db811b1c31083e240913683ff07fc5e98445142107fe2268441141907ee124808503f5078e04289b88317021451e416b810a2b9a0a8c4df227904665f78da1023237ba0a3cb93010a2b22084c58d236600b2081c02706ca04047ba822d0da6042406d8457045609040d48297134a099434c85b50c6a163401686550a263eac0814109804e1b4c31f822d021215dc3794109845a109c24180270da60d94080822d0a5a123c37f82a28207009c1b28101045a1a7420c841f028207fa07fc38f03c5009e0ab928707e6051c0a8801101fe0abc084808507e6055c08182c10b36310c06c8027082a0c943558ac4821303fc1f9815702060e3c08441478456036c14b40ff81fe0d3456b83f302ae040c5c98147070a1bd20a3c0ff069a055c1f981031726051c06d84f50e55051e1948ad682071b640ea8cd305b61bba07fc34d01ea2b741f98157020603fa084c22b01b61cac27a86f482071b2c36886ef15820b6c10740ff869a03d456d83f302ae0544116823d047e051c22a81031a6a0ff44ce80ff0972132c013810902d5009e4ce84b907fa408422a80ff045a034c01385f903163f420a3c4dd15ba00440a38ad322f2110443c887b100220a4840853515aa13cc2b28c7915a1009e1168455020634d41fe899d01fe1cbc01384b902d705ac1b343f387e614543b244f58a221ba4250c6a1083e4d147e843f382ae0fcc29686f10dde180c16d843d0eae1bfc230cc4f0502344221ec1d506b242921f9c157045631143b2434d845a0d320abc22d02ae0d36105834d08c20fcc61641fb83f62bb421e8ae283f7111c2208ade8303198c90e82c282af05440ab8fad0e51055e0ab815103021ca20f1ccd115ad0606106846b0a8e12f47fc81810dce078c389836683c712f428989f0830308342358547097a08b42108419239e1bcc28982df05b607ec3f580fb0bf1055e0a88fd1223a1ca2099c1810266195c0ab4191853a18d20a8c10108da183c0a88149250a1c0c95b84a082a308b40c885a103c61b5426285c7098e05420f1c19108da183c08084f5081a08b40f1858d06ce4adc3648fd0832311b43078191027a10648e783ff0de608b424e85a483230404116846d0296034c0c844f5809601140a4419183223372250c0a11fa112762e3825686cf14b48a5822d005a17e4029841a831708b425280cb0fd505ce6cc8ca080df01bc54b874322aa29da037c6f70023004403e806e802305cc56c8367002203d459990ff093900460b981e5019e00440c58b33068731d40b886a109ce404c0288259832e0d7c32885d704b2187c81b903d0a86065415585df143e19120c5c0cf02e600440568be906ce078408b90590d4229dc10c8f03172a12847bf4173810a0d9c0b980ad21ae2b2c581852f0e52062c51c8c8d10f620a482c89608317323443b87f90d4e4a8c192868d04561bd20b9c18b02e60d9c0428b0305ee28e482c8af70a321fec1a1418b82e60d9c04284f503162c0a27ac085066e0d0a0c5c4f50fb216ec1b882ad0d8905ce1b3818b010a05cc1a1d0d7159505ce0429059147202140b984e51605062e067808515ee0d9c1a1877114721d840c54771810a2b2c26c8173810a05cc5814761810a2b2c192822b1606497407586c50c322bbc91591248687) (ReplayFast.packedGroup 6 0x23742d38075236e09b43078a850d4241644a68a9d004e0efa0c8c29f03210e7e274839f073217148cb43f788d645f21f8ca2f01ea29d21d8c3b10396227a1d8c521153d0e9e42a820e870b1c5c5f28adb166a43fc5f6434d918a2be2193c2810506383a079c0cf0ede03cc0428bd50e022cca0ffc1d506b23244193831e81df03bc04281fe85ff0a9c7e982a2842b0a6c14f89a683431a3438241998e5608ac8054019846200640149210830b0ac4157800c813308b411780de80a31e9c6f7400d813201445088519142e435c4fe8f41001a2792028c05101330d341a7405183420264243807514263484028409989da22540c78099089e283204cc00d13ca285c4e88a15069a0d3c28e84d708f2148c44a88930332118c17f821513fa06748ae86fb07ea0fdc1fc8185100a10641c6839b09161234346868f0d221bcc04c85a309890bfe17f86eb1f010bfe4e881a109da149c7c0822b0c061b9c44a818f0af2451c00290cb02ab0ca44fe40518342274400689e5038a0d3c28e8051142a135c23c8a170a46282c2e0815513fa279c0ce86fb0d1a0fd43ba82ff070a1bd42a18d3285ff185437a8543074e08cc20c80c51fa217da0aac2c7241a06840c782c702aa4a2c36c8051112a0ec417f85430af90bfe17f8a148763063c34e42ff8db2282c2e0834f09ae285c353889508060bfc360868d0cf10d3682c81a085ff285c44a87f90aae283431e83f08343285400681e313ca285c3538d2321ae27f20bdc47f08a60ff491686310a65014650b8a1509de1524509926f087213bc938912b141a024c505400d912a0d34309823713fa16141a6800d13a2078c50b8721142628542e18f0313ca01441a785d70b0500364e881e3001a1f4c8fb834f142a05a417f8e3b241e3b146b581a11d21003650b81e30432088c50a89d1112a0bfc028817b069e16f4690887521ea0ccc1858383001a1a7c19483b0801b1bbc81b800d103613122e1c2190b86088c0f18543142e27443688a150d4e01441a785bd10ea43d445186f88b87078c5068223142a285c4e8876710ea16f4028834e82e3078c0b88a1113a20d344f290d90666426a2c2d18306990c0644a83011426161486681708603078c323918314220d340b8835113ca43641998fb085ff0bfc0b881e30b86285c78189e500a20c041a745d78b7a21d2028c6a100a210a450943018652078c2de876b060224622e1c1e3112a1c6433e86d324ee41ac346869b069e14740b48807065201b42118d8f04760952180c06d0c310966346830082e327444fe8a11069a279428d8819142e2254194857480a30d34323889524b6317402886f702e20962214c60f085116f67cb877703964c3c489891706520314346838d030d160e7f089fd0ece0ecc506457f8dd60a622bec4270de1140628087cc8957011425544298e421bd21f8c68918050fbe37883eb8db21b721cac21f0851083e117826b041d0da610f836886eb16942de42858f820a041428cac85db17ac2ef80de83c726e40f182ed065226f2176c9b9010a419c4df41e38072078c4df429180c200b20cec1cf0da206746a041998332225c04288868333221c01c832920ce223a0bcc08b005900f60638b90800b05e4002823b05220b6c0cc83ef1a1100160bc822d0a16121425a83eb000a08ac20e81d90d09001625f84b507e2001402985a1045a142c241848509820bb404780a3007a00843cc85d7083a100c37585b90a8a0dd41ca43eb82f20014231846707c2104c26182df1f3a0fac01c822319163034615899918d90fae002841308220faa1cac2230fb10bce1ee814882f314343798179000a12fc260857f007a00ee1bc803b0b7105e60bc823b05230014148803c82f312140bc82c7000a014c26084c30b060e5414587550d920a6c17943958c4e08ea01ec02f0c4e105c01e42ed897e12d4233920082f3143422b82ed02f20666141819882f30014172805308fe121425f84b5082e104401e802f06f217241f880a302f106660028053045a12142608627072a066462342ed800a0bb42bf83c11a1e33dc67a8d090d02105c01e802f06f2168c2e48d050d7e15f42e188390d2515fe286845685db143417643ef800a17cc029822d090a130431383951876066605a819900590fae1ca8c47050630ea1cac281051234220eecc49106e0024619400584760fac23184670782142c24284bf098212d40ee841f072a0fbc022803d0146023c017802106f216e400283758a1e130c14e921306e90e5601e802f052317241bc41dd87d6105411d84670f32189a055c02f007b09ec1398c3a800b088c647822d08fe1214022824d02f2325c636857f007a0e543ef8fcf0fa202ac1488799132e32640178c85000a314a055cc8f0a16107c615828d005e077405547d18fa21f621f5c4bf096a0fac12683e88fb7031c539808514691f66615828119091f463e88799005e09cc64247d198f609fc64247cf8502335219fc27b067d14061408cce896314042584345868a035a3e5c7cb1b991f3666782731bb11f263e48de08ec31d846ee47cb84e6373a3e4c2731be91f1e2808dea8f8330ec13f8c2e8f6b212c1428ec71dae1afc76947b38f660a141408eb48f6737a413f8dbe8f5f0a043d3864f050a3afa3d3c2851d711e7e3388c428f3b035c01c91ef00a6013c08580c68a53))))) (q (q (q (ReplayFast.packedGroup 6 0xea440982c704350d2604c84e286370a5c37082a285c31b8429e875685bb0b74186410d861a031c06f803905321d5c2f680b50ab2043412e81231a7e0b842598c130a2d0c360638039060b026419382c10eae15842b3856f03290b9e27d82830691031e4f780c705bb027c17542c78a3e431213ccee505063bd2108c4c5032a1a6c3774195898a15f204fc3731a7d017601280df0636031c16e402581be009418d86eb0dce012406b8415082e0364069805d032a40741f6809f0112006401641958a9e170c06f831b0dd61b9c06b805d0422009420a819504f21df416385f90e4e07ec1248815010a016c554405d856a121402e830e858f079414a869500b6111c45842798e521054923877d058e16b44cf41d1890a074418741958e52034c06c8415056a04dc35e8305061e017413c8205248e07cc0ca82c793420c941244195882a0b1c00c819484f31ca410e849703b5084601280d701a6036406f8417081e105418d86e70dd60ad42a7923518ba006413c820d0d7a0c3c02e81db005a4a8410842798032151c25b805d0e2600b2054cbc901ea2b42024c0df06361b9c37580250b860ad42a780d70d7a0ce406c87350e2201742fc80a9249216d42d785b30212076c0248211861a0b9a054c6eb0e221b9c02e85f9082e02241c48cc880bb0ad40ac86db05cd00ae054805c804b170c2a7802b004a1ca41088b6f07290846015802501be1bac2a782b50d7a1dcc65483c704450096012802b06d2153a012c0df0422105401585c30a9e009413c85c50daa16f22e2c6ef0d3616f620a8617002203bc08985c4804b08442a780250c21084690a854e8057153c0159215042200ac06f841504e9084601582110a8a160625d84fc842300ac06f85bd0a9d00ae06f854f0056035c2a780df0dce084437582b50e1a0ba438e858104121e6a108c0d70a9e1af42a782b501be103c373870d0a2e02dc10881da8b8b0ff441845c38c1e037a2dec4152429169e62e87288057150c01545a381ae105406f40658776019218dc7090a9d0c36186874282cb1b4c22b869b0d3e0c6c0b245858ba60c4a2c1c5f10805160660e926f2541153e11580de852b0a544c344c9849e0bec6e587090a9e1e8411780b5082a103c30585ff0991080e18a8202899347ac2b581d70b6a1cfa1abc35709920f2c6be82731b1115b61ab84c907923cbc1398f0089933c7c1398ef886af3ca41398efc82f34a2c0bc430180b21e4a13fc46d045a0364069827f20b23f4213fcce90b9e31cc7e291a102de1c2a0aac27f0da61c6433e8545082a03c42648357010a055404282b11b1909fe04284e709de15b4180910b0b020ac413f4581810a3632180c4b50ada14ac369867d0dfe0c0436987191b52083425a856d0a5619f405b873503b600a4308456d89760d6c67745578dbe1c64377867d0b2e12a2180c719199909fe1808a14815b498c36f8b730c7622142bc4093841202144ef80750a5e02b42779271225649bc4ea88ad0872024c4ee405180a209fc1408dc08a93087c23e4339816a02cc3c586bd0e6901262b68049067212ca290ce2d10e239da13cced104f23bf2284c5910c6e1a1c18e4503843e13fa27dced504fe3cd2275c35f0ca11326281866689874af40b54291808202c41484201853e0a7410044bd819e03d456c44b189623d747ad864d1e5d12e610e8027044512c67af8f350c92195c79b448d9db63b7c2a18e64891712ec863448798d60862239c68705c111be1368329064a2b6a193c32709f5113e1408e0a88033c7c1408e0287f30c443bd43d58d5a15621cfc2811a9d0dfe14182891a910d1e13e8eea868b0a0c13e8e3c867f09cc6bd40fb8162181c07d802c862f38fc1398e468037006c14183d485c73bac13d8dee83cf1b9c37582e509ea079c25242cb867e1d82163c52d082e11fc97190130e3a12e44ce427180961dca105c20b050209ec7354231817e005428b8233000a11dc1df415f82be39fc1408db882bf0a2435b40cda2563f42063c0c702be0434138804b046202cc01680390a2a1bac16c873d058e03340ed42c78b02009a063c2710072043437582d925c6105c16387a1056a031c187802f04e60dfa138d06704e108ce20584110f623104002823284e300e413883470dce08c4301857906160ad426186fe84e300e41a3810d0dd602ac61c86030dce166c3ce82710f62057c165846f01720a8a138c0390c5e0d14063420b9b6209cc6d9420789621f1a086c10d0afe0434375869700720dcc37e42038f420c5c39a410d873e00e4138847f1a7e0dcc171852d0416043406b841725c6012438e90130c0e14543fb410d9a7e0b8c1058373073e09c480e820700720c54200849f202612f4101810d1d8a093a171c271073e0b8c1fc840180720c5423f841708161e3c373851687f309c48098d3f06e6356a138c20705d226d42f4824e840f081c3ac82e90366093a103c39f040e103c13887a1016a0c5c25b84010e6a13241fc440189860fe623980390e7e12cc0de4271840e00e43c586bd061d081e2398039062a0b8c06b820704e10c5628a85090a1e0c5437f43bf816a41521cfc2990d7600e20f3c4011881070e232839e80fb079c4e7807509d213ac5618a2d0e362b345648acf03860bdc03e8ac083cf46dc03a88dd0b4e09b41df81e702ae2a7482c894c877f) (ReplayFast.packedGroup 6 0x2c1c0578aaa82af00e417d867510360a542e882fb0b8e19d2097c0390fe900fe06e803e81c716942db40a9a4f216d412b405b8072016a01fc24101ad004e0548013010a2b94885803f06e2004a054c0390c8e00fc009808515d204bc05480e3116102a601c816b007204bc05488ad060e1134009803f010a2ba495e88211f6e1ff4369925124d2187443782c2825f00fc009808523062ba2092d2770e3218ac33e40e392720bf2054c03902d600e40098085015222c401f80e315d1039e93b87190cfa15dc30240e38072460c1b140a9802600fc0428ae90c8e02a408082fd070e0e04321834a8153004c01f8085123a2ba201fc013010a435c01f8ac3064a1b3201fc03902d600e400980e3015200fc18390d7010a2b0c45682b3265a28c427780e71162293c93882c281cf00fc1838013010a239430940e3807e0c1c009808500ea2b92064c44112ea3fdc64a403f8072004c297803e8153004c042822301c6004c04280c901ce02a457240e78072004c0428a3102d600e40098085265a3c0c15988b1041a274a071c03900260214064820911620c9482c816b15c2135c30c86c5036616ec382868d13cd032601c803f002502a601c801300ea00fe097816a802700e4169803902d6004c458825920b22f1c26b8ad10a3a11e40cc8a0b038a055c5e786a70a4625c44b6833b0df616ac8ad8d410da206743ba80e301ce060c43a80c906521ce43e187a50f6e0fec4f392db2381004e01c80a912de184c01c8013046e2e32009c03902ae2f3c0b581850da22f2c0098c770586044c0928c9e802700e4009818515a229bc0548875007e2f1c2738176833300e4054819916560954009928684ab48d40544199807205ac054845d04b1055e8c180a980720c1c56880a91162055c5e790ff05a5055e65b8156830b01d40ab412580721b445688a6f04b22cac0ab801302d62f2c092853f02ee1d9c8bc82c30c3a044c8a78513086e132c27e41778072055c0b58ad114de09645959337032e0d7c009887505d60c2c01f8bc701961ef412a86c50d420dbc3da403f9f2e1ddc0e5803e824b00e41af81cb22fa04945e388750eee3e5c01fd30f0652245c062838d0331004e01c8259165605ac0ab8a6f15a2004c2a1803f178e11e428e87210e322f2c5e78523046e2e340e586d106be049443a87770fda4c3c19483f5018a08ac20e41258da21d9c8bc90a3058500fe01c82591656055c01c896f0e321c841a1401380720964595815715a2004c9988b8d06521b32009c03904b22cac0ab896f0e421c645e58bcf024a2e340098c7502ee13aa009c03915a229bc12c8b2b12de2f1c0b4832909d6186400982411d8a011c714803f1c5d049601c835903aa32c488186d9024a0c7c1618185053e490212cc03904b20b4e86b8b8c84b300e40b5815714de3c0c8c18bce82af00e45378ad1060e02a428d88b1043a435c5c6816b10322f3c3698039060e44c493492511fba016c74c82c30c3a20843548a0a825f04bc042830702ae088e86b8ac282af02141b4412f82ae00e40978085060e2b0c51882230f8a3f844584157807204bc0428ac3129a42c4458412f810a28c41838c8d10f64afc3c288770ff21a9c807932d19f6196c01c812f010a2b9445880851586323443d8829060e09640ab82d31461055e646887b105221dc3fc852d010a239435383070dee4a8c7b48c95064a1a34570858b02f6055c161844313a509660428ac3191a21dc3fc86a706e628c4951832504b10dce0428ac306d3323443d882905a741647b48ae0825f0214572812f03c20da2097c039060e021416989d311620d642ad80e102260b0c22192bd0db210f4092882d055a1d7c097860f2152031416d829886d300e453382d386d23ddc1694371810a2ba2169c0391162253404288e505a50da601c816a860f00e49558bc885fb02141618ae515c60c1c41082fd16de2ba2183c08515c607ec01c84c285fb02147fa830712ea038484b8ac2858700e431a42278072088a018c03905863da4220834d00622bc20e6c0390df61fbc82c834d06521b1430c87370b7601b40b584d508960f5c96784ad22b504c601c90d704da41641a68cb7033602145838aab015e2bfc91a807513ba1bec00887d505660dc4098822705f904c601c90d704da32dc0428b070df621243ad923513ba0c9436286190e6e16ec036816b0896123433081cd02610d9638c8544869301040228298815300e40544345807212f219fc1d50dfd0c3601c836512761c52124c0390f5101c61dd8070837b06240b781bc81ff00e407f41fb807209240fd808515ca2bbc21d80ce85bb0b74170c57f1b950b76170830d05b90c5e01c8316863700e410f820a862f0874105430d80720b84350823d0b3e03c43758729091e156420f841d07520f7c1f0825685c30c9c374803918860c9c001846121ae1bfa16ec6eb052d009601c822d045e0092163c13d04ad068e06181a3043509f626482e6813f1ba428b40398072027c4f7403980720dda13cc4cd099e16e201cc72520ce00e210dc21b067e361a10dc27d050635da086c345062d031e1bf8d86818709e413e82731e1900e6063810d00720c3404f8d3f047a0c6c086830d047a027c69f803905c2031c08682dd05b640f4186809f1a7e08fc11e82d91a420b241a480991ab6030c379901f0dae)) (q (ReplayFast.packedGroup 6 0xa0c6b241719ae60f3476c40af87163c6a056c5c70805024e1e68012811b0ed4009400d812600348c1808c8127435c1f08085015a22140468075064a02bc1ef8093025d02be86b83e1010a02b44ef8031191a21ec3c288750f860c943688337039e403c0f19059069e135c11d83fb13ce1a3430682bd0612096c2a740ada1ae0f840428885015e02360b886d9015a0034046855482e30f84056800d010a27640b8834f0a32277c19b8b4d006105c6056800d20b2078c19286a1056a02144ef86d1066e407422b80130a2a05c44108ff521de00c20b8c0ad001a02144ec8885192a1d0421d83c702f62752056cb6f07be32dc0f18171010a276405683e1201e3edc4108f690da60d3c350832508ad05c665b817100610d764c7835c897713b400943c787ae0f1a25cc29f01ad12de1a6808515450d86008916306c20042251c01103ca03261b080c887af00448c183d689331c64008424193360902216c6d324a218ec31f857887af12641eb801116de02142168aa8893300445b7824107ae10b665b842c892f32dc00843e996de00421b1caf3010a0d8a0aac4ed07d100e601c8154812700e4049448d8072169a243c0390a0511be01c84b888db00e42a440498072012222ec039090d0ec601c83b081e700e407943f180720fc217fc03905fd003601c800c81df00e40774171807205c21b3c03906cd051e01c8146889b00e44d541e58072079221bc03913d910b601c894c87eb00e445543e1807223b21efc03911750f5e01c8814878f00e43b74395807212621c3c0390a090ae601c82b886bb00e41ae4275807209d21c2c039169d0e0601c8706843f00e410f437b807226021bbc03912150dce01c897a843b00e410e421980720862110c03904410dc601c88b886df00e4569436980722f521b1c03917b10d6601c8a70869b00e4596434b80722f4a1a1c03917c10cee01c8a72866b00e45ed432d807225da193c03914e90c8e01c8a7a860f00e456042fd8072297a169c03912890b0e01c8ad6852b00e4517427f80722b72136c03915b1096601c872884ab00e454f424180722cca11bc039165d088e01c8b1a839b00e459b41c78072290a0e1c03917cd06b601c8b98833b08b436a85a50ddd05660ac92a080e7183c0398515033a2d7c14c8465038506760ce804d035a04f412741ad809a13fa0cec07301661952026c073016601343a6803900e602cc209804d030a442c28a851300ea067431681ad0eae0a7c0eb805f19ba12e40f6832319923f420d6c039221601d4283813d097209fc160419d8cee33a495b8cf2830b026420b80f080e7183c03940038072061400187b082ef1f3c4254073807206740d6846502ee11b40c28003080a145c1938fd10ce60a5c82c83eb00e6095a0d6c1770e0606740d685cf03874adc7e841ad82ee1c0c33b819d21521a6c314419d82ee0a620ccc66d099105de0bb8199045a168426286330b8e104c20b8676833305dc20b818381be02d41f5417782ee060c0c2c47f000a3f420c1c417024505de20682b50a2d05b601c8ac5010a2e3a0b5c1cf06f5055e28886f082a3028c0094131a256004a046c1d5035900c601c808d0062435c14a846f01cd032693b867d0e32165c2f340af864a039a046c031019204c4042808d246a28ea046c03921ae09b40988085160e0324057881500620544046897510f61e1480793371555054601c813121ae09b406483250e1d04c601c80c9015e205401890d704da2b6c5f681cb246a29e4098808d12362cd419d91210f0e21f48c49322826300e442b93371669032601c80af102a00c486b826d019202145f68a1502622cd419d842d0df602343b481cd0072021450a8b35043229e4652817f02a23ff400941518072058c0b48c75069904c601c90d708de00e414a8031015e184c097cd21032e0d7c362861909fa176c18584bb069215443de8f73038d032601c812f01922b6c86b826d160e0cdc057881513ba0acc018815106be065c4d18131088a02320a8c039025e032456d90d704da2c1c19b80af102a277415980310026112c1af81319fc639e2097c03915b6435c1368b07066e02bc40a89dd00622aac21686fb064a02343f7812f043228ec6528d230026128c25686c5089601e46c9412f80722b6c86b8b0704da0cdc09840c980722b6c86b826d160e0cdc064813100722b6c10c8cc6819300e456d90d704da2c1c19b80af102a2774159835f1e2902be03a8030811b00e4578808517ad00c601c90d708de00e409790d704da0a5401880850a3603d459a8f4117da023453c90d906660592046c039010a435c13680f5166a146c7a08cb717d900c601c80af00621ca414a8574806300e40a88adb015e205409790d704da02345559181160e24fc7a0832d0df614c44ee88210061023639d803902a202bc40a8295160e023401c8adb025e435c1368a3b01922bc4089816d169e144c6534151807202bc40a812f02a21ca458381570a320d3411588ea82af00e486b826d102a004c2238adb127e2aac19b84db0bb21a8c27e41518072004c2238adb21ae09b45b78aab066a054465b8a3a815f055c0578039052a192a057c0390e2e04bc86b826d052a05ac04280af160e2aac1a6893f0386004c21d844915e2200c4ee416b80720e120abc03905f60a5437a81570c5a18cc2d240af810a) (q (ReplayFast.packedGroup 6 0xf241e78d8080570fb40948012804f017c01380811b961bac65a8dc304921eca013c0270142009c233802b0066310c013838b0916052414f83d70536069a019c02708ce020437586e70056009c00280f1004612ac1f6848b0292000c15a81f1043a13c480684f48057009c04080f10046149c106847109da41b425586e70dd602840ec83ed091605243988233084e02e4168860103b5009e040860f0066009c01583d708d6004c8be80311fa2170404940338056004c04080f10046050c0188c430bca00cc1eb85c1018500ce2cd867b23d606742634027806600ac011821d2272009a019c02b0026416404e8fd1018610041e680c08057004c040802b006619c41d2410d83de0e0a054c72106fd00ce01180330e4204340a481010cca0872019c02b00260dfc0a5402b81021bac373801300460b2c0a5852724ee150c3908011006200ac205800300a600cc05f86ff0622021c054402b89c2020416580230a861b9c07885f3022e106c1df8559012601b409c85b519220a7401582811c12194c702402b9be21fcc76e8e2300563cb2049c093050204a679081291b09024e049877f1a99052e011810d04ad04a61e58f18821b0274081c39f0439030e2278f2e818336241408d50815b140406084010dce0fcc28b8281187d02060408299004602b437985110da6402c3819345004e11ac7e89059043902b614b8299013202b42f7815701864a1449382dc8187008c20282ed00e60b7434d85a50142150428f8730815b128414c408180be020406f8023026e02642ca80ad0de61b541f040ad815a0204011813701322ea42d240ad8102008c09e80df0186165410d81370132045c2b3856f0dae17c40ca8347020619a416f8865021a0f040d180010e961efc018868d00460a8c2bb82ff04260d4c05682f88103008c0a0813701a60d3c15d869b0b3e017c0408129083248dc2ac4129804604dc069834f05761a6c2cf805f010204f404c80d909e616ec01883eb256e0ad4346838d05da1d441f1851f04d60aac19981f303b606f40ae821d07b619f435180ad105e135c43986c10a3a217413f82551a2e0a52056c085064a2a7456791571459017e163802280b71654056402380b6008c06982bb00be0e7c094834f05be06e40ac817b0a4104a602d850680bf016c15d802301b2034c04c813f049a16d40508507090a0aec11f82b501320fac1a792b705b61a6c16f82ed0252302c64883c502c20a7413c405b8046009402d80d302960fac02f4087856a12140eb83f91921017e06986ed081e010415a80870b6a324402f848507f1052e011841701a6016c09f802500ba0ad412685b50142004c2b680fb890a1bac294830e80b7008c012805b016a0fac376841501b205341ee829b1921016e30780230296105c009841506ae052c009805d0046036420a82b5029a105c37386eb01f60b3416c805b02de0f7202dc03107ae056402d82af05ee3c2c78483cb1afd016e018805b04aa0ca41ca871306410b36018805b234a4b8c352837d02b30d9c04283f48297008c20b80230296056411780b50bca1bb423386c3050717241ba851e82b3052c0ac86d70daa1b9c384822d0a3d05660a5858f004632a4116804b000a172415a80d30e6a15941c48f9b042203ec0ac414b804610541f6402382be1a0c3ec820b004611f436c814b028a0a6c078823d192215720a5c26901e2011489385b500be0b343d188630295008e23e80f10dfe1bb437386e9002a008c141855c874b115c1eb439f96de009a1c1c1f103e610ba1bfc71908ae00421a3c6f3047e1312176c6a11fa10bae3dc83fd220d0afe07f844102da0ca4192836e8523147c2e484830a650a2635c83a4818f031c1bf839e84bf097c14082891e350a0e12681770061097e6f682831c01092635f8030812737f46a58e0507da024a104c34718c503a607490e4836f186412f82a307060a420adc213001904d61338134827702641a4813b049a0f9c85b829901be0a4414d81b70412056c17542098312356c0dd41b7849a0a6415f8349023a04ec1f390b70312121413381b70366249410485cb08e606aa104c13b069242dc2098061049244941048796849304ec23b81130491069e4d38259034d090e17d823b0b8e121c2d241a98352090c06f413585da035c06f824f054e04d427c448781be0aec13344659d363a743268e7a85770a6406f8bf50a6a02d415d873e88af170401841d583aa121a22ac5cf00250aee09e84fe815f0f34057827305063bda0bcc09702f108a628c82ba82e3489c413884d09b6197c0c08171079a333c77482291bd9016660b828108a9015e02c805718b1100e78b83cd1e410fee06b82990dce1bfa156c54304b10746895802503a2172426241d18a821cc426241098e1604220acc159055903ee0e880fb082a0532195c40f01b217943d0822f0b1e080c39a831106560e9c860862487e30d2c0428aec859f13cc3f242ad8dd6109c17282cf184100e600682ad056209b401c801087c314ec15343df87e2071a18bc4c50de5079e14f8103043a0512065c0d71fa241640298c3901e20f7c065831703ce45f21efc4e704390ed615a86fe8717052414f867a869f0fac379433788ca004a184c22702bd0af63c7851684b7052c08d800c828b05143dd800c83c7150446641cf82de362c1648c6082f7) (ReplayFast.packedGroup 6 0x185406b80150002003409580bb053e0aa4107800b04b200ca005c0030532002c20580d700020034095829b07aa185405d82a9053e083c02885e501e2005400880390896019c6e5801303c60edc397400b80060a6430a80d70002003409580bb05520a7c10780510bca1e3c14280f1002a31ac008846d056209d4033854100bd000e02c8027003a0054000800d00220ac400182970d621b9c00580230056046403382e3003e07dc2228127063e081c0b683031ba100ae00e80270006016400a82ad0415008e005801d004e000c14b86e7015600040068059002a004415887b9003e114412c401f823207c4033400b8006009c00e82970dd627dc3738603015600040068059002a08b418d800b08a20ff43dc81190836014c23d84f480170c6c026803106361ac40558c39001a0044158822d0232019c07082190a8245ec16c81af0d6a0b8c225844500260d8c25b866324ba19140b6801f00aa111409383630f921f2c31083bd0495000e013801d0002003401a800300b61bcc025811901261072001c003003a00d42938001001a016400a80110562009c116859b0c06008c08c886701760a7c03382190a82416402f800b0056004c7e88403083646a41fe866a805702ec015405f80220034225801300571e5403485e30681008e2a181450176008a001c035004e007402f86e70006101c2a1814501761bb414d81f88007007402f86e7006a149c000800d00b2005400882b1004e219c1da833f000600ac033cd5d1252049c6d9402b801a0ac4015811910ce166c29381f50a8246a42e4823880bf007401a80270002003402d86f30096057c08c841d16be07dc2ac82db0639016e013801d0e060fac2a180bb028900d601a8059804e0074116801500021b4c38c82dd0de6166c301848116de0c6c10f82150289015e113820a809b150c105404b8a86057a01ac01d002a0962013c04b003a0054000800d004e0ad401a86e7082a1d34303827101660bac0028779002607ec2258498806b0ad4013801d0002189c01a86e5050d00d600a8001001a1bcc36980350562004201ac6f30da6007400a8035002601348e7846304b10136369801d002a168420981d104b100d6013821b002a000400683c100f200d47e8841320b20824225806e806b1bcc3698027003a00548e782590a862302013c0010f310076000801d0f32009a019c0150002003416e811f0dde02ec1f54027803a0004006811f01760fbc011d0d70dd90076621822d047e0b0420a84170c0608441ab85690026147c1f64015803a00040138799004e007400a80990436008c379859f0d3618a424e8582804f005415d402381321b5436b805b075e14440268e8b015e004a00ec0150532026400e86f10dea1b542cf858d0d55007600a80c700e6097c746919900260f341444015802a09f43368252802b095c11680b8801315a434d85b680030204013803301e202e401980f10102009c02f824d002a00042f2802300120074137848f01fa09642358148804708f402f40098102017c00080150dce009c12683d70066008c010814908d6119c20884070012004c0cd8027049a00cc0408021029210e415a80f10b7617cc08b804f0dda0ed407f80bf015a0164150805709b6060401a807b050207743a3404f84d2021c01640218bca02ec010829b192209ba004c0f1043a079c237810d06190006040803301e2017c00a86e70002002400f86eb20a5007e02782d9064100260008067006602ac61c801500be008c1cf821d031a002427883b91436134416c838106310026013805f00ce008c019824d073e08740c69059033602042c78055002a1bac4fb86b1015630e408b8fd10a02162401a807b0e921f841cb810b036a46a2000c067002a017c011823d0002040c00f801d004e093401980ab1872020437380f1004608140ed886305e5000602f8027049a08f403380ff00661ac41eb85bb010217cc0118117017a08740cd90590002004c7e88447244e05c42808827050200d442687cb06021972000c19b01fe1ac407885bb022e0f042788001006206f43a384dd005a20dc07c82bf03024af414088270f962134004865c817b0e7c02f4067806602ac61c8081002a1bac373802700be09340788023041a084c2a1814900ce172405e80fd09ea17842bc40bd80a6013c8f7810b0d661f6a033c02700be093401980150046150c0a48541041a02ac61c80f10102163c8d480670196106c05e823d074100560198c43004e017c12683d7006603c4040858f0b7617cc01185e501820b7437793490da61b6426283eb0a3e11bc07f85b1002a004c0189059031e111c26e81810baa16fc14082af03fa2452060c027049a00cc83683f708d63f440a485390836024e14d82db07a9017e0198dcb010200cc06b878f050a1b9c37586ff049e354c07881ab0b6900ce040802701260ad411680b900be1bac373804b0066008c09e813708d2034c279832b054d017e0408027012608b405c82b5009600cc20b8013004604dc09e81412492034c207835700be1e8205cc5fd0cda171c07140938066008c09e81370102009c01280d30c1e103c06c805d0f420ad4924805f8b5e0b3a019c0270b92008c09e81410102009c2c7802501a6105c207860301b21b0c14182b50522084407d810903b500ae1f68013005600cc2018d828067)))) (q (q (ReplayFast.packedGroup 6 0x32077c46b001903b622f800c81cf04fc00640d3820a0032068c1010019033e07e800c8197034400640c781ee0032061c001048503061178190817f00040b240bd89a608a205dc09b062d00a62b98698802f00a400b40b98002162a05bc0010e5902d600087048167000436740af81361252056c001084102ae00085dc815300040c340a381361072050c6412309027e0008276813b1bc404dc0010455025600082fa81270f0423b408f87820ea2009c399002502261ce8012810f119c009408188b6004a03dc095002501de050801280e71724009406f8736004a034c5cd0025019e1f2801280cb0f9c009405f8112004a02dc4e9002501661dc801280af0bf40428a2c80ab23bc111405386b20214519405183160c8a027c9d70359013617a82d2809713640b34045800212ba01dc09901d900e61af82ee806b00042ed402f878e125c017837b000200440738241005e01bc01a88211f6e0044369826d1eae03ac9348368806b033c7ee826c80670eec8ca402f86c2021412083c700221c6401880cf092e01bc0bf82f71a1a15c4565801324c61fc430e83d701e500ae297800100560d4c93c82d504b21b8a015c00103d1009e7cb8917071a1ddc291851d08f2072c368930f0fda031419e4023813a0032010c22b0e890076000822b20c9006e1998608802b000416a400b80021532002c1490019000e11d80018002001400a829900361684001834920b21e0a000c005002a0a64001824d05120a5c0058001061202a40098463083a435c2ac401b800a005414b800306920264000900b083e46c42ac81ff02f208640af4015802a02d400180010e7d00560058003000a0d2400080df0c4e093415a874d006202dc372801a8017001437886d9060900160108023003a00542f2826f017e1564005800500021b9c01383b5056a13041bc860f00ca08c2013c2850579008e00e80150016001429380210dce1bfc26084bf00760a12010c031003a0054005800508c205dc37483b4803b0014621860f0dd61b9c002801d0046000c0558c3900020084294851707fa009c02b80a303f5009e002800b0596000401340218dd6001400582cb00020084013c9f7007200c435786bf04f61d92010c005003a035c001804501e20004010802d00ae416405181a48043001400180010116015a00ec00501ae000c02280ab187203c4000801d0042009c37588630a5200b4045804d00ad009e0028c4280430014010401d800a0074010c6e718850076002800b059602ac61c8001003a104443181d30636085c009837f18850076002879e802b001436c82b5002a09a405590d2802b009c0008003002a011436c800501e205e401081ff04321f6400e82b50c1e104420382dd091e013c8bb86ef05ca12349074027800600140788015008a05e400086d903fe086400e800b0aae00c430784630072004400985c11cf9008600e800b000a00041658057188602a400fc463002500763078003002a011436c80050002003400e801f0026028c047822700ae008408d402385c60a041398dda803f00741e080150006011436c800501e2000400f9059034a05e200fc00d216e07fc110811a803b000c00a80450db2000400e912b014607fc10c401d800200e4005800501e20034009801d1e42112c2478010803b004c018800106fe17041f48274802b0014078801d0aae0054307805100161b640018001001a007c00680110896004c89580a30431007e0288dc301ae1e3c142833f110200443d8844b0c9e004c0aa8bb50f5e1dc200ec60f000a035c2f280f1000200746e5861504b212041ae4015800a01dc00a401d800a00042364015801600146e1828501e200042038c6b08da155c231801108ae004a005c00501e2000c000824d050a1e3c06b85e5002a19bc203800b04d20c44635846d000600042288557247643041554015800609340cc800500060934170800b0db20014001824d01ae01443c7828500021bbc00a846d03c20cfc3dc847d01de020c113401580161b643778005000609340288001001a1c64008844b002644ac04d86d9000a000c12680d704d203c400085c90cf2028c0478219005a0b5c21e400b800a000c126878f050a0fec6e5400580060004363800300820004006860f00ba105420b840f049a0ad4002874d04e202cc05b809f0da600c400882b119a900161268005005e004c139850f0a1a33f468183c9071d000e00f80230dd61b9c00e87190016000c00a800100ba0ce40138013082e1054293800d096600e4008844b17be3c9c6818f171c8a080c0a98f06804f008c0058417082a000c02e8025003e1bac373801d0a4e44ac0f186c3097e0edc101868b0cf1008e00182ba803f002c001801f03061bc200fc003074600740058001082a103c122854b04ea270c25a845c803b002c00180150002003400e87090e460b9c3c6822f0db21bbc2cb84a9081e31ac10f8b87002100760058003002a007400f86eb0c06009402e8615081e09642958b73074e0c542b5401f803a1b6400180010246037c12e801f0bde075428b401f8016000c06f80b5003a3dfc00a800104a6037c12c8b7306b60754284401d8016000c15d87a100b9002e001829901ae1e3c142800b0dfe1b9c1d1400b80060a640058407050a0004635846d003a150c23e401d8006372a005c0030532) (q (ReplayFast.packedGroup 6 0xdc42164015810a005482c83348073000404d80db016500560428039000e00ac2fd832d002900e607a808520b217ec11b832d0aa643fc1a140199ed2208c3bb851b03be031405e400f807200040078fdd10461ddc07a851b010a00641d88041009607240ef404d81360a62025c0111fba20943b691130a36058c018807f00b6126a020c00f06a2003c7ee88231f2e1ddc0cd871f122e4c3c1c680c50151006601c800f033600ac020822d06a20062020c00104c60d4c0db4039801e3f744108fb70a3603d40188095013200e41998e1306a6001c5a68553086d00e6000809501321822007c085001e11341b9819b000200e4097400f804201040088001021a01b40cd81e1043a0214007833302fa012c19a80130826036c2258002801f0214010804100020dcc06d809b017e003c12c88ea80430004010404b821a01b40bf80851c2605f43c083350eda1a84018849f09ca4272020c041012a00043a24041812a000406d819b03c208740278003021a0104000804b00c202c407f80fd0c720132027c10d018a01b40e280850872039c04884530695003e000819b010a0cd4007868d04760f0c174404b8336078410e89af0872046c020817f038a0214027834b088a10fc0758fc90022115470a8e1b00960bec15b83351c3a1eac009857b0fc60e4c70b404f81060ff408880fe808b11241f8400d896219d400840038006003402e403f81be105c06b400d807e00dc12d800d00020a7c0224037807e048472f8db704b612e401b8e9d1cd21e242d48fea808b0a34126800a807f39ec000828f0516013c14f8e9d007e39a42d480450849013e70c800105160a3c72f8e9b046a1e2441b8cbd1cd10036494800c809b00fc00584550021011606f8e5f1d360dac2c38e93046a1e4442185f50ba60a7474e403f88ca26dc74086591d4900f60b78189037500be0838006801704cc33b8010800f00c40228147001600bc0088741104a444c3fc844700d2001c26f82f720ae17043b184ad10220f440b18489160200f2017c031000e01a417b8045028e137c026819b000208ec055802f0a6e208c4128f970ff200fc01e8b7d05924a842a980b5014e013a01fc045000e051c26f806905ee00bc29b88211fea000404a804d256e1c6c365804f003643ba017c001047602ac0058069010a01140a380070a3200f403e80db0d42404c1c6832e8017019401f8011005e05b4005805500d201140a38007088232544108e350216013a017c02f00b21b4c9344059808a01a401f80110566001c0cd800b043a0964741402f811a034c0408c1a80170114003819b001605b404683b3005e03e4040400b808a001c0cd8069070a145428781970a5a00fc0088147009a110464a88250ff2160402c84d10d4600c4951868d00161bca02cc03f00220114003819b070a145402f81470882325441087fd0a260d7c15c8197009a0eac02c861f085603840448c9f01f2021c06c841a80bf187431187ad009d00fe19b8069008a051c003803f01c2017c02a817f00d607ac7db88211ed200f438d804f0f8a00c2035c069010a0ccc84280ce80bf01140348147000e066c068835f022603e40b684431cf60dac749403f821201140a38007033600fc07c8443193e46b402a403f808a0134003819b00e208740cb835f00be000401f80cb00d610ba02fc07b00be10ba041c3fd020101c603b80f280d30c1c034800702d200f40b180b680d301140a380f500aa146c00384df03360394041402f805e044c6fb406580ee0432022c02300ae019403884bb000e191c026819b0a8a0004039806904760112034c07300d21c1411d861909ee26d40338c5c80cb01c400086c500ca1862038c07101de025c027805701d200c400384e508b205b41fe80a2822b000406d80ac80e3015c0188097009e001c0cf816d08a2001c0188097009e015c0cf816d089603a4026819b048e0004362811501ee30749158d2100e2108c892411589fa00bc08984cb1bed03a60018bf4814308ec09a4097809a0322003c097028e001c8c1804e80af01d400840078062025c0a38075000d010e2dd85c102a2095a003c0070b76008e00086c4800f010c3538057031e025c0a384ef15d6004402680230002416430c823b007a01b40d9808b02a20ba426b844b000e1a34074816c8087000402b8097028e13bc3a78d8b008605bc02681bf00931b1411d802d04ca0122003c6c50e0a001c2c8921b05920284016409780ae025c086410b8da60e44934861d0e0205b204bc4a70a5e008c07d804d0116025c0e7802d000208ec132805c819f0e1c02a403d958e021401e40c7818e033c252408380ae051c07a810b00aa08740628083103d008e011810d80021862085c0f50a4a0152084c16d011a10d2051c00101b6028a082c59d011d02f640b80bd0d1a0e340544103a2160042041c0e1028901ae02c806a807f001400680d1043900be089914e80230f1c251802f03c200441b0808301f23f7c25183c7005e07841b0808301f2065c00883550402040c0428acb03ca26a4192803e820700bc1bd8345024a0042080c08d086103fe08b933a8127045c04940fd822e045207dc117043d03e608b822681ef045c10c400d829e0032079c14d0019021e043800c81030204006407b80f6003203bc0770019017e02f800c81b7036c00640d981b2) (ReplayFast.packedGroup 5 0x1c0028015001a05d407b8c1d003308ec096400d800e31d40074007801e01d40188015001a02140078377019207340088237000a026c30d800707621b44013810f0699003601881c5001e0034277801900ea026c01285fb0476006c2a1809d0dea1a7c128824f03620f6200dc51d001e01d400885c1000a112c012809b09de1384293854500361a34372880b071a02b420c80dd03da142c1ff85a5124a1b1200dc09b0e0a468c0b1801a804f1474007807500221704002844b09c211441fe912500360e340b181a110150066006800f09de00f494481bf004a0122006c00f003202141b880c9004e002639080950852002489a84c701860032013c019000a0144018801108961704083810d000e01b48ae86fb0fde4b3a00cc005002a066c07b800f0262003c02b80050336005407b844b000600c400c83ad001e010422880348033001403c803109ca00540cd80f7001e021403a8011003211441a68459230610da002c00f2306000406d80050e66001a002c00f0002036c0778005015e31d2002c00101b6003c01c8029005e03bc013808f008e001201cc55f0ac60a4c01d402f801e03bc08a4027802a00bc007815b008601d400880ef01c2009c02540298002036c0078075002203bc021802f02b6005403b80550072001c00280e1009603c40148027804e0e3408a4029818e00a2025c085038e014402581c102d5009e00780750022021402781cd0d4a188c01386d110ea45e4018404f90ae3d5c6c8804e80ab003c077800f09760d92027c0850646245c1a1404b810a071c49680508087003c017815b010a010c02583588087003c021804b800203b406d822b2285010e01a8041a306003a01ac015010a0d3401883631e06435c003402f801e03bc0078c1d0002026c08a80db019a0a62014c0131939006e20c8261083900561af8197006a000400d8015013204ba00dc35f032e003c3909101226a025401480990616169200cc5470006112c25d40158cfe003e00a8cb7001d00560008107010a006c07a83b1002a00640b1802f002202d4012800101861b12017c09b004a006c07a8001001e00543238259013e1bd40ab868d02e60e3420f80db01f60db40dc808b0d09006e04281c3001e005401884d721ae001c00d801104b2010c01784a7089900be4f3868d01361bd200dc031010a070c86b80070da2072c00a84d706e61474017833321ea006c43a402f810a0dcc000860880373e5c3e180010036000411d8b7d22b2170a007c0150a3a003c042832707be000402080511e8200ba020c00f010a0102015c61b000d005600a8085001e0c9c1ef833b0056001c87f83230083))) (q (ReplayFast.packedGroup 4 0xb4003803780e6008420a840900020054086813b0066010a016c01d006e00f2014c021082a000411d8487056a009406e80d5002a114400f80090cfa00c4020861902760aac19987d7005213bc0c7808b005a12140d589250b4900a6028847500a5001e3238006802300a4008400980120042021c6470125010632390c0807f3ee4008403d81c6004201dc1a9002100e62298010806f19cc00840358c5a0042017c633002100762e380108033191c12c40178c8200cc08980fb1d4d001e01084150b4a001a00ac09b0002036c3a2400381f6000a009c23b00260a9415580170032093a001c015000500660238067023a00bc0d5401386be004a00bc0190456002a009c019006a08ec009803f05361864023922b011e002c0a88077082e03dc12d40138476093c11d804d003200d411d8135007e105c20682630536002c21980130922124c17440138026035406d8185047600fc023847f0032178c1788c21002e1a14045875d00c603dc162801d006d005e00b8192806b16642c9800a805f1a84082401d803a10ec01340298b4a42a2002c0050661009e002836e803b0014161401b800a09fa00ac43f0089003e133848104290036002827f021e0dba003c01d04b21bd2002c001001e001c0028015026203dc0a88618800f003c00391dd001e) (q (ReplayFast.packedGroup 3 0x9400a8009001600fc01a802f0b4a004426280b9239e00ec03780c100050026000823b0136121c00e809b004a001c00883d30989001e0068007004e008420a8001003e19f4004802a801b00a4000823b0042009420a84870059001e000823b0042168c01284150812005401c8451090e001c2af8033002e003c00c4009804a005400480310566006c368800c806f3c6c75b8f1d046a161c2c24027800208ec0108025082a121c013802d805a1b12013c0270053008420a80010476121c0128007006e008a013c029004a008420a8451003e002433e8031004e11d400d402980021b140108415000208ec24380250052) (ReplayFast.packedGroup 2 0x1180250002000c2d7800501421692002c09b004a001c37983d30175000e0038001004a026c001801308320ffc8d185a504761a3400a80730896227400482b3000a3b3432680a48013001c04d889d000200dc7918f251d72174c18982248007040c02b8001000e026c3a280d50ea6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35622 : (runProg 6 (evenMask 217) (s35622,get4 s35622 0) p35622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h84 h87 h88 h90 h91 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u94 := (R u30 Z1519 30)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,Z4852,Z775,Z775⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5861 u124 124),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2764,Z7018,Z2764,Z2764⟩⟩,⟨⟨(R Z166 u20 20),(R Z3962 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 Z1109 30),Z5038,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z334 87),Z4195,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1467 30),(R Z5186 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2310 45),(R Z6469 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,(R Z7626 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z521 43),Z4574,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1678,Z5499,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z6822 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z828,Z4893,Z828,Z828⟩,⟨(R (R u102 Z1995 102) u110 110),Z6008,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2792,(R Z7112 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u84 Z186 84),Z4032,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1194 87),(R Z5064 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2212 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7389 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z360,Z4329,Z360,Z360⟩,⟨(R Z1517 u94 94),Z5262,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6568 u64 64) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3304 126),(R Z7673 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z573,Z4676,Z573,Z573⟩,⟨Z1772,Z5721,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6895,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z926 90),Z4926,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2057,Z6076,Z2057,Z2057⟩,⟨(R u87 Z2832 87),(R (R Z7228 u88 88) u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z5138 u78 78),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u107 Z2233 107),(R Z6348 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3073 u64 64),(R Z7432 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z394,Z4365,Z394,Z394⟩,⟨(R u91 Z1599 91),(R Z5300 u124 124),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨Z2480,(R Z6708 u64 64),Z2480,Z2480⟩,⟨Z3333,(R Z7756 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z617 u92 92),Z4744,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1837,Z5749,Z1837,Z1837⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1065 u23 23),Z5003,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2085,Z6140,Z2085,Z2085⟩,⟨(R Z2865 u64 64),(R Z7303 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z300,(R Z4150 u78 78),Z300,Z300⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5159 u78 78),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2250 43),Z6424,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3150 109),(R (R Z7525 u83 83) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z455,(R Z4542 u124 124),Z455,Z455⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5469,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2507 113),(R Z6772 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3401,(R Z7852 u64 64),Z3401,Z3401⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨Z1876,Z5778,Z1876,Z1876⟩,⟨(R u113 Z2712 113),Z6968,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z810,Z4858,Z810,Z810⟩,⟨(R u102 Z1973 102),Z5956,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u126 Z2771 126),Z7028,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z174,(R Z3980 u78 78),Z174,Z174⟩,⟨(R u30 Z1115 30),Z5043,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2175,(R Z6252 u16 16),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨Z1492,Z5211,Z1492,Z1492⟩,⟨(R u109 Z2321 109),(R Z6478 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3246,(R (R Z7645 u88 88) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z542 107),(R Z4580 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5505,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2020,Z6032,Z2020,Z2020⟩,⟨(R Z2810 u23 23),(R Z7173 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5069 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2219 43),Z6298,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3007 43),(R (R Z7396 u16 16) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z369,Z4333,Z369,Z369⟩,⟨(R u30 Z1527 30),Z5267,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6648,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3315 u124 124),(R (R Z7677 u64 64) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4692,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1781,Z5733,Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z6911,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4933,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨Z2841,(R Z7251 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z258,Z4108,Z258,Z258⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5143 u78 78),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u107 Z2237 107),(R Z6376 u83 83),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3078 u64 64),Z7468,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4518,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1604 91),Z5454,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R Z2484 u110 110),(R Z6719 u88 88),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3352,(R Z7822 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z627 45),Z4750,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1849,Z5756,Z1849,Z1849⟩,⟨(R u84 Z2664 84),Z6944,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),Z5008,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z2089 102),Z6160,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2871,(R (R Z7314 u16 16) u83 83),Z2871,Z2871⟩⟩,⟨⟨Z307,(R Z4164 u78 78),Z307,Z307⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5164 u78 78),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6432,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3189 126),(R Z7571 u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z472,Z4551,Z472,Z472⟩,⟨(R u30 Z1626 30),Z5475,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2512 113),(R Z6777 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨(R Z748 u16 16),(R Z4781 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1884,(R Z5783 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,Z4863,Z820,Z820⟩,⟨(R u102 Z1981 102),(R Z5976 u83 83),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u126 Z2775 126),(R Z7036 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z178,Z4008,Z178,Z178⟩,⟨Z1140,(R Z5048 u124 124),Z1140,Z1140⟩,⟨Z2195,(R Z6268 u16 16),Z2195,Z2195⟩,⟨Z2960,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u87 Z345 87),Z4228,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u109 Z2325 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,(R (R (R Z7651 u64 64) u88 88) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u107 Z551 107),(R Z4612 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1746,Z5711,Z1746,Z1746⟩,⟨(R u113 Z2550 113),Z6863,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2044,Z6044,Z2044,Z2044⟩,⟨Z2819,(R Z7182 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,(R Z5092 u78 78),Z1217,Z1217⟩,⟨(R u43 Z2224 43),(R Z6312 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7419,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z378 u16 16),Z4350,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),Z5272,(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨Z2446,Z6665,Z2446,Z2446⟩,⟨Z3320,(R Z7682 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z596,(R Z4712 u124 124),Z596,Z596⟩,⟨(R u43 Z1801 43),Z5738,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z6919 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),Z4957,(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92)⟩,⟨(R u102 Z2077 102),(R Z6100 u64 64),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2847,Z7280,Z2847,Z2847⟩⟩,⟨⟨Z276,(R Z4122 u78 78),Z276,Z276⟩,⟨(R u90 Z1290 90),(R Z5148 u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2241 107),(R Z6392 u83 83),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R Z7478 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4530,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1608,Z5459,Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z6730 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u109 Z657 109),(R Z4758 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,Z5768,Z1858,Z1858⟩,⟨(R Z2675 u124 124),(R Z6959 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3612⟩⟩,⟨⟨⟨Z148,Z3880,Z148,Z148⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z2093,(R Z6186 u88 88),Z2093,Z2093⟩,⟨Z2880,(R Z7328 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R Z323 u23 23),(R Z4172 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R Z5175 u78 78) u124 124),(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R u91 (R Z1410 u83 83) 91) u92 92)⟩,⟨(R u107 Z2277 107),Z6442,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7576 u88 88),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u90 Z495 90),Z4555,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5480,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6789,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩,⟨⟨Z752,Z4804,Z752,Z752⟩,⟨Z1888,Z5838,Z1888,Z1888⟩,⟨Z2731,(R Z6977 u88 88),Z2731,Z2731⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z824 u78 78),Z4883,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R u102 Z1990 102) u110 110),Z6000,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u102 Z2779 102),(R Z7062 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z182,Z4012,Z182,Z182⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5055 u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2203 u110 110),(R Z6278 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z2978 126),(R Z7383 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z354,(R Z4244 u124 124),Z354,Z354⟩,⟨(R Z1513 u94 94),Z5221,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6545 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3293 126),(R Z7668 u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4660,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u102 Z1768 102),Z5716,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z4917 u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2049,Z6052,Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R Z7186 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4082,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z5097 u78 78),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u107 Z2228 107),Z6334,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3054,(R Z7428 u88 88),Z3054,Z3054⟩⟩,⟨⟨Z384,Z4355,Z384,Z384⟩,⟨Z1582,Z5284,Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),Z6677,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7687 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z612 u92 92),(R Z4733 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1819 107),Z5743,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2626 u83 83),(R Z6928 u16 16),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z4962,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z2081,(R Z6114 u83 83),Z2081,Z2081⟩,⟨Z2856,(R Z7291 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u102 Z286 102),(R Z4131 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1341 90),(R Z5153 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2246 43),Z6406,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7505 u83 83) u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4537,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1612 87),Z5464,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2499 49),(R Z6747 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3388,Z7843,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z664 109),(R Z4763 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1863,Z5773,Z1863,Z1863⟩,⟨(R u49 Z2693 49),Z6964,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z3884,Z159,Z159⟩,⟨(R u30 Z1100 30),(R Z5018 u124 124),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6220,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u88 88),(R (R Z7335 u16 16) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z330,(R (R Z4180 u78 78) u124 124),Z330,Z330⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R Z5180 u78 78) u124 124),(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2306 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3232 u64 64),(R Z7617 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4568,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5494,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2521 113),Z6812,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨Z761,(R Z4810 u124 124),Z761,Z761⟩,⟨(R u45 Z1905 45),(R Z5854 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2759 u38 38) u62 62),(R (R Z6981 u64 64) u88 88),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z4853,Z776,Z776⟩,⟨(R u109 Z1931 109),(R Z5867 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7021 u64 64),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R Z167 u20 20),Z3976,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1110 30),(R Z5039 u124 124),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2911 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z335,Z4209,Z335,Z335⟩,⟨(R u30 Z1468 30),(R (R Z5187 u78 78) u124 124),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2311 45),(R Z6470 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3238,Z7628,Z3238,Z3238⟩⟩,⟨⟨(R u43 Z525 43),Z4575,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5500 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6823 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R Z4895 u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2008,Z6012,Z2008,Z2008⟩,⟨Z2795,(R Z7113 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u84 Z187 84),Z4036,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R Z5066 u78 78),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R (R Z7391 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z363,Z4330,Z363,Z363⟩,⟨Z1518,Z5263,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6608,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3305 126),(R Z7674 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨(R u102 Z1774 102),(R Z5722 u124 124),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2575,(R Z6900 u64 64),Z2575,Z2575⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z927 90),Z4927,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2058,Z6080,Z2058,Z2058⟩,⟨(R u87 Z2833 87),(R Z7230 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5139 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2234 107),(R Z6350 u83 83),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3074 u64 64),(R (R Z7433 u64 64) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z397,Z4368,Z397,Z397⟩,⟨(R u87 Z1600 87),Z5303,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2481,Z6713,Z2481,Z2481⟩,⟨Z3339,(R (R Z7758 u64 64) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨Z1841,(R Z5751 u124 124),Z1841,Z1841⟩,⟨(R Z2652 u20 20),Z6941,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),Z5005,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z2086 102),Z6148,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2866 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z302,(R Z4152 u78 78),Z302,Z302⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5160 u78 78),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2251 43),Z6426,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),(R Z7567 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z459,(R Z4544 u124 124),Z459,Z459⟩,⟨(R u91 Z1617 91),(R Z5470 u124 124),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2508 113),(R Z6773 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3403⟩,⟨⟨Z741,Z4773,Z741,Z741⟩,⟨Z1877,Z5779,Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6969,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,Z4859,Z811,Z811⟩,⟨(R u102 Z1975 102),Z5960,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2772 102),(R Z7030 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u84 Z175 84),Z3989,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1127,(R Z5044 u124 124),Z1127,Z1127⟩,⟨Z2176,(R (R Z6254 u16 16) u92 92),Z2176,Z2176⟩,⟨Z2942,(R (R Z7357 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z342 87),Z4214,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1503,Z5212,Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z6480 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3252,(R (R Z7646 u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R u107 Z545 107),Z4588,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5507 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6833,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2021,(R Z6038 u16 16),Z2021,Z2021⟩,⟨Z2815,(R Z7175 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R Z5070 u78 78) u124 124),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R u43 Z2221 43),Z6300,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R (R Z7397 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z372,Z4341,Z372,Z372⟩,⟨(R u30 Z1533 30),Z5268,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6654,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R Z7678 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),Z4696,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1784,Z5734,Z1784,Z1784⟩,⟨(R u49 Z2590 49),Z6913,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4934 u124 124),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2068,Z6092,Z2068,Z2068⟩,⟨Z2843,(R Z7254 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z261,(R Z4112 u124 124),Z261,Z261⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5144 u78 78),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u107 Z2238 107),(R Z6380 u83 83),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z7475,Z3105,Z3105⟩⟩,⟨⟨(R Z403 u88 88),Z4520,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1605 91),Z5455,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R Z2485 u110 110),Z6725,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3355,(R Z7831 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u45 Z628 45),(R Z4751 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨(R u84 Z2667 84),(R Z6945 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3602⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3866,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u87 Z1083 87),(R Z5009 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z2090 102),(R Z6168 u64 64),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2874,(R (R Z7320 u16 16) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z309,(R Z4166 u78 78),Z309,Z309⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u92 92),(R Z5172 u78 78),(R (R u91 (R Z1407 u83 83) 91) u92 92),(R (R u91 (R Z1407 u83 83) 91) u92 92)⟩,⟨(R u107 Z2272 107),Z6434,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3195 126),(R Z7572 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z477,Z4552,Z477,Z477⟩,⟨(R u30 Z1627 30),Z5476,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2513 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨(R Z749 u16 16),Z4783,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1885,Z5785,Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z6974 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,Z4864,Z821,Z821⟩,⟨(R u102 Z1982 102),Z5978,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u102 Z2776 102),Z7047,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u84 Z179 84),Z4009,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5050,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2196,(R Z6269 u16 16),Z2196,Z2196⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7371 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u87 Z346 87),Z4232,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1507,Z5217,Z1507,Z1507⟩,⟨(R u109 Z2326 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3262,(R Z7661 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4620,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1752 u38 38),Z5712,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u113 Z2551 113),Z6870,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z4914 u78 78),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2046,(R Z6046 u83 83),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R Z7183 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z225 65),Z4079,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1221,(R Z5093 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2225 43),Z6320,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),(R Z7422 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z379 u16 16),Z4351,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1572,Z5273,Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z6666,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3321,(R Z7683 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z602,Z4718,Z602,Z602⟩,⟨Z1807,Z5739,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z4959,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨(R u102 Z2078 102),(R Z6106 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2850,Z7281,Z2850,Z2850⟩⟩,⟨⟨(R u102 Z277 102),(R Z4124 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u91 Z1292 91),(R Z5150 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2243 43),(R (R Z6400 u64 64) u83 83),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7482 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4532,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5460,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2492 49),(R Z6732 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3375,Z7837,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z659 109),(R Z4759 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1859,Z5769,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6960,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3613⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,⟨(R u30 Z1097 30),Z5015,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2094,Z6208,Z2094,Z2094⟩,⟨Z2883,(R (R Z7331 u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z326 u23 23),(R Z4174 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u92 92),(R Z5177 u78 78),(R (R u91 (R Z1411 u83 83) 91) u92 92),(R (R u91 (R Z1411 u83 83) 91) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6446 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7577 u64 64) u88 88),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u90 Z499 90),Z4556,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1661,Z5488,Z1661,Z1661⟩,⟨(R u113 Z2517 113),(R (R Z6794 u83 83) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩,⟨⟨Z753,Z4807,Z753,Z753⟩,⟨Z1889,Z5839,Z1889,Z1889⟩,⟨Z2734,(R Z6978 u88 88),Z2734,Z2734⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),Z4889,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R u102 Z1991 102) u110 110),Z6005,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z7063 u16 16),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u84 Z183 84),Z4024,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1188 87),(R Z5058 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2204 u110 110),(R Z6280 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7384 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z356,Z4325,Z356,Z356⟩,⟨(R Z1514 u94 94),Z5258,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2333 45),(R Z6546 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u126 Z3294 126),(R Z7669 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z565,(R Z4664 u124 124),Z565,Z565⟩,⟨(R u102 Z1769 102),Z5718,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2555 113),(R Z6877 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z4918 u78 78) u124 124),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2054,(R Z6054 u88 88),Z2054,Z2054⟩,⟨(R u87 Z2828 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1227 u20 20),(R Z5098 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2229 107),Z6336,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3056,(R Z7429 u88 88),Z3056,Z3056⟩⟩,⟨⟨Z386,Z4356,Z386,Z386⟩,⟨Z1588,Z5292,Z1588,Z1588⟩,⟨(R (R Z2460 u16 16) u64 64),Z6680,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3326,(R Z7691 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z614 u92 92),Z4736,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5744 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z6933,Z2628,Z2628⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R Z4963 u124 124),Z1042,Z1042⟩,⟨Z2082,Z6118,Z2082,Z2082⟩,⟨Z2859,(R Z7294 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z289 102),(R Z4132 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1342 90),(R (R Z5154 u78 78) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2247 43),(R Z6410 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z7506 u83 83) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4538,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1613 87),Z5466,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2501 49),Z6758,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3392,(R Z7845 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z665 u78 78),(R Z4764 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1866,Z5774,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z6965,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3619⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1103 30),Z5020,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2891 u88 88),(R (R Z7337 u16 16) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z331,(R Z4186 u78 78),Z331,Z331⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),(R Z5182 u78 78),(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2307 45),(R Z6464 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3234 u64 64),Z7619,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R (R Z1675 u88 88) u94 94),Z5495,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2523 49),Z6814,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨Z772,Z4812,Z772,Z772⟩,⟨(R Z1913 u38 38),Z5856,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R (R Z2760 u38 38) u62 62),(R (R Z7000 u64 64) u92 92),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z4855,Z808,Z808⟩,⟨(R u102 Z1970 102),(R Z5870 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u126 Z2769 126),Z7022,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z172,(R Z3978 u78 78),Z172,Z172⟩,⟨(R u30 Z1112 30),Z5041,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6246 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4210,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1471 30),(R Z5189 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2312 45),(R Z6474 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7629 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u43 Z530 43),Z4576,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5502,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6824 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4897,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2017,Z6016,Z2017,Z2017⟩,⟨Z2801,(R (R Z7117 u64 64) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z189,(R Z4040 u124 124),Z189,Z189⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R Z5067 u78 78),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R u43 Z2214 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3002 43),(R Z7392 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z365,Z4331,Z365,Z365⟩,⟨(R u30 Z1521 30),Z5264,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6628 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3306 126),(R Z7675 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4680,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u102 Z1775 102),Z5724,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2576 49),Z6904,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z4930,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z2059,Z6084,Z2059,Z2059⟩,⟨Z2834,(R Z7232 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R Z1279 u26 26),(R Z5141 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2235 107),(R (R Z6356 u83 83) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3075 u64 64),(R Z7447 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z400 u88 88),Z4514,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1601,Z5309,Z1601,Z1601⟩,⟨(R Z2482 u110 110),(R Z6715 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3341,Z7818,Z3341,Z3341⟩⟩,⟨⟨(R u45 Z622 45),Z4747,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1844,Z5754,Z1844,Z1844⟩,⟨Z2660,Z6942,Z2660,Z2660⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),Z5006,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z2087 102),Z6152,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2867,(R (R (R Z7308 u16 16) u83 83) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z304,(R Z4154 u78 78),Z304,Z304⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5161 u78 78),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2252 43),Z6428,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3185 126),(R (R Z7568 u88 88) u92 92),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z466,Z4549,Z466,Z466⟩,⟨(R u87 Z1618 87),Z5472,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2509 113),(R Z6775 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨(R Z746 u16 16),Z4774,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R Z5780 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R Z6970 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z812,Z4861,Z812,Z812⟩,⟨(R u102 Z1976 102),(R Z5966 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2773,Z7032,Z2773,Z2773⟩⟩,⟨⟨Z176,Z4006,Z176,Z176⟩,⟨Z1128,Z5046,Z1128,Z1128⟩,⟨Z2177,(R (R Z6256 u16 16) u92 92),Z2177,Z2177⟩,⟨Z2946,(R (R Z7358 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z343 87),Z4216,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1504,Z5213,Z1504,Z1504⟩,⟨(R u109 Z2323 109),(R Z6484 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R (R Z7648 u88 88) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1731,Z5708,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6842 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2022,(R Z6040 u16 16),Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R (R Z7176 u16 16) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z201 1),Z4056,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1215,(R Z5072 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2222 43),(R Z6302 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7411 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z375 u16 16),Z4344,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 (R Z1540 u26 26) 30),Z5270,(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6660,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,(R Z7679 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R Z4700 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5735 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z6916 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1031 84),Z4955,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2069,Z6096,Z2069,Z2069⟩,⟨Z2844,Z7278,Z2844,Z2844⟩⟩,⟨⟨(R Z270 u38 38),Z4118,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1286 90),(R (R Z5145 u78 78) u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2239 107),(R Z6384 u83 83),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),Z7476,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z404 u88 88),Z4526,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u87 Z1606 87),Z5457,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2486,Z6726,Z2486,Z2486⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩,⟨⟨(R u45 Z631 45),(R Z4753 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1853,(R Z5758 u124 124),Z1853,Z1853⟩,⟨(R u84 Z2670 84),(R Z6946 u83 83),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3608⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u87 Z1084 87),Z5011,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u102 Z2091 102),(R Z6170 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2877,(R (R Z7322 u16 16) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z315,(R Z4168 u78 78),Z315,Z315⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u92 92),(R Z5173 u78 78),(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R u91 (R Z1408 u83 83) 91) u92 92)⟩,⟨(R u107 Z2273 107),Z6438,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7573 u88 88),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z483 u26 26),Z4553,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1630,Z5477,Z1630,Z1630⟩,⟨(R u113 Z2514 113),(R Z6781 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩,⟨⟨Z750,Z4802,Z750,Z750⟩,⟨Z1886,(R Z5787 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z6975 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,(R Z4865 u124 124),Z822,Z822⟩,⟨(R u102 Z1985 102),Z5980,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7056 u16 16) u88 88),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z180,Z4010,Z180,Z180⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5051 u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2201,(R Z6271 u16 16),Z2201,Z2201⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7376 u16 16) u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z348,Z4236,Z348,Z348⟩,⟨Z1509,Z5218,Z1509,Z1509⟩,⟨(R u109 Z2327 109),Z6508,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,(R (R Z7666 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u107 Z556 107),Z4652,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1754 u38 38),Z5713,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2552 113),Z6871,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z4915 u78 78),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2047,(R Z6048 u83 83),Z2047,Z2047⟩,⟨Z2821,(R Z7184 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5095 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u107 Z2226 107),Z6328,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7424 u88 88) u92 92),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z380,Z4352,Z380,Z380⟩,⟨Z1575,(R Z5274 u124 124),Z1575,Z1575⟩,⟨(R Z2457 u16 16),(R Z6669 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,(R (R Z7684 u64 64) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z604,Z4720,Z604,Z604⟩,⟨(R u107 Z1815 107),(R Z5740 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),Z4960,(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨(R u102 Z2079 102),(R Z6108 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2852,(R Z7282 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u102 Z283 102),(R Z4129 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u91 Z1293 91),(R Z5151 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2244 43),(R Z6402 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7485 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4534,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1610 91),(R Z5461 u124 124),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2495 49),(R Z6736 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,(R Z7841 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z660 109),(R Z4761 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1861,Z5770,Z1861,Z1861⟩,⟨(R u49 Z2688 49),(R Z6961 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3614⟩⟩,⟨⟨⟨Z154,Z3882,Z154,Z154⟩,⟨Z1098,Z5016,Z1098,Z1098⟩,⟨Z2095,Z6209,Z2095,Z2095⟩,⟨(R Z2888 u88 88),(R (R Z7332 u16 16) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z328,(R Z4176 u78 78),Z328,Z328⟩,⟨(R u91 (R Z1412 u83 83) 91),(R Z5178 u78 78),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u45 Z2300 45),(R Z6450 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7593 u92 92),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u90 Z501 90),Z4564,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5489,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6800 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨Z755,Z4808,Z755,Z755⟩,⟨Z1890,Z5843,Z1890,Z1890⟩,⟨(R Z2756 u62 62),(R Z6979 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z4890,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R u102 Z1993 102) u110 110),Z6006,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2787,(R Z7064 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u84 Z184 84),Z4026,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1189 87),(R Z5062 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2205,(R Z6284 u16 16),Z2205,Z2205⟩,⟨(R u126 Z2989 126),(R Z7385 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨(R Z1515 u94 94),Z5259,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6548 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3298,(R Z7670 u88 88),Z3298,Z3298⟩⟩,⟨⟨Z567,Z4672,Z567,Z567⟩,⟨(R u102 Z1770 102),Z5719,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2556 113),(R Z6885 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4920 u78 78),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2055,(R Z6056 u88 88),Z2055,Z2055⟩,⟨(R u87 Z2829 87),(R Z7215 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4084,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5099 u78 78) u124 124),Z1254,Z1254⟩,⟨(R u107 Z2230 107),Z6340,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3061,(R Z7430 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z390,(R Z4357 u124 124),Z390,Z390⟩,⟨(R (R Z1593 u23 23) u27 27),Z5298,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨Z2478,Z6692,Z2478,Z2478⟩,⟨Z3327,(R (R Z7747 u64 64) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z615 u92 92),Z4740,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1828 107),Z5746,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R Z6934 u88 88),Z2633,Z2633⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u23 23),Z4965,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2083,(R Z6124 u88 88),Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R (R Z7295 u16 16) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4146 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 Z1343 90),(R Z5156 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2248 43),Z6418,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3145 109),(R (R Z7507 u83 83) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z443 65),Z4539,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨(R u49 Z2505 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,(R Z7847 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4765 u78 78) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1873,Z5775,Z1873,Z1873⟩,⟨(R u49 Z2700 49),Z6966,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1104 30),Z5025,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2892 u88 88),(R (R Z7338 u16 16) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4188 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u27 27),(R Z5183 u78 78),(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R (R Z1437 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2308 45),(R Z6466 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u64 64),(R Z7622 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4572,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5496 u124 124),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z773,Z4849,Z773,Z773⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5857 u124 124),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u126 Z2762 126),Z7016,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,(R Z4856 u124 124),Z809,Z809⟩,⟨(R u102 Z1972 102),Z5954,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2770 102),Z7027,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u84 Z173 84),(R Z3979 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 Z1113 30),Z5042,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2155,(R (R Z6248 u16 16) u88 88),Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4211,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1475 30),(R (R Z5191 u78 78) u124 124),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2320 109),(R Z6476 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3244,(R Z7637 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R Z533 u27 27),(R Z4578 u124 124),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5503 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6825 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4902 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨Z2804,(R Z7166 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z194,(R Z4050 u78 78),Z194,Z194⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R Z5068 u78 78),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨(R u43 Z2216 43),(R Z6296 u83 83),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3005 43),(R (R Z7394 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z366,Z4332,Z366,Z366⟩,⟨(R u30 Z1522 30),(R Z5265 u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6640,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3310,(R Z7676 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R Z587 u16 16),(R Z4684 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u102 Z1776 102),Z5732,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2579 49),(R Z6905 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4931,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z2066,Z6086,Z2066,Z2066⟩,⟨Z2840,(R Z7234 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z249,Z4106,Z249,Z249⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z5142 u78 78),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u107 Z2236 107),(R (R Z6364 u83 83) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3077 u64 64),(R (R Z7452 u64 64) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z401,Z4516,Z401,Z401⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5311 u124 124),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R Z2483 u110 110),Z6718,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩,⟨⟨(R u45 Z625 45),(R Z4748 u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1847,Z5755,Z1847,Z1847⟩,⟨(R u84 Z2661 84),Z6943,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),Z5007,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z2088 102),Z6156,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2869,(R (R (R Z7310 u16 16) u83 83) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z305,(R Z4156 u78 78),Z305,Z305⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5162 u78 78) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2269 107),Z6430,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3186 126),(R Z7570 u88 88),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z470,Z4550,Z470,Z470⟩,⟨Z1625,Z5474,Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R Z6776 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3428⟩,⟨⟨(R Z747 u16 16),Z4778,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1882,Z5782,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z6971 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z813,Z4862,Z813,Z813⟩,⟨(R u102 Z1979 102),Z5972,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R Z7033 u64 64),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u84 Z177 84),Z4007,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1131,Z5047,Z1131,Z1131⟩,⟨Z2178,(R Z6266 u16 16),Z2178,Z2178⟩,⟨Z2949,(R (R Z7360 u16 16) u92 92),Z2949,Z2949⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨(R u109 Z2324 109),(R Z6486 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,(R (R Z7649 u88 88) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4604,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1745,Z5710,Z1745,Z1745⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2043,Z6042,Z2043,Z2043⟩,⟨Z2818,(R Z7181 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z206 1),Z4077,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1216,(R Z5091 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2223 43),(R Z6304 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z7417,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z377 u16 16),Z4349,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),Z5271,(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,⟨Z3319,(R (R Z7681 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z592,Z4708,Z592,Z592⟩,⟨(R u43 Z1793 43),Z5737,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R Z6917 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),Z4956,(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92)⟩,⟨(R u102 Z2076 102),(R Z6098 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,Z7279,Z2846,Z2846⟩⟩,⟨⟨(R Z272 u38 38),Z4120,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1287 90),(R Z5147 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2240 107),(R Z6388 u83 83),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3119 45),Z7477,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z405 u88 88),Z4528,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u87 Z1607 87),Z5458,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),Z6727,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R u45 Z634 45),(R Z4757 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1856,Z5760,Z1856,Z1856⟩,⟨(R u84 Z2673 84),(R (R Z6947 u83 83) u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3609⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨Z1093,Z5012,Z1093,Z1093⟩,⟨Z2092,Z6182,Z2092,Z2092⟩,⟨Z2878,(R Z7326 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z318,(R Z4170 u78 78),Z318,Z318⟩,⟨(R (R u91 Z1409 91) u92 92),(R Z5174 u78 78),(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u107 Z2275 107),Z6440,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7574 u88 88),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u90 Z488 90),Z4554,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u30 Z1636 30),(R Z5478 u124 124),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3436⟩,⟨⟨Z751,Z4803,Z751,Z751⟩,⟨Z1887,Z5802,Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z6976 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z4867,Z823,Z823⟩,⟨(R u102 Z1988 102),(R Z5982 u88 88),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u126 Z2778 126),(R Z7061 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4011,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5053,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2202 u110 110),(R Z6274 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7380 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z353,Z4240,Z353,Z353⟩,⟨Z1510,(R Z5219 u124 124),Z1510,Z1510⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6540 u92 92),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3292 126),(R Z7667 u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4656,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1756 u38 38),(R Z5714 u124 124),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2553 113),Z6872,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R Z4916 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨(R u87 Z2822 87),(R Z7185 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5096 u78 78),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u107 Z2227 107),Z6332,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7427 u88 88),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z381,Z4353,Z381,Z381⟩,⟨Z1576,Z5276,Z1576,Z1576⟩,⟨(R (R Z2458 u16 16) u64 64),Z6676,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,(R (R Z7686 u64 64) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4728 u124 124),Z609,Z609⟩,⟨(R u107 Z1818 107),Z5742,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z6926 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),Z4961,(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92)⟩,⟨Z2080,Z6112,Z2080,Z2080⟩,⟨Z2853,(R Z7286 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z285,(R Z4130 u78 78),Z285,Z285⟩,⟨Z1299,(R Z5152 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2245 43),(R Z6404 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7488 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z429,Z4536,Z429,Z429⟩,⟨(R u91 Z1611 91),Z5463,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2496 49),Z6742,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3384,(R Z7842 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u109 Z663 109),(R Z4762 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1862,(R Z5771 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2692 49),Z6963,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3616⟩⟩,⟨⟨⟨Z156,Z3883,Z156,Z156⟩,⟨Z1099,Z5017,Z1099,Z1099⟩,⟨Z2100,Z6210,Z2100,Z2100⟩,⟨(R Z2889 u88 88),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4178 u78 78) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1432,(R Z5179 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2301 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z7614,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z505 90),Z4566,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5493,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2520 113),(R Z6806 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3452⟩,⟨⟨Z758,Z4809,Z758,Z758⟩,⟨(R u45 Z1904 45),Z5853,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2757 u38 38),(R Z6980 u88 88),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),(R Z4891 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R u102 Z1994 102) u110 110),Z6007,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2789,(R (R Z7067 u16 16) u64 64),Z2789,Z2789⟩⟩,⟨⟨Z185,Z4028,Z185,Z185⟩,⟨(R u87 Z1190 87),(R Z5063 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2206 u110 110),(R Z6288 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7387 u16 16) u64 64),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z359,Z4328,Z359,Z359⟩,⟨(R Z1516 u94 94),Z5261,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3300,(R (R Z7672 u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨Z568,Z4674,Z568,Z568⟩,⟨Z1771,Z5720,Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z6889 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4922,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨(R u87 Z2831 87),Z7223,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5101 u78 78),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2232 107),(R Z6346 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3067,(R Z7431 u88 88),Z3067,Z3067⟩⟩,⟨⟨Z392,(R Z4360 u124 124),Z392,Z392⟩,⟨(R (R Z1594 u23 23) u27 27),Z5299,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2479,Z6696,Z2479,Z2479⟩,⟨Z3328,(R Z7752 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z616 u92 92),Z4741,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1830 107),(R Z5747 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2636,(R Z6936 u92 92),Z2636,Z2636⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1064 u23 23),Z5002,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2084,(R Z6132 u92 92),Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R Z7301 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4148 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1353 90),(R Z5158 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2249 43),Z6422,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7511 u64 64) u83 83) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z449 65),Z4540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5468,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2506 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7850 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R Z693 u16 16),(R Z4767 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1875,(R Z5776 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2708 113),Z6967,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3930,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u30 Z1106 30),Z5036,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6240 u16 16) u83 83),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2898 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z333,Z4193,Z333,Z333⟩,⟨Z1466,(R (R Z5184 u78 78) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R Z6468 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3236 u64 64),Z7623,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4573,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5498,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨Z774,Z4850,Z774,Z774⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5859,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u102 Z2763 102),Z7017,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35622 ok35622)
