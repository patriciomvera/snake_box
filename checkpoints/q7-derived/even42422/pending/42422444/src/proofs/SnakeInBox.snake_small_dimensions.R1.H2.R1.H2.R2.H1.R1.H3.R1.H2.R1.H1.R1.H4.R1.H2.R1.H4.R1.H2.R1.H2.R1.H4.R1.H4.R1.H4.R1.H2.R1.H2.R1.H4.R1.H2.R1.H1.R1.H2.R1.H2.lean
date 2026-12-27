import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s24727 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 747682209196195866) (lf 1138821) (lf 1138821)) (node (lf 1378133375436881971) (lf 1062960569982205972) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1745053) (lf 3342667)) (node (node (lf 113809185431691) (lf 9224479997138087886856) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548349) (lf 9224263834251578359834) (lf 1548349) (lf 1548349)) (lf 139654084772014) (lf 954852740864573456)) (node (node (lf 15944730714125) (lf 9224254819355742208012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 1107976775717503014) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69827377979483) (lf 837765199141748782)) (node (node (lf 1342104577880981547) (lf 738675003700232212) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965201) (lf 1062960569982206002) (lf 7583965201) (lf 7583965201)) (lf 3490065) (lf 9150359758868735950864))) (node (node (node (lf 40134926082057) (lf 137447141163041) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036538020) (lf 738675004639838234) (lf 134153036538020) (lf 134153036538020)) (lf 1925315) (lf 3473761)) (node (node (lf 79724190736521) (lf 1062926485121302540) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 747687701452734500) (lf 16980091061) (lf 16980091061)) (lf 16577880275) (lf 783715955829489692)) (node (node (lf 270367) (lf 747675606019375118) (lf 270367) (lf 270367)) (node (lf 13490495625) (lf 9076861025044543668262) (lf 13490495625) (lf 13490495625)) (lf 68727732084845) (lf 1080962877555081268)) (node (node (lf 130304007577765) (lf 891802890870751252) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623764) (lf 7748542345840383574084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227941) (lf 6862999530218191224862))) (node (node (node (lf 13624254603) (lf 891787497707831304) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 9002758790178584969242) (lf 1515577) (lf 1515577)) (lf 1941739) (lf 3277173)) (node (node (lf 5704491029) (lf 7453223273088327909388) (lf 5704491029) (lf 5704491029)) (node (lf 12819292319) (lf 945846087204618276) (lf 12819292319) (lf 12819292319)) (lf 1135041812513849524) (lf 837759151492251678)) (node (node (lf 810742502000967812) (lf 738668407570071566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551710733) (lf 1126007667169984554) (lf 59928551710733) (lf 59928551710733)) (lf 1139548161054703804) (lf 1135009371618508858)) (node (node (lf 34637770743823) (lf 1125991174495322132) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120901719) (lf 9076861042636729712710) (lf 8120901719) (lf 8120901719)) (lf 3227955) (lf 8855256905078282829868))) (node (node (node (lf 95118293082253) (lf 7748380183268449107976) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 1062934181702942746) (lf 1531963) (lf 1531963)) (lf 132507057627309) (lf 3416479)) (node (node (lf 84628054252200188107194376) (lf 909804095509184524) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 8707809048879858073636) (lf 1663171) (lf 1663171)) (lf 140204310421687) (lf 810742501865848876)) (node (node (lf 10920724719606218129416) (lf 1098956382189010958) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 43435743043599) (lf 1108019656671526954) (lf 43435743043599) (lf 43435743043599)) (lf 3449251) (lf 1117009268907638868)) (node (node (lf 7583703085) (lf 135247849472020) (lf 7583703085) (lf 7583703085)) (lf 16846119123) (lf 3195205) (lf 9372062976718496792620)))) (node (node (node (node (lf 1597579) (lf 1125984577425514522) (lf 1597579) (lf 1597579)) (node (lf 64324987412517) (lf 1062964968028782612) (lf 64324987412517) (lf 64324987412517)) (lf 1135026967093543068) (lf 3539279)) (node (node (lf 113811198828687) (lf 7748272099076415275020) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 9076707896060143026202) (lf 8389107771) (lf 8389107771)) (lf 1974385) (lf 756694357796782104)) (node (node (lf 10478020867438799912972) (lf 9002902897670079692812) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117661570228418) (lf 8707745999584586399782) (lf 117661570228418) (lf 117661570228418)) (lf 1702428837122097210) (lf 981891932828155950)) (node (node (lf 1417261) (lf 882790193923571732) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1062964968028782642) (lf 6107619411) (lf 6107619411)) (lf 3490073) (lf 7822338300747308433424))) (node (node (node (lf 92919001325701) (lf 945864782056669254) (lf 92919001325701) (lf 92919001325701)) (node (lf 65425170161715) (lf 7748371185964799000602) (lf 65425170161715) (lf 65425170161715)) (lf 133056612024482) (lf 3178861)) (node (node (lf 96766755192972) (lf 6051225687487578062860) (lf 96766755192972) (lf 96766755192972)) (node (lf 9298010295745849426076) (lf 8707610890496253411364) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68727597867093) (lf 900809546141335580)) (node (node (lf 1351843) (lf 891790796242714638) (lf 1351843) (lf 1351843)) (node (lf 181424653697099) (lf 108856349179946) (lf 181424653697099) (lf 181424653697099)) (lf 14020102025499227553852) (lf 918834390481076278)) (node (node (lf 130303739076749) (lf 1098968476816801812) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416773) (lf 9002956971651933814852) (lf 16443416773) (lf 16443416773)) (lf 3424553) (lf 6641611587432091074604))) (node (node (node (lf 1155085) (lf 1098953083653881864) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 882790193923702810) (lf 8120639513) (lf 8120639513)) (lf 1925323) (lf 3252619)) (node (node (lf 46732801187861) (lf 9076536751577721241612) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 1125990074983792676) (lf 17114325151) (lf 17114325151)) (lf 8523800663) (lf 981891931754414110)) (node (node (lf 1324087980348211239) (lf 7231871352502177021966) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13758980293) (lf 1126008766681628714) (lf 13758980293) (lf 13758980293)) (lf 14093889002893308837950) (lf 981896879892283468)) (node (node (lf 11879702695) (lf 111055640805396) (lf 11879702695) (lf 11879702695)) (node (lf 8120901705) (lf 9076743951245441122378) (lf 8120901705) (lf 8120901705)) (lf 3309881) (lf 8855274919476792344620))) (node (node (node (lf 7527046280383705464964) (lf 891787497708077064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67624193450027) (lf 7305793443383040573466) (lf 67624193450027) (lf 67624193450027)) (lf 1135037413930401964) (lf 3539325)) (node (node (lf 32437673631771) (lf 882782497342373900) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 9003074047650059616292) (lf 178125984563269) (lf 178125984563269)) (lf 1117028513516011702) (lf 918828892922937388)) (node (node (lf 11342766245) (lf 8707745986390446866446) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 945863679390810162) (lf 113813078204559) (lf 113813078204559)) (lf 3211529) (lf 1080983770423492698)) (node (node (lf 11879702701) (lf 945863679390810132) (lf 11879702701) (lf 11879702701)) (lf 16846119067) (lf 3342661) (lf 9150503897146556252218)))) (node (node (node (node (lf 13221568645) (lf 891803990382395425) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299813) (lf 1099008059235991572) (lf 64325524299813) (lf 64325524299813)) (lf 6376087583) (lf 3359063)) (node (node (lf 927837191354310794) (lf 738667307118788620) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107757) (lf 9076743924857162055706) (lf 8389107757) (lf 8389107757)) (lf 1657395039200477232) (lf 878304192119652376)) (node (node (lf 12684861581) (lf 9224281840953506480140) (lf 12684861581) (lf 12684861581)) (node (lf 40136939708425) (lf 9224263840848648126502) (lf 40136939708425) (lf 40136939708425)) (lf 139105067229403) (lf 900818892459933748)) (node (node (lf 59926403964965) (lf 1062934181702746132) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970819895490) (lf 1099008059235991602) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3473693) (lf 9150359763266782461976))) (node (node (node (lf 110512261243017) (lf 5682227753418909384712) (lf 110512261243017) (lf 110512261243017)) (node (lf 11437512784544503578662) (lf 9224110711864247484442) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16712081609) (lf 3285391)) (node (node (lf 417813) (lf 7453178237092054122508) (lf 417813) (lf 417813)) (node (lf 4228341791) (lf 909817289648717860) (lf 4228341791) (lf 4228341791)) (lf 1675407239156768852) (lf 954870333855924252)) (node (node (lf 160531650773029) (lf 1107963581577723918) (lf 160531650773029) (lf 160531650773029)) (node (lf 8043708269824413548682) (lf 134148203626538) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139105067245757) (lf 1144014371850010678)) (node (node (lf 1062946280693858444) (lf 91262820859924) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856315822162) (lf 9224434994127162933316) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3195179) (lf 7600869300864496861228))) (node (node (node (lf 1206988891270283277) (lf 7305604282303086018568) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416639129) (lf 1062934181702877210) (lf 12416639129) (lf 12416639129)) (lf 68727060930605) (lf 3449251)) (node (node (lf 14429905055) (lf 7305658327697637818380) (lf 14429905055) (lf 14429905055)) (node (lf 1564857) (lf 9002893903664964468772) (lf 1564857) (lf 1564857)) (lf 13798732086666477617206) (lf 837761900606865448)) (node (node (lf 100067236438178) (lf 909805195020812302) (lf 100067236438178) (lf 100067236438178)) (node (lf 13758980237) (lf 1107996566926999594) (lf 13758980237) (lf 13758980237)) (lf 140204511772862) (lf 1144026466477916236)) (node (node (lf 11745419407) (lf 135247849406484) (lf 11745419407) (lf 11745419407)) (node (lf 67626341195851) (lf 9076861049233799479378) (lf 67626341195851) (lf 67626341195851)) (lf 3375425) (lf 7822347323339725979692))) (node (node (node (lf 1171471) (lf 1098953083654127624) (lf 1171471) (lf 1171471)) (node (lf 67623924883483) (lf 9002893898167406329882) (lf 67623924883483) (lf 67623924883483)) (lf 16175161519) (lf 3506559)) (node (node (lf 50031738724379) (lf 1062926485121548300) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 91262820892710) (lf 117111747289221) (lf 117111747289221)) (lf 13872528070710259515480) (lf 954870334929666092)) (node (node (lf 12416524455) (lf 9076707889463073259534) (lf 12416524455) (lf 12416524455)) (node (lf 5436465229) (lf 1126007667169984562) (lf 5436465229) (lf 5436465229)) (lf 3244301) (lf 1144052854756982908)) (node (node (lf 11879686313) (lf 1126007667169984532) (lf 11879686313) (lf 11879686313)) (lf 138003407790235) (lf 3342663) (lf 891789700690919436)))) (node (node (node (node (lf 882795696314450053) (lf 108856349179937) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103366442524836) (lf 1126034055449444372) (lf 103366442524836) (lf 103366442524836)) (lf 6375989279) (lf 3318163)) (node (node (lf 82208726765350394861289480) (lf 882782497342128140) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107357) (lf 9224434971037418749978) (lf 12685107357) (lf 12685107357)) (lf 16577896691) (lf 981874339165716504)) (node (node (lf 10671579279) (lf 9224317869750525509644) (lf 10671579279) (lf 10671579279)) (node (lf 12101460473106039078920) (lf 9002956955159259398182) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9372081034554964132026) (lf 954870335466537012)) (node (node (lf 59926672416805) (lf 747687700647411732) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734814781461) (lf 1126034055449444402) (lf 46734814781461) (lf 46734814781461)) (lf 3473695) (lf 8043591149838238384156))) (node (node (node (lf 900812294652502148) (lf 738665108095533064) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819292327) (lf 7305658335394219212826) (lf 12819292327) (lf 12819292327)) (lf 16644964552) (lf 3457393)) (node (node (lf 679987) (lf 9224065668171392303116) (lf 679987) (lf 679987)) (node (lf 12819325103) (lf 1125990074983727140) (lf 12819325103) (lf 12819325103)) (lf 136905641074869) (lf 1134996726765027356)) (node (node (lf 99517145063557) (lf 7748326143371455447054) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 909834881834975274) (lf 1679437) (lf 1679437)) (lf 16980549869) (lf 963872585778118714)) (node (node (lf 26941189349415) (lf 945847186716147732) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 8707809067571555745862) (lf 16577650887) (lf 16577650887)) (lf 3326251) (lf 8855247897879028072492))) (node (node (node (lf 112709673787531) (lf 738665109035188232) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622837) (lf 882790193923768346) (lf 16711622837) (lf 16711622837)) (lf 1639371844329504812) (lf 3277179)) (node (node (lf 14362787998) (lf 9076545758776975998988) (lf 14362787998) (lf 14362787998)) (node (lf 1515697) (lf 8707773020082839044132) (lf 1515697) (lf 1515697)) (lf 140204444672215) (lf 981877088682983464)) (node (node (lf 22542605918217) (lf 882783596854001678) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1108000964973576234) (lf 130305886822541) (lf 130305886822541)) (lf 1056881) (lf 981901277938794580)) (node (node (lf 3288719401) (lf 111055640870932) (lf 3288719401) (lf 3288719401)) (node (lf 67626072629275) (lf 9224480052113669275756) (lf 67626072629275) (lf 67626072629275)) (lf 3506497) (lf 8855419034664868462636))) (node (node (node (lf 1216014782356914191) (lf 7748542312855034740744) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 104466222637210) (lf 7748524308352129875994) (lf 104466222637210) (lf 104466222637210)) (lf 17114685647) (lf 774708755769425936)) (node (node (lf 837756402579759242) (lf 7305793435686459179020) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954875284410613892) (lf 909818389160411174) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712130805) (lf 1080958479508570156)) (node (node (lf 11342749833) (lf 9224317870850037137422) (lf 11342749833) (lf 11342749833)) (node (lf 7583965261) (lf 1098987168514752562) (lf 7583965261) (lf 7583965261)) (lf 3211535) (lf 6715389541134645952528)) (node (node (lf 16174686353) (lf 1098987168514752532) (lf 16174686353) (lf 16174686353)) (lf 2072795) (lf 3195211) (lf 115454224113684))))) (node (node (node (node (node (lf 1335429) (lf 84671052791834) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 1098989367538040852) (lf 1482805) (lf 1482805)) (lf 2072781) (lf 3391821)) (node (node (lf 96217938927759) (lf 6051171644292049518604) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124085) (lf 7748542322750639390746) (lf 4094124085) (lf 4094124085)) (lf 131957100495022) (lf 981874338628845584)) (node (node (lf 85835946946058649289785356) (lf 7453376395475658784780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 1125991174495420454) (lf 118211393167559) (lf 118211393167559)) (lf 69827377979451) (lf 918829992434565166)) (node (node (lf 163830319906859) (lf 747682203089190932) (lf 163830319906859) (lf 163830319906859)) (node (lf 1728595) (lf 1098989367538040882) (lf 1728595) (lf 1728595)) (lf 3408153) (lf 9297933711458680799248))) (node (node (node (lf 1188989886728896521) (lf 945863679390810145) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1499191) (lf 7231862351899992031258) (lf 1499191) (lf 1499191)) (lf 1925283) (lf 3490145)) (node (node (lf 97316510998665) (lf 1098955282677137420) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992669) (lf 7231871364596804927524) (lf 12684992669) (lf 12684992669)) (lf 16846315731) (lf 810737553593761820)) (node (node (lf 270365) (lf 78068144308238) (lf 270365) (lf 270365)) (node (lf 110514207752328) (lf 9224434977634488516646) (lf 110514207752328) (lf 110514207752328)) (lf 68727329366077) (lf 1116991674574110772)) (node (node (lf 130304007577741) (lf 909817289648668692) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916741) (lf 9002920942854914785348) (lf 14295916741) (lf 14295916741)) (lf 3309861) (lf 8043591150937750011934))) (node (node (node (lf 10403045515) (lf 909801896485748744) (lf 10403045515) (lf 10403045515)) (node (lf 3825639465) (lf 9076545766473557393434) (lf 3825639465) (lf 3825639465)) (lf 16846266603) (lf 3309941)) (node (node (lf 5704687637) (lf 7748371178268217606156) (lf 5704687637) (lf 5704687637)) (node (lf 17114325175) (lf 1062939679261081636) (lf 17114325175) (lf 17114325175)) (lf 1135043461982617780) (lf 878304192522305566)) (node (node (lf 1368103) (lf 7748371179367729233934) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 909835981346619434) (lf 59928551661581) (lf 59928551661581)) (lf 2089087) (lf 1144016570873266234)) (node (node (lf 11142112670088899674126) (lf 3355787284) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 5973385289) (lf 9076897071433748742214) (lf 5973385289) (lf 5973385289)) (lf 3309875) (lf 9150404810258172526636))) (node (node (node (lf 112711552868493) (lf 74770146476040) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 1098962979258777626) (lf 34638576115755) (lf 34638576115755)) (lf 1135039063399416012) (lf 3441021)) (node (node (lf 12416393353) (lf 945832893065019404) (lf 12416393353) (lf 12416393353)) (node (lf 1728707) (lf 9002956954059747770404) (lf 1728707) (lf 1728707)) (lf 140204310192311) (lf 878300894926897196)) (node (node (lf 97318121824421) (lf 1107963581577969678) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322848423588720623630) (lf 1126034055449444394) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 3482023) (lf 1135023665269669972)) (node (node (lf 3288670225) (lf 137447141163028) (lf 3288670225) (lf 3288670225)) (lf 14698569883) (lf 3227973) (lf 8043618184630142189620)))) (node (node (node (node (lf 106663500660868) (lf 1125984577896005658) (lf 106663500660868) (lf 106663500660868)) (node (lf 64324987412501) (lf 1098993765584617492) (lf 64324987412501) (lf 64324987412501)) (lf 6376087639) (lf 3473749)) (node (node (lf 783713206245908618) (lf 8707502790911056789516) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 9224281848650087874586) (lf 4094074909) (lf 4094074909)) (lf 1657395039200706640) (lf 774708756306296856)) (node (node (lf 103914386186381) (lf 9076689873965052117004) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 9002893904764476096550) (lf 1646665) (lf 1646665)) (lf 1702429936633724986) (lf 1135002774548742190)) (node (node (lf 26941055131685) (lf 891797393312530452) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 1098993765584617522) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3375389) (lf 6641602569237720039448))) (node (node (node (lf 92919001391241) (lf 1098993765584617505) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424633258023) (lf 8707601877799440515098) (lf 65424633258023) (lf 65424633258023)) (lf 974919) (lf 3244397)) (node (node (lf 96766755192968) (lf 6125012663782550487052) (lf 96766755192968) (lf 96766755192968)) (node (lf 1564735) (lf 9002758795676143108132) (lf 1564735) (lf 1564735)) (lf 68727597867061) (lf 918823944650850332)) (node (node (lf 1368227) (lf 909805195020632078) (lf 1368227) (lf 1368227)) (node (lf 181425459003467) (lf 111055640870954) (lf 181425459003467) (lf 181425459003467)) (lf 14020102025498824900668) (lf 954863187500105782)) (node (node (lf 130304812884109) (lf 1107975676205760532) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154714497220) (lf 9076743947946906239044) (lf 134154714497220) (lf 134154714497220)) (lf 3457321) (lf 6862999537914772619308))) (node (node (node (lf 24740957921293) (lf 1107960283042840584) (lf 24740957921293) (lf 24740957921293)) (node (lf 94300641405253634983526424) (lf 891797393312661530) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 16846250187) (lf 3277175)) (node (node (lf 12282224793) (lf 9224110704167666089996) (lf 12282224793) (lf 12282224793)) (node (lf 499761) (lf 7453367401470543560740) (lf 499761) (lf 499761)) (lf 8523800631) (lf 1134996726899245086)) (node (node (lf 100617059377319) (lf 7748380186566983991310) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871749) (lf 945866977925742634) (lf 130305886871749) (lf 130305886871749)) (lf 17114816759) (lf 1080976071694614604)) (node (node (lf 11879702671) (lf 115454224187412) (lf 11879702671) (lf 11879702671)) (node (lf 8120901657) (lf 9076861044835752968266) (lf 8120901657) (lf 8120901657)) (lf 3359035) (lf 9371783753541599313964))) (node (node (node (lf 7527046286980976582794) (lf 909801896485994504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439015923739) (lf 7453367395972985421850) (lf 32439015923739) (lf 32439015923739)) (lf 1135039063399170220) (lf 3359103)) (node (node (lf 50029859676187) (lf 891789696731332620) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 9076861023945032040484) (lf 178126521434181) (lf 178126521434181)) (lf 1144050661371592886) (lf 918841537910636588)) (node (node (lf 97318121824393) (lf 7748524301755060109326) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197967) (lf 1062957271447273522) (lf 13893197967) (lf 13893197967)) (lf 3293449) (lf 1135026963804553306)) (node (node (lf 11879702697) (lf 1062957271447273492) (lf 11879702697) (lf 11879702697)) (lf 138003407855819) (lf 3162439) (lf 9371909862027747311674)))) (node (node (node (node (lf 11074117765) (lf 891803994342080550) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 1108015258624950292) (lf 64324987297813) (lf 64324987297813)) (lf 6376054863) (lf 3359067)) (node (node (lf 1187857) (lf 747674506507747340) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 9224317877447106904090) (lf 8389107741) (lf 8389107741)) (lf 13577380161132188794928) (lf 918823944382414872)) (node (node (lf 1302559) (lf 8707809035685718540300) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 7748542329347709157414) (lf 44535120437257) (lf 44535120437257)) (lf 140204578857147) (lf 918833290969448500)) (node (node (lf 59927477723179) (lf 1098962979258581012) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 1108015258624950322) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3490077) (lf 6641539521041959993372))) (node (node (node (lf 756688309946753156) (lf 630578717441228808) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416639143) (lf 747682203357724698) (lf 12416639143) (lf 12416639143)) (lf 16712081577) (lf 3375473)) (node (node (lf 679957) (lf 7748326142271943819276) (lf 679957) (lf 679957)) (node (lf 8523341883) (lf 945846087204552740) (lf 8523341883) (lf 8523341883)) (lf 1675407238955171892) (lf 981874339434151964)) (node (node (lf 160532187643941) (lf 6051225688587089690638) (lf 160532187643941) (lf 160532187643941)) (node (lf 8634004080183119200394) (lf 135247849472042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980599021) (lf 918836589504331834)) (node (node (lf 1062952877965025420) (lf 882796790993436692) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 135804116164807) (lf 9224471022924181962820) (lf 135804116164807) (lf 135804116164807)) (lf 3244331) (lf 7822230229749414133804))) (node (node (node (lf 1207006484530069517) (lf 7748326140072920563720) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622839) (lf 1098962979258712090) (lf 16711622839) (lf 16711622839)) (lf 68726792233005) (lf 3506553)) (node (node (lf 12215107736) (lf 7748380185467472363532) (lf 12215107736) (lf 12215107736)) (node (lf 1564849) (lf 7748524313849688014884) (lf 1564849) (lf 1564849)) (lf 140204444672243) (lf 918826693899681832)) (node (node (lf 1384489) (lf 945833992576647182) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 1126010965704917034) (lf 130305886871693) (lf 130305886871693)) (lf 1056895) (lf 954876383787122766)) (node (node (lf 12819226767) (lf 137447141097492) (lf 12819226767) (lf 12819226767)) (node (lf 67626072694859) (lf 9224435001823744327762) (lf 67626072694859) (lf 67626072694859)) (lf 3408193) (lf 8855392013067104190508))) (node (node (node (lf 43432789811215) (lf 1107960283043086344) (lf 43432789811215) (lf 43432789811215)) (node (lf 94905178124558541550665754) (lf 9076680874462378754074) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17114734799) (lf 734170311808974864)) (node (node (lf 50031738740763) (lf 1098955282677383180) (lf 50031738740763) (lf 50031738740763)) (node (lf 954875284611965122) (lf 945847186716180518) (lf 954875284611965122) (lf 954875284611965122)) (lf 113643749955258445950812216) (lf 963864889196724268)) (node (node (lf 11342766217) (lf 9224281842053018107918) (lf 11342766217) (lf 11342766217)) (node (lf 5436465225) (lf 909835981346619442) (lf 5436465225) (lf 5436465225)) (lf 3260685) (lf 7526983229984559317008)) (node (node (lf 11879686289) (lf 909835981346619412) (lf 11879686289) (lf 11879686289)) (lf 1126020317460381850) (lf 3424585) (lf 78068681285646)))) (node (node (node (node (lf 1122313) (lf 108860308766770) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925860) (lf 1126035154961088532) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8523603999) (lf 3375457)) (node (node (lf 82209907429036952849072140) (lf 891789696731086860) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 9076897047244492931098) (lf 16980091067) (lf 16980091067)) (lf 16846332147) (lf 1134996726496591896)) (node (node (lf 105014032031887) (lf 9003074034455920082956) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512069) (lf 9076743931454231822374) (lf 13490512069) (lf 13490512069)) (lf 9298289549712696230074) (lf 963869287243235380)) (node (node (lf 59926403915789) (lf 90162772344852) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 1126035154961088562) (lf 64327135158293) (lf 64327135158293)) (lf 3522847) (lf 6641602572536254922782))) (node (node (node (lf 900812294652559497) (lf 747672307484491784) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322663) (lf 7453232287984164061210) (lf 135802505322663) (lf 135802505322663)) (lf 16644964520) (lf 3482023)) (node (node (lf 1946361877) (lf 738667307521572876) (lf 1946361877) (lf 1946361877)) (node (lf 12819325087) (lf 882795691481907236) (lf 12819325087) (lf 12819325087)) (lf 1135043461982863572) (lf 1144003926019784732)) (node (node (lf 810742502202319010) (lf 8707556835206096961550) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921925) (lf 945863679390810154) (lf 44535388921925) (lf 44535388921925)) (lf 139104664527037) (lf 981886984287633466)) (node (node (lf 26941189349391) (lf 1062940778772611092) (lf 26941189349391) (lf 26941189349391)) (node (lf 135254360342726) (lf 9002956972751445442630) (lf 135254360342726) (lf 135254360342726)) (lf 3457325) (lf 9150395803058917769260))) (node (node (node (lf 112711552835723) (lf 7748371176069194350600) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416524441) (lf 891797393312727066) (lf 12416524441) (lf 12416524441)) (lf 1639378441399271468) (lf 3309947)) (node (node (lf 1253401) (lf 76969169731596) (lf 1253401) (lf 1253401)) (node (lf 104466222612656) (lf 9002920925262728740900) (lf 104466222612656) (lf 104466222612656)) (lf 140204444672183) (lf 981891932425502760)) (node (node (lf 89462576903014139050622984) (lf 891790796242960398) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15906480269) (lf 1126015363751493674) (lf 15906480269) (lf 15906480269)) (lf 3187075) (lf 981901280086278228)) (node (node (lf 3288719377) (lf 115454224252948) (lf 3288719377) (lf 3288719377)) (lf 12765696389844703002650) (lf 3522881) (lf 9150666019036560490540))) (node (node (node (lf 1216014783430656015) (lf 9076707886164538376200) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 137451705696443) (lf 8707755000186771390490) (lf 137451705696443) (lf 137451705696443)) (lf 15772278959) (lf 810737552788455440)) (node (node (lf 981871590655615114) (lf 7748515293456293724172) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630279) (lf 945847186716246054) (lf 1630279) (lf 1630279)) (lf 16712114361) (lf 1135001675037114412)) (node (node (lf 12416524425) (lf 9076861011850404134926) (lf 12416524425) (lf 12416524425)) (node (lf 5436448785) (lf 1107994367903711282) (lf 5436448785) (lf 5436448785)) (lf 3293455) (lf 6862963493724590800912)) (node (node (lf 32439284441139) (lf 1107994367903711252) (lf 32439284441139) (lf 32439284441139)) (lf 1794205) (lf 3244363) (lf 134148203487252))))) (node (node (node (node (node (lf 1597573) (lf 945840589646340122) (lf 1597573) (lf 1597573)) (node (lf 33538661834789) (lf 1107996566926999572) (lf 33538661834789) (lf 33538661834789)) (lf 1679517) (lf 3457357)) (node (node (lf 113810124972175) (lf 639588115719241740) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124077) (lf 8707773014585280905242) (lf 4094124077) (lf 4094124077)) (lf 139654084542638) (lf 981891930814890000)) (node (node (lf 10478020867438799962132) (lf 7748524300655548481548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113263121064130) (lf 7305793449980110340134) (lf 113263121064130) (lf 113263121064130)) (lf 68727731871803) (lf 954858789453594670)) (node (node (lf 163831125213227) (lf 84665214124052) (lf 163831125213227) (lf 163831125213227)) (node (lf 50033618231379) (lf 1107996566926999602) (lf 50033618231379) (lf 50033618231379)) (lf 3424537) (lf 7527055287578597376016))) (node (node (node (lf 1188989886728962057) (lf 1098986069003108385) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 31339772796967) (lf 7305649328194964455450) (lf 31339772796967) (lf 31339772796967)) (lf 1990851) (lf 3514795)) (node (node (lf 792713258540826760) (lf 1107962482066096140) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16980091053) (lf 7305658340891777351716) (lf 16980091053) (lf 16980091053)) (lf 1126035163149394130) (lf 819744752848519196)) (node (node (lf 270361) (lf 78068681179150) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 9224480013630762303526) (lf 1663051) (lf 1663051)) (lf 14020102025499227619436) (lf 1135006073083625524)) (node (node (lf 103915460010125) (lf 945846087204503572) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416787) (lf 9224281871739832057924) (lf 16443416787) (lf 16443416787)) (lf 3326245) (lf 6641602578033813061672))) (node (node (node (lf 13624270987) (lf 945830694041583624) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 9224119719063502241818) (lf 8120639541) (lf 8120639541)) (lf 15906726091) (lf 3211639)) (node (node (lf 29139004497941) (lf 8707601870102859120652) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 1098968476816916516) (lf 12819226783) (lf 12819226783)) (lf 2023543) (lf 918823944785068062)) (node (node (lf 30239724216359) (lf 8707601871202370748430) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124497688531386380) (lf 945864778902454314) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 115457138711704186634616894) (lf 954873083104755784)) (node (node (lf 11142112670088899641358) (lf 107756703268884) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8120901717) (lf 9224480031222948347974) (lf 8120901717) (lf 8120901717)) (lf 3359031) (lf 9297978762848117375020))) (node (node (node (lf 6346382602072256233604) (lf 945830694041763848) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67624193450035) (lf 1107970178647736346) (lf 67624193450035) (lf 67624193450035)) (lf 1135039063399415980) (lf 3473789)) (node (node (lf 12349284488) (lf 1062926485121482764) (lf 12349284488) (lf 12349284488)) (node (lf 1613893) (lf 9076743930354720194596) (lf 1613893) (lf 1613893)) (lf 1144050661371822294) (lf 837764099630121004)) (node (node (lf 101716168335525) (lf 1125977980355887118) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322848423588720590862) (lf 891820483057057842) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3514795) (lf 981902377450422358)) (node (node (lf 7583703081) (lf 891820483057057812) (lf 7583703081) (lf 7583703081)) (lf 16846119115) (lf 3260741) (lf 9372062982216054931510)))) (node (node (node (node (lf 9463472261) (lf 91262820859937) (lf 9463472261) (lf 9463472261)) (node (lf 31339638464533) (lf 1108000964973576212) (lf 31339638464533) (lf 31339638464533)) (lf 6376087631) (lf 3490133)) (node (node (lf 927828394321764490) (lf 9076437672385918910476) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 8707809043382299934746) (lf 8389107765) (lf 8389107765)) (lf 1657395039200706608) (lf 810737553325326360)) (node (node (lf 10537361549) (lf 8707773006888699510796) (lf 10537361549) (lf 10537361549)) (node (lf 44535120453701) (lf 9224254833649393369126) (lf 44535120453701) (lf 44535120453701)) (lf 140204713140467) (lf 819754099167117364)) (node (node (lf 59926672416811) (lf 909811792090447892) (lf 59926672416811) (lf 59926672416811)) (node (lf 981902380739748034) (lf 1108000964973576242) (lf 981902380739748034) (lf 981902380739748034)) (lf 3391773) (lf 7527046284777389129752))) (node (node (node (lf 110511187435657) (lf 1108000964973576225) (lf 110511187435657) (lf 110511187435657)) (node (lf 65425170161703) (lf 9002749782979330211866) (lf 65425170161703) (lf 65425170161703)) (lf 974887) (lf 3309933)) (node (node (lf 96766755176584) (lf 693631311247785996) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228341815) (lf 90163309264932) (lf 4228341815) (lf 4228341815)) (lf 66528305913909) (lf 927831143905607708)) (node (node (lf 1351717) (lf 945833992576466958) (lf 1351717) (lf 1351717)) (node (lf 181425459019851) (lf 115454224252970) (lf 181425459019851) (lf 181425459019851)) (lf 139105067245805) (lf 981884785264377910)) (node (node (lf 846773498580074636) (lf 1125990074983677972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 9224317900536851087428) (lf 1761367) (lf 1761367)) (lf 3522857) (lf 7379508371979579588652))) (node (node (node (lf 42333143965709) (lf 693629112224530440) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 909811792090578970) (lf 12416639157) (lf 12416639157)) (lf 1941613) (lf 3408249)) (node (node (lf 14429708441) (lf 747674507313201164) (lf 14429708441) (lf 14429708441)) (node (lf 96718788214909369626001440) (lf 7748515306650433257508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826975031351) (lf 774711505823563816)) (node (node (lf 95668787273890) (lf 9002758783581515202574) (lf 95668787273890) (lf 95668787273890)) (node (lf 112713566560397) (lf 1062960569982205994) (lf 112713566560397) (lf 112713566560397)) (lf 17114816703) (lf 1117004868713644108)) (node (node (lf 105015105872015) (lf 129749620178964) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794139) (lf 9224434997425697816650) (lf 1794139) (lf 1794139)) (lf 3391803) (lf 8043699245025388494892))) (node (node (node (lf 7527046286980775231620) (lf 945830694041829384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924949035) (lf 7748515301152875118618) (lf 67623924949035) (lf 67623924949035)) (lf 17114734827) (lf 3383707)) (node (node (lf 3959660571) (lf 909804095509250060) (lf 3959660571) (lf 3959660571)) (node (lf 178126521466949) (lf 9224434976534976888868) (lf 178126521466949) (lf 178126521466949)) (lf 1144050111280234678) (lf 927836092177694764)) (node (node (lf 11879653543) (lf 7748542316153569624078) (lf 11879653543) (lf 11879653543)) (node (lf 13893165199) (lf 1098986069003108402) (lf 13893165199) (lf 13893165199)) (lf 3178765) (lf 1144034163059310682)) (node (node (lf 11879702673) (lf 1098986069003108372) (lf 11879702673) (lf 11879702673)) (lf 120410684874907) (lf 3211591) (lf 76974471151628)))) (node (node (node (node (lf 13221601413) (lf 945847186716147745) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 1126029657402867732) (lf 134702591025317) (lf 134702591025317)) (lf 6376054815) (lf 3391835)) (node (node (lf 9346855575561) (lf 76968632680460) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 9003074042152501477402) (lf 12685107381) (lf 12685107381)) (lf 1974509) (lf 954852741401444376)) (node (node (lf 10551960982613844549658) (lf 9002956940865608237068) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 99135164195684672269221896) (lf 9224281855247157641254) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9372081034555501134042) (lf 927840490224205876)) (node (node (lf 59926403964941) (lf 1107970178647539732) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1126029657402867762) (lf 1744981) (lf 1744981)) (lf 3522845) (lf 6641602571436743295004))) (node (node (node (lf 900803498022609028) (lf 630578717978099720) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135802102669479) (lf 747682203894595610) (lf 135802102669479) (lf 135802102669479)) (lf 16174882985) (lf 3408241)) (node (node (lf 417819) (lf 8707556834106585333772) (lf 417819) (lf 417819)) (node (lf 8523341855) (lf 1098968476816850980) (lf 8523341855) (lf 8523341855)) (lf 139104933028083) (lf 1080953531236483100)) (node (node (lf 160532187676709) (lf 693632411296284686) (lf 160532187676709) (lf 160532187676709)) (node (lf 8634058123378647646346) (lf 137447141163050) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139105067180221) (lf 927843788759089210)) (node (node (lf 1062952877763625100) (lf 891803990382395412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134471) (lf 7748542346939895201862) (lf 14430134471) (lf 14430134471)) (lf 3260715) (lf 7896017206044386557996))) (node (node (node (lf 1207006484530167821) (lf 8707556831907562078216) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622761) (lf 1107970178647670810) (lf 12416622761) (lf 12416622761)) (lf 1639378441600868428) (lf 3187075)) (node (node (lf 14362591384) (lf 8707610877302113878028) (lf 14362591384) (lf 14362591384)) (node (lf 1548473) (lf 9002902910864219226148) (lf 1548473) (lf 1548473)) (lf 136905775538391) (lf 954855490918711336)) (node (node (lf 26940786663461) (lf 1062927584633110542) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480325) (lf 1062964968028782634) (lf 15906480325) (lf 15906480325)) (lf 1056893) (lf 981897981551394894)) (node (node (lf 855780697969049742) (lf 107756703334420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033349713947) (lf 9076897078030818508882) (lf 50033349713947) (lf 50033349713947)) (lf 3440961) (lf 9150539918246993887276))) (node (node (node (lf 43433863553039) (lf 7748515291257270468616) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393243) (lf 9224254827052323602458) (lf 138001394393243) (lf 138001394393243)) (lf 17114734767) (lf 734172510832263184)) (node (node (lf 6107389979) (lf 1107962482066341900) (lf 6107389979) (lf 6107389979)) (node (lf 918844288368394372) (lf 882796790993535014) (lf 918844288368394372) (lf 918844288368394372)) (lf 13872528070710259286072) (lf 981879287706239020)) (node (node (lf 97318121808009) (lf 8707809036785230168078) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965263) (lf 945864778902454322) (lf 7583965263) (lf 7583965263)) (lf 3293453) (lf 6346436645261274316816)) (node (node (lf 16174686381) (lf 945864778902454292) (lf 16174686381) (lf 16174686381)) (lf 1794261) (lf 3490121) (lf 78073983025166)))) (node (node (node (node (lf 22541666230281) (lf 111055640870945) (lf 22541666230281) (lf 22541666230281)) (node (lf 134153036562613) (lf 6125057707475405668378) (lf 134153036562613) (lf 134153036562613)) (lf 12987084340326780502048) (lf 3408225)) (node (node (lf 82209907429036952849072136) (lf 909804095509004300) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 9224470999834437779482) (lf 12685058221) (lf 12685058221)) (lf 16443662547) (lf 756694358065217564)) (node (node (lf 12819095695) (lf 9224434963340837355532) (lf 12819095695) (lf 12819095695)) (node (lf 110514274869385) (lf 9224317884044176670758) (lf 110514274869385) (lf 110514274869385)) (lf 9372076526007534436538) (lf 981883685752750132)) (node (node (lf 90673421238059478307602444) (lf 90163309215764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610181) (lf 7748524331441874059332) (lf 64327403610181) (lf 64327403610181)) (lf 3178789) (lf 6862963501421172195358))) (node (node (node (lf 9597722763) (lf 74769609424904) (lf 9597722763) (lf 9597722763)) (node (lf 16577388711) (lf 7748380193164053757978) (lf 16577388711) (lf 16577388711)) (lf 16107765928) (lf 3506545)) (node (node (lf 5704458261) (lf 738667308058443788) (lf 5704458261) (lf 5704458261)) (node (lf 17114325179) (lf 891802890870865956) (lf 17114325179) (lf 17114325179)) (lf 1135043461982863540) (lf 774708756708950046)) (node (node (lf 774711505958748292) (lf 9076491716680959082510) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928551710789) (lf 1062957271447273514) (lf 59928551710789) (lf 59928551710789)) (lf 16980549821) (lf 981891933633462330)) (node (node (lf 34637770743847) (lf 1098969576328445972) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973401685) (lf 9076743949046417866822) (lf 5973401685) (lf 5973401685)) (lf 3359023) (lf 9297969755648862617644))) (node (node (node (lf 86321394720901) (lf 9002749773083725561864) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622825) (lf 909811792090644506) (lf 16711622825) (lf 16711622825)) (lf 13429788193594314162220) (lf 3375485)) (node (node (lf 10330573028833030774804) (lf 882782497342308364) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1614019) (lf 9076707901557701165092) (lf 1614019) (lf 1614019)) (lf 136905775308983) (lf 1134999476013858856)) (node (node (lf 10920688686960707141640) (lf 945833992576712718) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1062962225558880396) (lf 1099008059235991594) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3252619) (lf 1080980469741125716)) (node (node (lf 7583703087) (lf 129749620244500) (lf 7583703087) (lf 7583703087)) (lf 12765696389844702937114) (lf 3547567) (lf 9372026947921477763116))) (node (node (node (lf 1216014783430770703) (lf 8707809033486695284744) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 137451571470490) (lf 9002902905366661087258) (lf 137451571470490) (lf 137451571470490)) (lf 17114456239) (lf 837759150552727568)) (node (node (lf 981886983818403978) (lf 8707745985290935238668) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 47834058006599) (lf 1062940778772709414) (lf 47834058006599) (lf 47834058006599)) (lf 136905708437688) (lf 1144008874291871788)) (node (node (lf 6789194545579406164104) (lf 9076897040647423164430) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965257) (lf 1126008766681628722) (lf 7583965257) (lf 7583965257)) (lf 3408145) (lf 7527046280379342618640)) (node (node (lf 3691421747) (lf 1126008766681628692) (lf 3691421747) (lf 3691421747)) (lf 1745101) (lf 3260747) (lf 134149076582420))))) (node (node (node (node (node (lf 1335435) (lf 945840592800858138) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 1126010965704917012) (lf 29140480991253) (lf 29140480991253)) (lf 2072733) (lf 3359055)) (node (node (lf 113811198713999) (lf 639588116256112652) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 9002920919765170602010) (lf 4094124061) (lf 4094124061)) (lf 139653681889454) (lf 734172511369134104)) (node (node (lf 10478020867438799962124) (lf 8707754992490189996044) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117661167575234) (lf 7748515307749944885286) (lf 117661167575234) (lf 117661167575234)) (lf 69827243499579) (lf 981880387217866798)) (node (node (lf 163831125229611) (lf 84665750994964) (lf 163831125229611) (lf 163831125229611)) (node (lf 6107603027) (lf 1126010965704917042) (lf 6107603027) (lf 6107603027)) (lf 3473689) (lf 7600977371862391160848))) (node (node (node (lf 92918464454789) (lf 945864778902454305) (lf 92918464454789) (lf 92918464454789)) (node (lf 34638307680295) (lf 7453223280784909303834) (lf 34638307680295) (lf 34638307680295)) (lf 1990819) (lf 3539297)) (node (node (lf 79724123619464) (lf 1125976880844013580) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091037) (lf 7748380198661611896868) (lf 16980091037) (lf 16980091037)) (lf 2007157) (lf 837759151358033948)) (node (node (lf 270353) (lf 882783596853755918) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 107756703334442) (lf 50033081294923) (lf 50033081294923)) (lf 14020102025499227619388) (lf 1144013272338382900)) (node (node (lf 130304812884133) (lf 1062939679260966932) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704470319301) (lf 8707809066472044118084) (lf 134704470319301) (lf 134704470319301)) (lf 3211559) (lf 7527046293573482151976))) (node (node (node (lf 13624369291) (lf 1062924286098046984) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 84665751126042) (lf 3825541145) (lf 3825541145)) (lf 2056427) (lf 3228023)) (node (node (lf 46731190542357) (lf 9002749775282748817420) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 1107975676205875236) (lf 17114325167) (lf 17114325167)) (lf 8121147479) (lf 981874339568369694)) (node (node (lf 3154452519) (lf 747675606824828942) (lf 3154452519) (lf 3154452519)) (node (lf 12249124497688531337228) (lf 1107994367903711274) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 14093889002893577273406) (lf 954875282128011340)) (node (node (lf 97318524477583) (lf 108856349114388) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973385241) (lf 8707809069770579001418) (lf 5973385241) (lf 5973385241)) (lf 3277113) (lf 7527109346167288709164))) (node (node (node (lf 7526974222789667537028) (lf 882780298319118344) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576050203) (lf 1125984577425653786) (lf 34638576050203) (lf 34638576050203)) (lf 1080994218401956012) (lf 3506557)) (node (node (lf 1269787) (lf 1125976880844193804) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 9224317882944665042980) (lf 46734412161093) (lf 46734412161093)) (lf 1144050661371822262) (lf 900814494413422636)) (node (node (lf 92919941079177) (lf 7748515294555805351950) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893198023) (lf 909834881834975282) (lf 13893198023) (lf 13893198023)) (lf 3547567) (lf 1135024764781297750)) (node (node (lf 7583703057) (lf 909834881834975252) (lf 7583703057) (lf 7583703057)) (lf 14698504347) (lf 3293509) (lf 7896125300132025040954)))) (node (node (node (node (lf 11074084997) (lf 91268122558502) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 1126015363751493652) (lf 64325255864357) (lf 64325255864357)) (lf 8523604059) (lf 3539285)) (node (node (lf 927837190414786698) (lf 693631310173995020) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 9002956948562189631514) (lf 4094009373) (lf 4094009373)) (lf 13577380161132188794928) (lf 837759151089598488)) (node (node (lf 12684861595) (lf 9076707888363561631756) (lf 12684861595) (lf 12684861595)) (node (lf 48933166964805) (lf 7748524314949199642662) (lf 48933166964805) (lf 48933166964805)) (lf 140204713140411) (lf 837768497676632116)) (node (node (lf 24741897609229) (lf 945840589646282772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771796639938) (lf 1126015363751493682) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3440925) (lf 7822194189957278826520))) (node (node (node (lf 110512261177481) (lf 1108000965712068690) (lf 110512261177481) (lf 110512261177481)) (node (lf 11437260579666835947558) (lf 9076536759274302636058) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 581671) (lf 3342701)) (node (node (lf 221205) (lf 693631311784656908) (lf 221205) (lf 221205)) (node (lf 4228341807) (lf 882795691481841700) (lf 4228341807) (lf 4228341807)) (lf 68727329169461) (lf 954852741669879836)) (node (node (lf 29140078370853) (lf 1062927584632930318) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 129749620244522) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16980599029) (lf 1135007172595253302)) (node (node (lf 1062952877965025444) (lf 91262283989012) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 65426781003847) (lf 9003074065242245660740) (lf 65426781003847) (lf 65426781003847)) (lf 3162411) (lf 7527082324569524437036))) (node (node (node (lf 42334217805837) (lf 693629112761401352) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 945840589646413850) (lf 12416639145) (lf 12416639145)) (lf 68727060930637) (lf 3424633)) (node (node (lf 14429905049) (lf 7231871351402665394188) (lf 14429905049) (lf 14429905049)) (node (lf 1564861) (lf 8707745998485074772004) (lf 1564861) (lf 1564861)) (lf 7986667575) (lf 810740302842593320)) (node (node (lf 100066833784994) (lf 78068681359374) (lf 100066833784994) (lf 100066833784994)) (node (lf 15906480331) (lf 1098989367538040874) (lf 15906480331) (lf 15906480331)) (lf 17114783935) (lf 1135019267223158860)) (node (node (lf 12819226791) (lf 134148203560980) (lf 12819226791) (lf 12819226791)) (node (lf 67626341195859) (lf 9003074072938827055186) (lf 67626341195859) (lf 67626341195859)) (lf 3350935) (lf 9371864818334892130348))) (node (node (node (lf 7527046286980976582788) (lf 1062924286098292744) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67623924949019) (lf 8707745992987516633114) (lf 67623924949019) (lf 67623924949019)) (lf 16175161551) (lf 3408255)) (node (node (lf 6107144219) (lf 945832893065084940) (lf 6107144219) (lf 6107144219)) (node (lf 117111747322053) (lf 9224471005331995918372) (lf 117111747322053) (lf 117111747322053)) (lf 2039929) (lf 954857689941966892)) (node (node (lf 101716168335497) (lf 8707773007988211138574) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813011087502) (lf 1107993268392067122) (lf 113813011087502) (lf 113813011087502)) (lf 3195149) (lf 1135043456478969976)) (node (node (lf 16174686383) (lf 1107993268392067092) (lf 16174686383) (lf 16174686383)) (lf 138003407855771) (lf 3293511) (lf 891789696731193356)))) (node (node (node (node (lf 13221798021) (lf 137447141097505) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 1108019656671526932) (lf 134702859460773) (lf 134702859460773)) (lf 8523604047) (lf 3539291)) (node (node (lf 26939175837705) (lf 76969169551372) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107373) (lf 9076861018447473901594) (lf 12685107373) (lf 12685107373)) (lf 1974449) (lf 954870333587488792)) (node (node (lf 86441664369572614550798350) (lf 9076743917160580661260) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101460473106039095304) (lf 8707809049979369701414) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9372081034555501134010) (lf 954862087988478004)) (node (node (lf 26941055082509) (lf 1125984577425457172) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135158341) (lf 1108019656671526962) (lf 64327135158341) (lf 64327135158341)) (lf 3359007) (lf 6862999529118679597084))) (node (node (node (lf 900812294115631236) (lf 7748263089678137262088) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16577405111) (lf 7231871359099246788634) (lf 16577405111) (lf 16577405111)) (lf 16711753897) (lf 3441009)) (node (node (lf 679963) (lf 9076491715581447454732) (lf 679963) (lf 679963)) (node (lf 12819325111) (lf 1107975676205809700) (lf 12819325111) (lf 12819325111)) (lf 139104933028021) (lf 1116982328255512604)) (node (node (lf 99517413531813) (lf 7305604285601620901902) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058124478159274122) (lf 891820483057057834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980598973) (lf 954865386523361338)) (node (node (lf 1433647) (lf 909818389160312852) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 9076707920249398837318) (lf 16577650899) (lf 16577650899)) (lf 3309867) (lf 8043591158634331406380))) (node (node (node (lf 95117487743115) (lf 9224065665972369047560) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622745) (lf 1125984577425588250) (lf 12416622745) (lf 12416622745)) (lf 1639378441600868396) (lf 3219847)) (node (node (lf 14362787992) (lf 9002758782482003574796) (lf 14362787992) (lf 14362787992)) (node (lf 1548465) (lf 7748542328248197529636) (lf 1548465) (lf 1548465)) (lf 136905775538359) (lf 954870334661230632)) (node (node (lf 31338833174565) (lf 1107963581577904142) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758931085) (lf 1098993765584617514) (lf 13758931085) (lf 13758931085)) (lf 1056889) (lf 1135020366734786638)) (node (node (lf 3288719405) (lf 108856349179924) (lf 3288719405) (lf 3288719405)) (node (lf 67626072694811) (lf 9224471030620763357266) (lf 67626072694811) (lf 67626072694811)) (lf 3473729) (lf 9298113870836938735660))) (node (node (node (lf 43433863667727) (lf 7748524298456525225992) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610971) (lf 7453376403172240179226) (lf 138001528610971) (lf 138001528610971)) (lf 16174932143) (lf 756694357259911184)) (node (node (lf 102815008776331) (lf 1125976880844259340) (lf 102815008776331) (lf 102815008776331)) (node (lf 954873085387358340) (lf 891803990382493734) (lf 954873085387358340) (lf 954873085387358340)) (lf 13872528070710125068344) (lf 981891932693938220)) (node (node (lf 101716168319113) (lf 9076743918260092289038) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 1062958370958917682) (lf 5436448841) (lf 5436448841)) (lf 3326221) (lf 6641602564839673528336)) (node (node (lf 11879653521) (lf 1062958370958917652) (lf 11879653521) (lf 11879653521)) (lf 1794253) (lf 3162443) (lf 107756703195156)))) (node (node (node (node (lf 40134926016521) (lf 111059332055090) (lf 40134926016521) (lf 40134926016521)) (node (lf 134152768102564) (lf 738675004102967322) (lf 134152768102564) (lf 134152768102564)) (lf 1990891) (lf 3440993)) (node (node (lf 82209907429036952849055752) (lf 945832893064839180) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058205) (lf 9224480007033692536858) (lf 12685058205) (lf 12685058205)) (lf 16846348531) (lf 774708756574732316)) (node (node (lf 104464276209806) (lf 738668406630416398) (lf 104464276209806) (lf 104464276209806)) (node (lf 13490512009) (lf 9003074048749571244070) (lf 13490512009) (lf 13490512009)) (lf 2072701) (lf 981891933230809140)) (node (node (lf 97318390243469) (lf 882795691481792532) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 9002902928456405270596) (lf 64327135043605) (lf 64327135043605)) (lf 3195173) (lf 7822194193255813709854))) (node (node (node (lf 10403029131) (lf 74770146295816) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974287311014) (lf 8707610884998695272474) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16644636840) (lf 3539313)) (node (node (lf 3557007381) (lf 7231862344203410636812) (lf 3557007381) (lf 3557007381)) (node (lf 12819292335) (lf 909817289648783396) (lf 12819292335) (lf 12819292335)) (lf 1117027414004367540) (lf 810737553727979550)) (node (node (lf 810740302977712260) (lf 738668407033200654) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 1098986069003108394) (lf 42336231399437) (lf 42336231399437)) (lf 16980484285) (lf 1080966176089964602)) (node (node (lf 25841409253391) (lf 1107976775717404692) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973401673) (lf 9224317901636362715206) (lf 5973401673) (lf 5973401673)) (lf 3162419) (lf 9371756731943835041836))) (node (node (node (lf 112709673787525) (lf 9076536749378697986056) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622809) (lf 945840589646479386) (lf 16711622809) (lf 16711622809)) (lf 139104396091565) (lf 3391869)) (node (node (lf 10330573028833030774792) (lf 891789696731267084) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1630403) (lf 9224281854147646013476) (lf 1630403) (lf 1630403)) (lf 140204310421719) (lf 783720904101576748)) (node (node (lf 10920724719606218145800) (lf 1062927584633176078) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695823) (lf 1126029657402867754) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 1117009266760155220)) (node (node (lf 3288703017) (lf 134148203626516) (lf 3288703017) (lf 3288703017)) (lf 14698569931) (lf 3178821) (lf 9298276000423524368428))) (node (node (node (lf 96216999387275) (lf 9224317867551502254088) (lf 96216999387275) (lf 96216999387275)) (node (lf 137451705688218) (lf 9076689881661633511450) (lf 137451705688218) (lf 137451705688218)) (lf 139654084772046) (lf 918823943845543952)) (node (node (lf 981886983952621706) (lf 9002893890470824935436) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5302198343) (lf 1098969576328544294) (lf 5302198343) (lf 5302198343)) (lf 2056315) (lf 810743601377476654)) (node (node (lf 32438747504683) (lf 9224480000436622770190) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416017) (lf 945866977925742642) (lf 5436416017) (lf 5436416017)) (lf 3457297) (lf 7822194185559232315408)) (node (node (lf 3959857203) (lf 945866977925742612) (lf 3959857203) (lf 3959857203)) (lf 2072789) (lf 3293515) (lf 747682203089248282))))))
set_option maxRecDepth 524288 in
private def p24727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ac1964cb3867a2f9e5f383289963064419e8caf99560ca2656c5e30c3e116a655c5f70c022fec654c55f194f04c4644c1831903054c0db814c98ef00fc00a82dd001531d616e8c4a98e3111c16f86508ce3188c3384c6d8a3e122422a4c5f9916315c0db8261030d30ae19c8341067a233c336c01705f119860ca834108b5195e16f864182521902328c129189519261a083288c83004c6234457888e115c24383cd1835187631c861c8b3704842cd41038246040a2a2c2b30a89161e2aa85868c77048c63a4631878e31da315c12318e1189e0918c2a8c4b0f1c644431586ee0c5230cc555190115fe2ab857e8beb156463645dd8246317a27bc55709ed13d62ab84f489e3155c27841078246041a082c1230209042609181088a8f154c2a34099824e0262279c55709e5027e093809e891b1564246448b8ab2122a070c12501c1037609280dc8a4f1554293452b8aaa14aa292c5550a4914a62aa8528891f156424745958bba16522e7c6250be915de2e785768aeb18642ba456b8c3215aa302c63b0c0916ee31d85ba8be719442f946158cc21852301c6610c05173633085cc8c2719b4309424b8c62092a310c6310c81187e324862a8ae319242b845698cae15a220ec62708391876310841c8c37187c20e45d98c3a10722ebc61b08390b362ec82cc8b8f175c166424b8b8e092a2e4c5c9049516e616e85b8822b048408a41178242045a04ec12701390bde00b82f6994b0a5c6244c7b851a31ea04dc12701350bd616e82f486670b8419942f985ba0be21c7c2e3071d0e36171838c87170b8c1c54bdb8ab22f6a179c2dd05e50c1e16f8306860b0b7c182439185c60e42197c2e1065d0cde1708336829b04ac0a6433185c20cc219ac2e10669053e095814e82a304ac0a8413d825204f209dc12902750506094814098cb0b7463245d582be0b342ea85a98ca216a2651c51f0a35193e244835f0905176e166841d0c9e176a650c0b91541174616682730b96174264fc2cd0bba176a64ec1190119326e1b683088a3300f4050806888af111c28c851f08ae12242404c8b8086322a64cc33d05d1196e31985bd8cda16f21c9c2e30725142e196850b0bff196c2ff4c9786720ca262bc11918ad32560068c4699270e5c175457b8c3215ea325c6310c9519663188658992306440c240298052035a647c33908c5323608c80d8991704640484c1b86be0cb23e6c5070f991e1660d81848ee71e143c380770ee5322609180c7048e0382643c1f3015132160fc80aa892315642484c8383e606ca640c2930a5131960088c6498ff10c4219803698fb0b9c1bb8346862b0f0c17383148c2f048c14380f10209166e08a83db0c2e166a63dc555095e14aa63cc2090426275a2c6c58d05d531de06385888b0318f431285808137079c1c0809a98eb317c637852a98e70b7c008831d05e931c6149852b020a31be33385938c4a164a633c4990851309616f842897bb0b7c24e8bdc8acf159c2cd4493984a124a62ec271030916ae09185aa8ca70f140918249018e16ae07085830209161e149852718ba13ca0adc15b0b0e18ec2d54589824a319a06fc2cd01be17542c2c6510b09159609286530aca1622306c5650c19171633685c498db07742494c6b808a002a634c44108fd317e14981088aff12ac62f45638ac615fa30bc5670c2d165e336859698cf03842c181088c8b195c322413f825204fa2c4c58901b9319619082f48b1b305409845838b1a19842c146398ac618e202bc057001516b62b385ac98c701040054c61808e002a2f5c2eb0bbe17aa62fc28d0a553176326865f8cc2197a2cecc5b05d9156e2ad859d0269316e2f48c0b026930562d185e78c32179a2d2c5a5182a0bb262cc49d0851315e02180fe98ab046407d4bf3867e2fca629c3b506113146021800a8cd7084c09a430985be0c222a2c5530a0e10742a2866b0c35313e14c8c4d856e0b6a625c49b085131260f481b285df0bbc1914c47807e002a622c2dd07ea0fdc17c45d38ba60b32621c2dd05ed3106094812b02f930fe16f800a8c9f159c31345618ac2193a081cc330205188e2b28623083919ae336866a95bf2b9c1ea8ade987b09bc46d4c3b888611a261cc26b117930de24f8428986b110c2144c338b260b342b285d8986315342404c2f856e09e25f8c32917e206122bcc5790cae17e232dc6190cb530ae1498c2a8b9719b42e54c2d888e10a22a4c553082e1522615c555059a04242e98c298cc21632613c5590922309616686390c76175a611c5550ab2115a610c41d0c2619b430d46118cda184260fc6330c0f19b43034c1d88ae19562d786298caa18a260dcbf1065517be2d7855b0c52116a2d9c6190bdd15762ae85b2983306fc0c345b9807a2ff22afc55f0b71305e2dc82e9182b157c2f44c13865a30465f88186981f195c2bc4c0d876a03622fdc6490bf5302e2af85a498130b8400a834d05f1301e0c88c05826a300e5fd85ae98030e5c1764bff863610e25fec01500152fee32a859c8adb19542b64bf9814200f40474bf797de0cb25fac33d17e70cac5f3cbe705d12fc62db8bef8c3217fa5f6c33d17d70cac5f4c2ed17cf17dc2efc6550bbd2f96080805497c700f40054be1867a0bb22f6c6570bd916ce2d9818497bf19242d94bdd876a0e4a2d3c6570b4d2f6e1be81e50921) (q (ReplayFast.packedGroup 6 0x32bc5ba82091a2a333c4824d1585ba04ac05a8bfd14f132be0c8831b060a0d7c657833906820bd400a8d1391de3446058889e89df111c0958c751776173418d83ad03f624541a084ee9a1f15742d04d0d8946000c685c2f907ee0e420ffc42d03fd342605888908bb70a8c0d74457957a02c44d041ff8bb607fc22b4cdb86562c161e68b04994702c44cc45db885a176a582c391072a0bb22cdc4110b35176e0ff817d154e176c4098aa2902b0fbc1c84813867a204c194835f18a5204e2fb85df19ea20461da83068bb705f455384a3088e176a30ec3a705f1176e18d877900060e8c62141ff82fa06440ff833d085610b440a88131022111c66387310b42178c09a813105da0f0c18985b70b5e2fbc3148329065611641b9840d0c3a2f6a189c3c304860cf40c8818503060a0c1578cdb03b217dc2ea832906560c4c20685da902b13fc0c8833d102a168c2d085e717de2f7c30f82e906520cac0c2818308b20dcc20681dd092218cc30980f507b520560c8833d026a04c440a85b70b5e179c31482e905da116c22c83c3018612bc5ed83a10c1a18f240ac8150946064419e84470e620c2c182835f065217dc31483e1194520560c88183030a0cf440a844719b61cc42fb8b049a0f16dc660c5e717de0ba4582ccc1065107fe0be81ff1a0610ac216838b16093416251839087170f841c54d03885610b4587438b8946340a0ffc38b02fa0ed40ff4c9786be325c17a41ff83fe16dc5f7842d160e0c6c182835f065207ec1a088d283ff06440c28447085a2c1c18d8afb03f6234c0ff8cce9a070e8c1c8438b832205f4184835f0b9a0e2c2db8bef065a10b41e68d01160d0e2e0c2818304c2111c1b68d0309460f841c583ff0a35340e58381bf12cd3406251839299fb05c40a6417d82fa33f267fc0b9144133f605980b9133933c60ca88bc996f05c4119814e8c97111c63a43af83920e260b6814c82fb05f41c483af0c960cf41c48cb699a3043407d4cb781722e7e05989d4875f0ebc65b8cf10322111c66385a10bc632ac0988135065633440a983cd07aa05340a78a69039208cc6758b6504122e7a678ccb7075a064467e8308996f0cf41d78191196e33c222ac57b0b6d0e260be84550712192e22384ef8322331c2d081311956054c194814d029e0d7c0db8223030616bc31484590912192c277843a99fb0d7c6574389832232ac1c4445582fa0ce41a0842b19fa04ac16e845499fb0c6c17a80150172191222ac455002a311c67dc0b719cb02e452d4455817223aa0c9c45908aa064c2934ce38aee17a266dc2af17f6177c314813502620ba422c8283048607641be8c2699430c241838aa586be0c2c5f347e58abe060a3edc31b06091f160ac81308f870044621465b8cb607121c4c389065505f6216817c8c8b02cc44b45cd86360c1a0bec17d041d115e2158aa4841f10ac3c041fb802a1f020bec17d1942111c27f819103f6083c182835f0f8a0cf43f28bf0841f06443ed41fb8f86126c0c884ff06360c1405b835f06da17342d185b7026a060c0c2820f03f6115a2e6cbef06520ce41a082f5002a02e4466445784c20db418d819109fe06dc2e681350b3e168c2d0864517de187c22b854308e6134427784388b9b02e4107c283055e203c406894715fe09cc0dd820f0b9a174a66cc0b7146d1f8660181828f871f84182835f088e06443e18cd917e20cf43e24cd9888e1f0c27f87c50fcb064419e8cc706521cc42d085e30bee04d409882ed0c520a0c1cb845908b62f6c293865f0c691f8622381910f861f6e18587310f8b02e457a47c386361de400187c198861e461fe82f48993082409a417d875e131426784c7099205f43c0c0b915ed1de616e84288e630cf41748cc70bc505f61d6830906da0d7c183831f089a32840c8873119b2111c0c28183036e05f43bc8481092e10c43f081af059e0b5411f47798a9a11cc11f82530f0105f60db844702fa1f94218848082fb0abc24d84730a1a05f416c82d5048202ac0d787c10f8a1de40ee828919c905f627e843b0f8607c40be4731875a0c241af8cd903220eb4184836d05be111c226879108521cc43ed82cf05a615340d786fc8fb7047c11f825101a91cc6184836d0e62336c06c47918322061413082df088e10a400383e90a36101c07e4781855e08fc16c82d50482093412880ab035e1eec3c887810fb60a0c09281db19c533e619e82ed070e0caa338c1bf0305151e33885469947061422d8261194533de194835f060a33d61858c9899e7088c0a9814e99d7339c6754cf181722d92677c119011533b631c849099cf09d46734ceb8936111c28e851b0a9a14c416d4ce9842a059409f4ce784ee0b6a600c33d180133960938ce38702309a326c64d0cbe149a670c1c919bf058c0a64cdd86ae0be266cccd90b6d336e2a6811e99b32fbc1c4832c99af0d0466ac09500a5334e059899c99a30cf417683850655333e0c88341198e168409a4ccd8aea16da5fec03f17f9332e0e8814c99930cf46588cc706be178c182830b05d1331e5ef85fb0c3e060c1948459036e193a662c151029e06dc0a98cbe998706dc0a84cc186160d7c1824cbf830632f660181309977126c297851a9973060c22c81b70912120a325c48308fe06dc2a1818309a2192c2da4ca78b4616dc6534cb7875a0c241af8389196b) (ReplayFast.packedGroup 6 0x4e40a64d8f82d2094c0a74d8d83da021c0544d8b858615426c4c00f02ee04f22bbc5770c5d361e0078177027d36160e881509b0704f414e813e9b0305a40a74d7f99ee23b26bec29f00d935ee18882e89a03096c06943eb87d634026bcc38f07ea0e4a6bbc173029935d60f8829705b535ce1cf82ea9ae3119420184669adf014c01185690add35b61f583349ad70cf419444dd89ba07ea6b4c4471895359e1db84a1071d359602784531ac7041c637852889c70b0c27185509ac3097c072458383f202b206ec58301b933360ca8c99199a060a682c3eb1a09357e24a8d5d058e11fa6aec4950905356e1fb83fd07213566036806703e602aa6abc44106b6355624a846684ff05c411a814e84fb09b41388986844309f4167827e843f088416a821e9aa7343c09a4d519aa218ba321c5e70c85026e083809b0ac616423c4c00d0f1135462af81849a9f06446624c9d808632726a6c3d904e2304a6a5c6290bed35260ca87c28a33003428c4d478c3e11626a2c57b0b45350e02383ed066911560c3807d88aa01f26a0c0d1011534f60078d3c9a7f09b40c34c1198220ca269ec167027934ee10981329a6734cc2324d39831e19aa69bc5df0b5d34d622084289a670ce40c487c38f860ca2698c33917cd34be0958c369a5b316c1744d2b82a6062409845b58cb216d2694c33905d1349e16f812b085134960948428997b32f40c24d238c72164202ec04301f201740454bf797ee16da690c3b90611347e1dc83069a3b0b745fec12b17f9346e0b3814c8ca3110c3284d15888a01041a983329a07022467a42f5802e0bd267ac2c5023d2056018825b01c91e9e25188148f1b0d043be878d003a1e9a66cc11b039a024265cc5770c0130ae32f85d29843341c0c2405b80b6128c171817d025230b2467c3ef1a011e4619e8cda8f130b8c623478185c63142189c29d03d20b6a02dc42d0f02016c189817d02521e240b48d03160e0b7c19e87911a0e06540c388d315f6004c13588cf14791e26215817d088e1e241d78c75029e07440e78c2b19ea308462fc9f501622dd2610c00f0026317c0c181951a22308262fc5b70aea317c47d887512ce0d043f247899a062c1c3c48790961f06540c14791867a341c0c143138f02016c0be842b062605a43c88d028627005c09e8189030616dc5f7831319722c3a60fc365183e1242618c447039e30c265ccce1002e32e262fc33d1a0d1e06215842d0f0130ae0b481291896001409f813d19d230aa3c0c17d00b61e0466c8c5f0026345468cc0b91a2f02cc4eb4d15817233dc5cf8d070166060c0ca889699ef0d0419e88e898e30e5c4de4c5f82fa31c405c8af7075e05a462f4c7182fa31c46648169029e33d609f813d049a0a7410e4cd982fa31d4664478182fa005c3c08ccf875e05a465ccc7518bf053c09f813d039e0934615c29d05b51e063c887809843004c4774c018ac213da1edcc2107b525261b08328919f311c469420f816a29b202dc1b702fa31d402d842d08562c3c216820e842b085409f47318bee177c5f0405b836e05f402d8c75085a05f43c888cf160e252c223836d0e61233e3c8817d085a0b7c60088cf06520cac1af83cd07aa252416f8c010166341c4908c5f130525264a48c8b146d233e16f8c010bee177c4678be1072e31c405c8afe919f18042af85f70c522524223836d1972065405b88cf0cae28da600c12906820cf446789490ee7004c5f1405b836e05f463a8791085a05f40db805b160e111c19e8afb0ee60ca41af8731860a120c18584350e621e260c48195027a004c469477385be04a42fb877311a6004c00580b5007e28f23b9c6290ada065422c80530912025464b886080b7016c63883aa80b701c416f81b7089a0c946008c2b06520cac1af8075060a0c7c02d80130ee5016e094805b00151dce053835d070e1e2202dc071088e120c2438435092e32142a6813f027a0a740d9805b007e047c3b94c2b85be30aa600c5f70bbe3002664c0b9198f02cc4d84c99832a014a600cc7101722bd46008afe992f05e418f843c985704a419e8c2b0026002c01f8cd898eb05a40a647e5832a33523c8c17d05ef005c16f831b0f220bda3e1c7e50c01191e19087c280df0ed41f08d0080d701bc000806a83ff0ed42e6417d82fa07fc2edc2e3088e04ac268c4a3085107ee12984fc832701a42ed806682fb07fc0be819302fa07ec566833d088e04ac2158ad305be312c57184d1032a230c323832906560d7c1e6830519ea178c5ef8c75036e061c13080f5145200fc08680fc98eb053421a84828c8f17dc2ef833d05da13be1cf89a489a310ac569833d198e178c3238cf7067a17dc30086290abe116c22c8183091206dc24081510a86088c64c82ed061612a418383ad09a107ee223812b02fa31d40fd43138636325c18241fb898a10ac569831b060a0d7c0fd88c3032a0d0419485f70c521164244843d087205c427e419389de064c2158447028633240c88829104e2e7419e8731198e16842f1813502620bb418984af0bdd33262238191199232be5b48ba9816227a20c9c4ef0856111c0c8814309fe2ea44148827173a0cf46588cc719561cc42d085e306560c2c1b9813502620bb4206815306260f0c311843d0b5e199c244862903252ea6223819102560b7c6258cc9175113be215844709de))) (q (ReplayFast.packedGroup 6 0x18464347f99802198a3fbc7f710461fe41cf882a8fef3b4c3fb839b10493b4e1cb83990ff53b461db88ce9d9f0e946e945f58c7217d2626c24d1899337e0e38cde9d9b073c69e4e639cc6060a765c1691c2132960d08ca495bf2b7c76583d507ae2e92765cbad07b22e8256fca7514da0f4c5354ad795ae28c451483d3144d2b5e56f83d907ae2b5a58acb15163a28f41ec8b12962b2c541eb83d314752c5658a8a44961731c45838b0b073626ca638cecb18e226e2765c39f07322c62764c1f901513b1e24a83ff08c538562238e1498b70bb40cd8c5a9d8b0e643774ec3867e0caa760c2bb04f53afe126825309793af6110827b057603ea75dc12b1d6e2bc275cc129043d3ade05889ae9d6b04ac0054e5d872e3972759c041008e22a274dc0131d3539fe2208e7e9cfb011c73e44938ab2124a268c2e109a118ee2aa863a8f1304ac3c44e51808e3942716c0471c593ac61e680fe97c70b7c5f14eaf808237fa693c49b0886349a756c29704f13aae29685149d530d9c1844ea785c204ac2258c4a9d4b05cc0a74ea3800a333a750c12b18d5365e0228d969b4f12646d34c3b8a5a30ea74fc49508713a760b9843c8ab706242ad4e5188963942716c44b1c593a6e09f814102ca067a74cc44918cd3a5e32f852a9d2b07446ae4e93893213e425d4b5387aa2d4a748c52d08c53a3e0fb80aa9cfb111473e45438a86376a746c49508793a2e127823e9d1338042604e87892a39aa742c5150a360af413c4e838a5a1302740c26f16bd39fe1b68c9b092a137c23f4e7d869e0f9c19a4e7b87a609b46094b1587aa2c5273cc1f31c351e8e3d181309cef08246fc4e2b840638aa73ac4f909cd39ce24c84f9097d39c60868d5889cb13e42724e6f8a5e12f2736c36d03690c4e6cf83129cd70db40e884851b0939a62258e449bff11246ff4ca1867a3282694c30b1a51399e135826f1571134622584d095ab082c56a4e658772326a731c65508b1398672d8ca69cbf06440c147318e6235aa72ec39f1395396e19e8cc08c1f16543074e599c8204d272bc1351cab33042d14e5387e2375a637cc6f0c3139461f883349c9f066c726c3430202338c1764e4b9a8e0bb2724c0a100cd391e2938c6f0bb939161f283510669390e15f81d49bfb09bc5a44d979b2e0da46fe4e418aea168a71fc1950309338e67180549c7b0d0c0cd80549c77152c28e4e3984262e4271bc18f198938d611e8cc48c27184c2944e2f873238ba719c399072e2842718c207114532260c78c891b8d057e5ed815f0b5a18fa4e7c209040e273a309c65d0c260f72717c397139d38b61f883369c57147c3f14e29840e2732653c191194d389e1038df89c4b02840324e2384d606123d1c7a308b135ce1888d729c430e7c5e74d479a8e178a70fc065080a01a270ec1f503f201a270dc29d035d3866655832a9c2f08f46a74da98c8636a2284c5210a111f8e09a845b0f47187c2d047a185fe0ca23ccc23b039e05423cbc2c709cd1e4e15b8e1681e71e5c079879301e21e8a079c0f30f311e5e3cb87e301d61e82680c2331a02053a70bc2b902a138562a585149c27019c15180689c2308f40a74e0f83da02aa706c29700d5382e2f482ec923f247c4a04e0997c215742f14e078856258a0d1c1ab03460b6a48fc0b1123d381605989249c070c441754e0187ea0ff419a40db81b600926ffc367066637f61fb83369adb36d46b641478306051c0984dfb863e0c1a5f6c3d317d937e61368c909bef09b40c24c91832230146484d1b86ce348206fc12501bd124e093849299a300fc6684545881e15120b3c1671a3518ee149863a9b7304a46dc4df5888e30da6b2c2911ac918ae2aa862a89eb0f2c27a4dc3888a370a6d5c4471b5506961e581a49abb11046ae4d5f8882357a6b6c44b1ad937ce16485509be3125421d4def842e04ea6f6c1c902a137ae11e81509bd307a40ea4de783ba12426f2c1eb057e052c0ea44f5849213d206fc3cb0492037a249c1e70702124a6f1c44118cd1e6607487989bc3010419a4ddf888612542148ddb0a1a118a6eec4a1076e0e4a6edc441092a12026ecc4a107660e4a39ec73b0e7a34d26ebc44500820d4c19a4dd5874e374e24e839098d70b846354dd182f204f26e7c4f90871348e27c843a8c9b348c08244f78c9a13da6e6c6391b35372e1fb8cba9b9337244d4839915a137261cb839b133d371e0c7813080a3048c09380509b8b095c0724dc386960cd26e0c23d1b0936fe14e82189b7b0a940f481ac8bd717ac1804dbb832a0d043c24db983621ba262ac00118a9337600a8cdc9b6f12ec12c84c09b6b128c6ad4db388920cda6d8c00d17c536be18d843c9b5b05a421e4dab8a9611fa6d4c521073e084c2594da789f212f26d2c1071802163a20dc41b056a045a6d1c2930a4d36860c481349b3f0954126814e836b0c7c18241b183620b5c0da4d9d83d607bc21d4d9b83ce0e042484d99884a12ec25f82a104aa0b6a279c2e305be0eea0d3c2df05c20dba0d2c24909e506860d381a105b5067e0cf81a505b5365e0228369066512161848483090a111c2714d9388920dac1994d3d8472054268dcce10149059e00781671a7a346c670813f039e364c1894d9582ce003c63a813f1a7a053c15f824d0625364e0078d9304a2053a6c9c0a900653646164811e8273) (q (ReplayFast.packedGroup 6 0x232c0c888e68edf1ba4094804d06860d0433c80a91b262e945b38b391bf22b2a3a6cbb1167a09b45b546a5823203e2349c91d11e209b4472468f825209545154689892a1192343c0f10c620e5c33946778ec61cdc30b850518dd19ce77f8a4e8ca704a454c8a310322295a318c0f1153a294c1368a62896f2a1c54783d315390076094821f07f2100c06e84070542177409484b70a7214bc00e8218850b1abc17386aa84ab09540cd818f14a1095645a819111590076001800700da108c19a82f9084e0e4416882d90482095412b824d04f603f400e86f50d321d643a486b3018e013c44e88a101bf0cf444c401d8006001c036812b02522b5c58a801d0d3e1adc34e86870d4a1a9c2ab81df02b20ab414280de803b000c17c8adf003a02b400d86310ce619dc3a686930f8e1ccc07886528cef013c19f83430d16031c50046738dde013c3a346318ede18c405d86948c63000c00380c707321a3c07888b2803b04ac58a812915ae000c019801d0cf219fc34086730cee0a3c02781590c61007600182f915be04ac58a812915ae24043b786890e6e1a5436a80f1003a20c2344c0c707321a240ac883692231d1c06386929203012c02686e88edf227445383d9111d17760948eb90ede100c20385390bb91dbe14e80dd084e149609484b98976096410c4125884604a425c81b081bb108c09483fd07fe244406e8049024a06c414e84b988c607d40d640dd92020fd44b4840107fe0ff421180071c0204a456c8eb908d2118c25384b91b7e0a74168824104aa095c06e86b30d721a1c35b8d8d07961fe429240dd894e2c246d2876f017603726d2c4a7017618ea584c003000e1a6434d82930a56199c2c9810701ce03c413c868e920310041fe8129089a24042eecb090361037609184270846155c1e580dd0e9e1dac36e85dd09fe145428d827901ce0f7423987568bbb1dac0958007025209ec07e874115ae2c5414381590b11037606e85dc87bb10341b883dc9b1b13fc282827b0d4d2b6620083fd15b22c2600180070252019c73c806c95b30fd478e896982523b3c10f491182520ea410f4125824a100434f83fd0dd2013433c890107ea1bd421183ff08d2000c003806d0256244419f832716122cf43768d8d0dbe06fc4b480850d7a03ec0758a6e9223108c1ff83fd08d2001c70089011e2e2e02480c401024a1a7c1ff83fd0dd2108c001800700da0fd470082030252087c25c8f1b074a24041a1834113ce2b2c59c8101192229ac13080fc920304a448089111181240637d844f0df21bd42138423067a0c9c47d86ed07a62402488c427084623844768df919222444130851a920324042398514824b04a4092821e959f3c7427bc12909ee063c458cb4d067e2cf227bcacf067e2b62116c3d507a631bc08241a589fe09ea092c42307fe0ff42348003000e100403683f51c020e944588125052a32ec07e81a5045a1d3c3b58741009e03c445a422d82523c7402787490e662b5c2828229831e2d7a0d2c00701fa1acc35c86a70a0a28540578a98824b22c425c84a708460ffc1fe8469080204ac09482190482095412b824d09ee1ae435b869d0d0e1a942aa82910a56077c09286630cd2327c2b081a5045a08a457e44f78252086412b88b1074a12e4253842307fe0ff42348003000e100403683f5051e369478e804f0e9213dc3a64da58e9e1a6c02780bb114122c625c8f1b094e0ffc1fe8003000e100403681291e3e0a3c790874f0ede013c458829504320b44120825704f21a6c07383cb1b4922c61fa83ff0ed60ff43a783a50802108c0038e01197603f43a08adf01e20cf44584f2187fa0ffc2008f1f051e0e9425c84a70846000c003806d07ea380409484530e921d3427b8295197603f43998ad70a0a03c40cd88b889ef04a410c82d10482095c34983cb09ee13fc282827b0e653c7e35c84530d553c7648980b911e13c6e213800307520be420184ba813b079c04e4f198bd2302c2f18bdf19113c5e0588a009dc700247714efb81aa3bec06c4f15831e1322789c9bb01622bf2788c18f0269217607d829904f513ae1da8d78861308f41dc8309060e05440a7843708fa13aa0b7c16b02de0b6a41ccf0f10b2217410588389e1f3c3c4388213107d3c3e1048207109138ee24f84471c753c360c78cd49e1714e42604f09893a0e9c6854f0785c6128c61a405785be00340948dd102f2015c782c31f006d3c0e51b842d14e53c0605c8a469dff2a4c1368a5e88ab06fc22a4efd81722962230c39717d50bd600b813d05ea118421e4c8d8232323406a8efb84a2039218ec31d10213be609a8ef79c82335277ac4431a5d3bce1d988ce9de30d2c22284629ba3003c6e84d93808a364a687c18f1a1e371a777c39517d53bb630083288fc714843f14eeb9a72063c6874ee98b461f12773c15902653b960c78bf0985b0b8c6164ee3800e30b2178c2f1072135261a081bf1a913b7e24f8ede9dc311046924edf888634925fbcbf703051696335839f0b49385624f8e148fc31f843e24edd956602dc50f4edb82ca053a76cc33f17d53b5e2a083f91d9d3b560fb80ac9da709c41368a2098c30b0406b47c7851e0a1c3e34c0186ba100c232469185c231821eec3270bb218541ee436585fa0d92347c68f0d22002a415c32707b9209615181ac8d871b04361800a9047) (ReplayFast.packedGroup 6 0x108c75c80f51b960a5400e80dd0a4907e636e862b0d3905fe05c8ab281eb046c1fb8969044a0a3c11480f50a0a1acc0bf826f04e204044e1417f82360fdc06e828f045203d4282875912d21acc112800703f203f40bf84271ab63ae425381290ce6065c22683550c560e64524818f1445065e0248129066d03d6114896902360fdc0bf81f9044a0a3c07a81970092001c07e84271ab604a439d86a7009619f414882ad069e0cde3478255032a287a156c12915ae063c25c42918e76000c003842307b20f5c08080eb0d863644042833713fd08a64b4811b07ee05fc0fc8225051e03d40cb800701fa109c6ad8003084604a415682290e761a9c025810101d619f43618d9113a602140c7833715ad08a60bf800712d2046c1fb81f901fa08941568387016a2cd20cbc00701fa1aec3b6874301e2141415640f5851e25a408d83f703f203d428185010e7503d60bf828f05221554112800712d2046c1fb81f901fa109c6ad801d01ba3ae425385dd0252149c33482ad01ea1cec353810113a606540c78ad7069e2bb207ac049084e12ec211812905660e1c75d88171572065c0cd80f5193e08a40ab846508661b621c3c129031e09ac56442ad82520ab2147c225000e25a408d83f703f203f40bf801d02521ae43a0876b01e20a3c3b88507055b295c0c78a30851f007406e876302360fdc3b5800712d207e407e84271ab61d0435c80f10ce60e143b38eb90976096409484d90aa20b3c10c4225800e25a408d83f703f203f40bf84271ab6007406e8eb90976089435c87630e821dac14780f1020e19cc1c3858b079e0e1428385970ece1dc426c85511be60aac08a86ca844b25a408d83f703f2037411282ad0e6e1d640788505070d0896003896902360fdc0fc80fd02fe109c6ad81290d4e1acc2828387044a0d6c1a88ad708222d4c5ad441184d606445ca4387800e25a408d83f703f203f40bf865306b622e2156c17f0522046c1fb8427003a037475c84bb04b204a4156838704320b3c20885050a061b1c3b682b101d2154408384d90b161d942cb8415022910460948427003a037475c84bb04b20ab41c38219059e05fc148896902360fdc0fc873b0d82140420880eb0e86041c2a8858b098a1364308873907630e141de83b0897329341e98a4e870f0ab408d83f7003a037475c84b90a0a140c1c3876c897325a408d83f703f2007406e8eb90e7614043a183879d2637ca18ac19918790ab60bf82911d72129c6d186670b262a72112c1d711cd05fe08d83f7084e356c4b4801d0bba037437d86ef044a05fa0fcc00703f1089600e811b084e037475c84bb04b2108c0948dcb052a08620bfc00702fe1b940fcc2951d7905fe37a869f000e0984078850501fa0e1c549411b92d200742ee80dd0406000c003842305f2102403684690972046c37486fb0d3e1b940bf804d0cf20894156844f0df207e43b742ad844a1d3419f82ad165e2d7c5a6826f07ce2942156c2ad172a2e0413883e714c10ab6136826b15320f9c5e6422587ca0fa41128265116209ac537833f150909965b5833f170108961a1834116722d9c1358a6a82ff177400e811b0df625a434f829309721b9406e86ef0dd2108c2348003000e01b420482f9084e3ae425d8259094e05fc27f85171b46198c33385f30b26041c08480e9159e031c35e844f0d161be407280cd086211cc00d86f30dce1bb417e831482ff0a4c349817f03ae039c1f381070b26199c293826d1afd075e0cc88f704d622e20ccc27104da22ba0bfc83111cd046e25c84230bba00742348003000e25a403680dd08120be408d86b90e9e1d04027817f03860f9c1f281990f8e09c441841c38252070c0c888dd067a23820e1c8bf067a23020ccc12904aa22a20bfc693159e0fa4347411b8972108c2ee801d08d2000c003896900da037475c84a7025213dc35587470e6605fc08d869304520664136818f15850666597826f018218aa08dc17f097213dc39989690d56037400e8eb9094e000c00385dd00da108c23487510522155421384bb025211443a581991202066c0ca867f155a2ae4764826f143e13e407c811b0aa1066639981290f8e232c39987c704ca1aac091800702523aec45d88db033209bc12a810701f2164c6f982cd09b60894394417f897213dc39989690d56037400e8eb9094e000c00385dd00da108c23484090ea20a4421384bb09fe0f841f48da30cba199c2de859303ae11443a58ad9020e042407489110d8a032c6c8872900e210cc23a82ad0da61c0c0ef817f03852b66094819b032a3b720ebc68f01d21b146c88071159e240433f80830e0605fc0eb82af03852b3e478826b11c913de21185dd003a11a4001800712d201b406e840905f2114c27b83e107ca2b3a27bceb9094e0a44229852b0cce164c06e801d12d2000c00385dd00da108c234840909720be448e8ad90d2613dc1f3868f04de09c459747518522109c21185170ea2114c29586670b26247458486bb0e86013c3494b098522140c56cc6a70e6e013c54ec0c102112476114891d009e1a9a3a8c1290e661d4428182290f8e066c0ca8ab8845304a4349822915d912e614a801d01ba04a421384b91d7125a6213801d01ba3ae425d825902520a7c10c48cb832209b445e483191ba236c19e826f11c20f9c456426584d2099446d47c78252)))) (q (q (ReplayFast.packedGroup 6 0x1c94351870f0526099c131822681df040c1fe83f502aa055c00380fd04d21d04353873b0e660a341478209130e03bc353428f8246155400180070a5618ec3158669009201340758c9f0cfa1b0c0de8c8701061c02134c00707ea03f421184270a360a0c113826b04da265a113c00701fa108c213851b044a089c2aa82670d66141429488211855099e2aa81230ba6197c614861904e20412113c6b90ed6048c0788617100630ca081c3fd07ea05540ab8103000e03f421184270a36380400e82270e4a1ae43a0876b040e084c0788a5d14ce18c41e983a514bd089e0ab8155000e0fd407e83fd003a15540d281230526089c387871d01e2141430c8a670cd2098c64f42278aaa055c0aa812b040e084c295865d0cca19a43038639193e06f4112873b0e661c046f48071091a1cfc23b8735081a0dc41938362844b099c1348a66834b001c1fa80fd0846380400e86a30d4e1acc10382130a0a2e1c5338b9907aa0e945c741038846109c28d801d05560b3c0928049020606942aa82250d461a9c359828d040e084c2828821185614aa112c555003a048c14985d30cbe30a42958619020e084c138870e834b001c07e801d0e4a1ae43a0876b0516081c09180f1100630cc0834103800e03f421184270a3600740d287250d721d043b5828b01e2040c405826d1005069600380fd003a155431386a30d4e1acc14685050a5219a464f882104d6202208dc0f5003a108c08d8225044e1d8c35786d50e2e05540ab812f04121bbc4ee81a50cee1d641fb81f8834b048c1498555052e051407381050b26199c1668619055606920a2cc2f04f21cac15c81450e09089e112811b003a109c11389dd045e27541cb89db07220f8c1f0822113c609f43a084af0e1d08be001835505f1089e112811b003a109c26080f504121c9435186cf0aaa0a4c254815502ae056439182270e1a13740fd84db0e361c9c1de80b50246007408285ab0b261a3416680cb056a1afa113c15702aa048c1498555044e0b342c980b50209089608d801d04261a8c0608716823703d400e811b044a1b3c34e80c90da9089600e8155044a08bc39280c90ec508be00e82930a56199431c80b1084e13045c88495091a1c84064875c844b056400e84270982108c35186af040e3c3c5c8864716da0e645c58d5b03f31254231411b803a000c21384c101ea04ac00381290ff628444ef87fd020205540ab81591092046c35186b90d5e04bc1028c7b0d3e19a464f82ab037a098c35086a71bd207a414b81ad06b6392208dc01d084e13040ac815702aa1ff44ef8a110ff604a408d87250ec604bc10286fb03f204142c785930b0a0b3431282ab044e06f4131869b0e5e1c2c3a0825103d20a5c0d181ac83f3039c1358741052e09e461782b90e5e0514385411b816a18aa080c1290dba1a740fc863b01ce09ac024818f0da21b3414b827905a606b207ac01d02021b3c36e869d01ea1b5406484af055903d600e81010d9e1b74146869d0256001c2118e0107fa0fd436986d901ea14ac33385930236081c57f8af907520e9457a8afb067e0f54083411b803a040436780f502560cdc0fc40f587ea0ff4095800704260894104828f146a03d41484101803a046c08082130e4a1a8c15d80af045d0aee253801d02561c5c25480c70e461a346b0825f09fa191c6b38b0a845f007439284270256001c21183fd07ea1c7415d841107ea0ff400e86a3000e0a5c0928049045e03ec1148ec08577000c0958007084601b423486e1031e2352114c01d0e261c9414984ff04ea359430c86e10cce04942c98049020d040608d801d084e04ac003842302020e1c1fe83f5082a081c57f8a3515fa12f407e80fb08d2118c14b82bb03ea08a220ac01d084e04ac00384230e4a1a8c38e82930a56199c2c981070092063c3708125052e104628d870f01fa14145224387803a109c09584c1163e290457f82070e2e08346ad83551615083600e84270982000c09582f908120f8c585410182360074213812b01ce0834103826b0d461c3c0808221045e130438b8b1f11ae0d6c66e840907c22c2a117c221084e000c095800708460ff41fa8515057a09e414b806d08d22352106c01d084e000c09580070846203c57f8afd101a130425e83a51c020ff41fa8afb15f211a423183d503ea1acc3b5871d0516040410680c50a56233434c865d0cd2019c6b0825f0b8a02840d182ab193e08bc0ec872d1c861c1a08dc12b02360cde05a89b0855b109c09584c11379089609589bb0256108c15684691362062400e826b04120894387804901b9046e00e84270256001c211812902360a3c14881b1055a049414b833707ea146c07e8a45146a09b4104870e866f129c00e800302560be42048983136226cc1f1820918e21c5a156c4a7003a109c09583fd1ab60d5458589b104121c5a148c01d0256108c148818f0dc21bec10484af15fa1bbc1fe8468852304ac449428f825626ec02480030256001c1ad806d031226c4112c01d04121c9435182930212164c333861904da06ae0c285af17f6132208dc003000e108c112811b06b601b40d5828f1c3a118a147c01d084e04ac00389bd1306130425e83f501f603f415d822989f60b6a112c12b1375046e00e84270256001c21189bd130613041fe83f508d203d607e80dd852e049200ec4270236) (q (ReplayFast.packedGroup 6 0x3bc39282930006001c2118e0107fa0fd4389871d03ae0404370806d031e062c081890d064e1c5411485910b2618e4333861907a614044898727074623f4239833b091e1c82114c0b5020d075e38e8725084e001c211870f0a3603f407885051531046e077802301ba108c08d83fd07ea11a40eb8101884e108c14b82270a2a0af408041d7803a03bc01180dd0846046c1fa871d000e1c9414984270e1e146c07e80f10a0a14a453386670b2602c4082411b8046037400e80ef0132109c21184c1045e1c5c0eb8229023607e400e84271ab60fdc1a780f48453007438b8725084601241ad8463048a10cc11441d7803a03bc38b802301ba1c9404c842308ca1b840eb8433031e08a63468723018e12a431d411b825207c408d41d7803a03bc04c88150e22096c072802b0cf60dfc00d8717004603743928293084611943708433031e062c391809f09523a5c2be411b852e06b207ac71d084e001c211870f0a3603f43438ade81df008c06e8099003a109c0038423025203bc07a846308ca0ff41fb835b069e07c40d684c1052e08a428d80fd04cd03d6001801d0046037404c8007084604a407a82911c020ff41fa83a903ae01b40f881af052e32ec07e80bf0235075e0eb820713d62804450818f067e36e2122c25b0006001c036806703e200ac6204229884e001c211812908c611941fe8d5b07ee0d6c1a781f1035a0a5c28d80fd051e09f413487410e6e1cec25784b683af23c40c782651b7103be01180dd013200742138433097a1254148402381320074351802303ae1ae421984350d6e1aa41e480ee83af02640118245003a1a8c001800707f2100c114806d0d3e0ab40c7822701fa075c3534245803a1a8c21984350d6e1aa41e480ef0d7214fc29e829081df09142bf84ab0ff1008e00e86a30132109c00384230252008c35c80ef08c611941fe8d5b07ee0d3c1ad81f109821abc35981ad095e0a5c28d80fd0d4e12dc282826b173103be00e86a300461ae414686b50132001c21180f51c020ff41fa86ab01de1acc1bc82d705aa3104632848b0c6a197c294852b0a0a08243538265052e040a07ac42709820a42077c6b50d560de400e86a300461ae41468099084e108c14884a7098212f429583f504ba1994077851b0a2a0af416d81eb0bea1a82077c3f50846001c700822701fa069408d4023803a1a8c04c84270006001c21183f907fe100c1c883350d661abc17c82ad00460a4429e822701fa2b7c08d820707322e22011c00307fe100c17c801d07f21acc2118007066a109c1c886a302a604a429f853908ce089c0c481f101fa06b456f8067050a04c404986a90b3e00bc2b480231071026600e8427000604ac0038423025202641fc83ff08060e4419a82f901ba1a8c357869d0d561acc156812f04861a7c152822701fa1a9c58a828302aa03bc11486b50ab2124c07a86750c7207cc2e381af0a721fda114c2a50252117c112c1f5035d03d61bc848e81df098c11240dd80060ffc20182f9003a109c1fc8391000e08a438b871d01ba0b4c16b80f50a5e14cc07782790a1e03ec39382b5018e1a3406580cd0e1a1c6c27684cd070a2f4215ac9eb1c662822077c3f9003a1c741ff87170006100c17c800701fa1c3c07880ee81eb0fe400e871d07fe1c5c001840305f2108c0038335084e0e4411380fd0e1e2b7c07880f484530fe415682290536089a114c2ad07f2001c07e8228855b14bc29982918522081c71c429193ba0824508422980060ffc20182f90846001c1fc8335084e0e44114853904ce0a3c13e82690e6e1cec25b8989072e263a147c9e304122862134c27d0e760f641eb89fe84cf081c10980c917062e6453183d90eb108a608d820701922e54530815784e21cda08dc991140228541ec827d0e75037600183ff08060be400e8423000e0fe419a842707221c5c38e80dd01fa1c3c07880ef15be03d677f8687073214e44c840ef8a5e14cc54a8a6f073e264206ec01d07fe1c5c001842707f20e44201800702520a6c113852f0a6606bc03686e1031e228448d839b1225026600e8003000e108c07a811b1c020ff41fa80ef04c2037439286a30d9e1c4c38e8293024605540ab81590452088411380e701f60a5c089846900da1b840c7890d020e0c9c2c884550e2a158c04c888b010a19ea114c01d0e4a1554213842309fe145429486650cd218e464f81bd0dfe11d42468720820309e4073822881bb03bc08d83f507fa108c0038e0101ea03740aa8157025e040423486fb0d3e1ba437a812304ce1bd437d842708461bf428a850104422e540738207041218aa133c28d0aaa099c37c847508e61b7c37681bf037a10341b88327193e18241b14267851a0de42468c270c6a06f432f86df0a5611f410486ed064e2e02080c003000e04a414b812500ce07cc0d7842303f1037621384230dba1a74146810101ba040c14b822709fe145429482bd0cce09e42c980e7020d089e0038ebc8207000c003842308d201b447840dd8092063c06e86cc81df046c1fa80f5003a109c00384230a3603f407786cf0dba1a7436886d901e214145338101840e082408040ef800e0fd407e8423084e146c1fe801d000605540ab80ef08d201b4081812f0df61a7c37286f504d203c4282820714cd040e38786e1031e1a4a077c15702aa0fd400e810301de) (ReplayFast.packedGroup 6 0xc003842307f20ffc19a82f9034a075c06f41a5913a0d0c4f341578046113400384230252069415d815708060fe41ff8407048a0cd40d88b2b13b2064414242bb834a008c226801d084e04a415d840307fa0e1c260871703221b840d8835106ae2d9c4ec839f17050aee0d28023089a0074003842302520aec1fc8245066a06c459581910dc10aee00e8713034a008c2268427000604a4392844f08a61c8437081f5036206bc15182970d460ab41fa8c4509821c5c06089d913aa277c15d83df0a420e5c5c741a58046113400e81a506f20e1c389834706821b8446d8453048a1c921c3c01d084e356c20183fd165a130438b8b310736270a1bcc1a50046113400e842302520644370834706720fdc2018405055a098414b8bf1035e0d7c0f4836383ea120a1a3c129089a06c400e842700061c4c122833d0e4a113c39081f5035e0a8c14b82ad07ea3114260871713aa2db41cd852116d20f845b842ad8e1e1a8c3928427000e108c38e80fd0a3603c42828a66834b008c2268003055a06940eb88db032236e467b82f9075223cc109889683af11340cd83411b7106961568023089a000c0038129048a075c1a3840100da019c0f981af052e02fc0d2433787b20cda0d2c42708460fd428d8401034a1ae2122c003000e04a4203806d00ce0a941224347855a000c17c8023003a109c0eb84c104262db419e8747073203245c586ab07f60e42156c01d084e356c20183fd03ae130410980b317150a1637780c90d3d055e0eb82130046113400e84270252055c1fe8d5b09822e2c5988b8303220d241a88b6d03623b120abc1d70426008c226801d084e000c003842302520a14156806700da07cc0d7829702ae13041d28e8907ea2dfc595851b01fa2e1c52e83d7066f09c439d41578426001c2118b311706380460482bb066a2db45cc83df07ce2e2c081839902ad0ab600e8427084610041fd84c11bc22e0a142c1d70426008c226801d084e001c211828509820ea47448b2b16ce23b40c883431b710a16011844d0006001c2118b31170623cc0c88e011b720be41a18b6c83af007421381d70982008c22681291386277c0c882ad0a4212bc14786ef036233744ea82bb13b20a1419e83f70e8d0aee00384231c890ab600e84270982277c22681290ec61bec0d88cdd13aa0e5c4ed8d5b07221d3c1ef833d13b1075e011800708460e5470083fd07ea075c4e189d9056a27541d182ad13b614841e9876a856b064419e8be10e9e1d242f185050ab9075e21180071c02075c4ec82ad07ea0e540118285884e108c4e189e313aa064414242ad8752277a0ebc3f507fa108c0038e01072a008c213812b0252129c0eb819113622764147851b04c206142db85af0bce2fec3e2883917c231944ea42858a360984704426780ce09160f981ae845f10b45c241d787ea3aec59a842d1c2a2cca011c22f07ea10041ff83fd0846001c700802301ba007421381d708c611a40fa8245040e08244e789c9097a0e944e58267024a012414283d507a626144e980fd09f6339a142c6b30c761daa133c007052e03f4131c0b713090916117802301ba270c1098b31074a02cc596422f804603740eb8229139e2cc410989c2845300742138f0a83af38a459740dd803a075c38b8427000608a406e84c10a7214bc201853d139a3b5c17c8b5507322cf2114c01d03ae1c5c213800304520e4468583e107c60884387822f073e26144e9826f138508be5938b4104de2922114c01d03ae1c5c0f8822f16aa0e6c4e641f19cba2cec1cd89c483af0074001800708460ff41ff840107ea1c4c35180ef02021b84234806d009e2392077c71d0d461c94213800708461c3c28d80fd01e2141452b40dd884e2d7406e8b571ab6062c1c8840101dd062e598801d07c20f8c1108b6314a609bc38740ef803a1a8c213800708460ffc1fa84690e3a0404387851b01fa18c206ecb5d003a109c003842301ba38041fe83ff08020fd45a784690d461c741e981010a362d8a06ec01d0e2e08bc04cce2f167d008e00e84270006001c21181290046100420283fb080e130417c8391066a0264231846903ea20940248061021a037438b871d01de05540c5839914060f544c9418b97460f5453841559716046e0588a0a81df008c202801d08020fec20384270982108c04c84690252118c0fa88250092018408680dd0e2619ec1bd800305f204ac1c8871716161c94254872308661b3c0aa8159013e15f43018c7d08621c4206ec423000e0cd4213839100060be406e82130412276c4ea89d9130e0f541cb875881bb108c0038335084e0e44077810301ba2e2c1038a0a81bb0f5406e41039326081c53140ef9406081c5c140dd8ed61d643a48683051a14ac1bd86650c0a0d1c1cc80b913bd026601184270802007420384c10522008c20283fb084e10041c8800305f2007420384c10e2e026415a8e331c4102665d38baf073627aa011c01d0006001c094809900460374077811b02061c5c0c581f1036206bc66e82d5052e31040eb83f70e26019c122802f0d1a1c4406382e713d5062e00e80ef02061c5c213802301ba130408d872501321b840c7818b1ab608a45e7891b14220e6466e8bae84531c5c00184a90e4610dc62182b5073e0e6c5d3418b8006001c17c806d11fa246c1cf88a08207046c01180dd003a))) (q (q (ReplayFast.packedGroup 6 0xae416681b90e09099e0258023025604a4550820b133108b6077804b0046109c1c883e307c208841068741095e1cda106c129041908ae00e8003084e13040118423025208b41fb8c4503e607e4115422d81de007407584270982012c01181290812065c13387630d5e0a34115844d069e0a144d2822d13450a1605f804a845708ac077804b004604a40d886ef04d206541058ac284cf012c0118129095e07cc35c8355019206c413486fa832f1dac257875881d7109c00e84c10096008c0018129080a0be40758abb15a2082c4cf40eb884e0fec1c88003080a0be400e84c1004604a40cb81f30e8e1d6419f80eb048308ac46340eb8846001c1fd8405066a008c213812902220434075422b8096008c0948891041622f20cbc423000e0fec2028335084e0074260818b8096008c0948101957e2b6c10589a281df109c00e84c10096008c09480dd955a2ad4105899a8097008c00e8003000e108c094818b00960374077840507f6100438982f9066a2abc19e8ab081df062c02580dd003a1c940118427025203bc2608717156a266c290839b032e2ae45598d0d155d03be0c5804b003a0fd408080ee832f062c0258023003a109c0948395073e130455a418b804600742138003000e108c094840307f20ffc20382f9066a1c741c8871703e614bc29e815795ae089c07e404b8046007421380030252055c2608717009610141fd82f9072207ca075ce8515ad012e00e81570e2e109c2608023000604a40c58267009631141f081f28097055c0c5826709fe007400186a30e2e109c26087250046001c094871d072210240f9835506ae310c0d886e104d2031c346804b01f61afc07581971151012e011801d025604a4065804b0e1a090412f872309520f142c38aab04562b12134c9a7032a2242025c023003a04a407280cd005a1c6c33d83850096230a133c01d0e2e109c2608725004604a411082670722102411381f305aa0d5413489ad15de0e6c5734269803a1a8c38b8023025209a434680c7135214844d342698c8e0392133c023000604a462283e303e5062e00e800302ae1c5c21384c1004604a4387818b188a07cc1f083e3041b3b4c0eb41f39b922b342778ae283af04a45648e671461062e00e870f0d461c940118427000e108c094871d01fa146c07885051461055e011801d084e001c211812907ea1004080870f055a03f428d826b04da28c2080c01d08021a8c1fe83f50e4a108c0ab844d020211a20abc01d08021a8c1fe87130046000c003812901ea1b840368453009e231207ac003000e04a40d8829704cd037e2138007084604a407e851b15ad008e00e84270006001c2118129004611340ab80df03ae062c0c886e1036203d41fa83fd0802019c0f981af052e1c3c07e851b04d609b4058899681eb04a4011844d01be00740eb818b03221b840d880490e4a109c09584c10e2e3374106871307ee356c202806306a22c2c351867b052603d414b81af05a607a40fa82790dfe1c8407381bf013508360948023089a037c00e81d70316064437081b119ba1c5c024872502ae04ac19c844f0e4207d40d7828105460a5c351870f04d609b4083858f0b2617cc3338da309521c8c21984310d9e1c4417383c306ee0c640ac820d146d075e06f8023089a00740018007084604a420183f907fe0914389833505f206c4370819b0385062e75d80df02ae008c226801d084e000c094872503161c4c6ad83fd09821c5c08484a903e21c8c1ab8c43086e06c436786e102b2066c32388328317007406f87250046113421380030252113c22987210dc207d40d782a3052e03bc1fa8c4509821c5c0eb8e2f05ce1c4421887230952062c5ab41d7967e14840f883e11681042605c8b5681bf042406f8157040e007421389cf09820e940d2c0b91395042608480df02ae081c011844d080609140eb88948213037c0ab8207000e108c084840307f20cd44e4410981be055c103801d084e001c21189c91c0213044e740df82ae081c104801d084e037c6ad840307fa130408440df804606440ab82070412113400e84270006037c12281a504d20be426089ed067a0a141e6878504d609b408183e9051d0a1601181570412109c2268245003a130400182f9040e27b419e840907221d240868a0b07aa040a134c1a50046113406f82450092055c10382050412109c0018007084604a41ca83f5080201b403381f3035e0a5c28d8269067a0ad43a78e470d5509a6003840107ea03f41928157040e0a141d483a513e209a44c44285800e10041fa80fd064a055c1038209050a0e8c50c826902050a165d9833714e10696011844d01be09140ab82070412109c0018007084604a40d283f508023804036806703e606bc14b80fd0a360a14003840107ea03f42118e01074a26341348a06850b02d454341a58046113406f824502ae081c104801d084e108c2608a031bc20f7c084c0b91415037e011819102ae081c104844d003a109c0018129036236e406f86fb089e1be408481a505f21304451834313d90696094844d0362100434f8423000e38046dc889d120219e42c18c65034904260948023089a06c40c88db902ae081c06f86fb089e1be41028209003a075c19e828507ea100437a869f064e042437685930cce368c28084730df90a16213800305f2130447f40df8046) (ReplayFast.packedGroup 6 0x1ecc1e1837d024603c42068623083a18f42ca8bdb1b36185c08387a50eee0324024802b1da9013608b82a5054200b43d682a70f2a048c14d87ab00d61eec1e4818b0f7e11d423987a90f620dcc1ff804d0f6a0fe43db840d01d210743cd85950c2e0334064404d86e60bf4209861b0bae17cc303831701ea006c0388075190a1dda018c377024603c428383dd081e05fc3d8841d00e216542b38031020e1e6c02680850eed062e152829b05421eac159802d0f5a01ac3dd83c9022e0a9c3ca812308060fe43d787b706ee141c207854680d70a9415086e10dc601ac3df818d085211bc3d881970a7a062a0cbc417054a0a6c15087ab05660a9c3ca84c50a920fe433784030f6e18543d780f10a0e20aa0c6c2a505421b8c370806b0f7e00b43d682a70f2a048c14d87ab096a062c26284d50f6a100c1fc83bf0f5e1edc1bb854483170b5427e411785420a9437086e30ab2154c2ab87b90f7e1eec035c2cf0a6e154423684d3085100c61588116805b0a9c15282a10f2a0a6c3d582d505020b5c201853707fe14fc1fc87af0f6e03c40c6858f0b2230a42c28563005a00c40c587ab0f2a1edc07887b30f5e1e2c03580ad015600f4036801501fa26241918991067a26341b4833080d7006c01786250f4900c63ca87af005a1eac3db80f10f66048c0358777009a0dec018878b111e229c3f683c70bb20f3c1e8889f113a11246a140318062039204fc3b5071900c600d8031013e078c3d2402d8192039440a801b005a1e943bb804d06f6078c04f418d820e041402680c90eee062e01680e4822b37342cc40e98aae048c3d983c50bae165c3d582b101d204520bfc3770bb230a40838049009a02a43bb40c981921e2c06387b281930324062878e82c309544548a1f032a28aa0abcc5518a10516006803d0a320a8c033412585323832080c25f09f903d62098364813b0e0404e40ef857e0c4a075c0b9016e298a06fc49518d103766228dc28137065433085050309018e05a80af1339013e580842b15ed012e2178b7a804710bc5a34021879a03f200ecc61023d000e02580230252018c06e80630006108c00e83ff07fa008402784690096008c094809b15862ba410589a6813700840278423000e007470083fd0096008c09481950dd20d0408040638006108c00e83ff07fa00840278469004604a41d4809b155a018c561409b803a04a41d2802302fe007409480030752108c1ff83fd0042013c234802300c602c44d340638042013c2118007003a38041fe802302520654374834306822b2a001c01d07fa00840278003000e100403680230252342445e4021803a0ffc1fa8023084e108c094851b0042018c04d80df066e0f645568e670e75037e00e83f51d9e108c0038e010315026e00e83f500423b3c213842307fe146c025802302522b244d6820b15dd018e00e83f500423b3c003840101fa012c0118129144228b41058980809f108c00e840107fe0ff41fa804b084e03d414b8227089a118c09284ff0a2a012415e827901ce013c23980630d5a1ae43558327081a0a343094063809e00741ff83fd00960a2c08385910b26181433386190e9e1d5c19383710689013e00e840107fe0fd4025876b0d660a346b140218846001c00e8e0108020ffc1fa8023084e04a407e851b01be1cec10681d7155a09bc50f401d8046109c0018007084604a400e840307f2101c17c8335072200840f98759009e1bbc15280630a6609140d84063800e04a40ab404f803a100c094802300060be4203842707f20e4401081f30e8e1abc0038189009e01b41204021884e00741fc83910846001c201833500060be42038023025214bc114853d048a089c0d880fd15ae1acc3a486f50e76013c0e1868f062a247200ec129003a109c2608023004226a40588ac48043007407584270982012c0118129045a08ac0248cdd03e61d8c357828d028a10240cb835101be0a1407381070b2216ec0318227052e1bbc010875d08a207840ce4021884e00742608129004608b4075822b19ba07cc025876309561d7c0a2819708120d4406f8063044e0b5414b86ef051a1abc024828501ce041c2c785a9086610c436a87450486077c0b0801b0042039434a4063809604a4011822d003a03ac21384c1045633740f98763051a1abc024828501ce041c2c98667028a065c204835101be0d6c13384ab0ebe048c2aa80ef084613fc28a82750a52018c3ae84330daa090c04d86ef031a0b3423a81bd0e09026e094822480c7012409484510dde018c0d7868103d2026c0df8704850b008c11680eb009605140cb822b08120d4406f801d0252109c2608cdd03e61d8c255875f08462b5c28a82bd04f20b5470a84fc828b00740948023045a109c260822b19ba07cc02580ef028a1cdc142828f158202dc510428f841609ac4c042858252008c116801d084e13041158cdd03e6051439b83f70e8e03bc02583e907ce0a14147820b04da26b2147c129157e2b0c19e8aba850b012c0948023045a00740758427098208ac66e81f30ec60a34357804901ce041c2c98667028a1cdc077844d0c3209b40dcccd3158105160018007045a08ac07583f700da007413381290046109c2608cdd03e6012c3b184ab0ebe1abc091828d0aaa01240778423052e03d423184330daa090c0a280e707d2041c13d85930556)) (q (ReplayFast.packedGroup 6 0x37c24a84b501920134286834f08c512d61b380df05c237fc754800709be34d21b1cbbf171e37fc02380b5152506ce6248363036512be1b387da82cb16dc2d785750c52014c018845882c7058c0b282da895b058c0b28e9b042e0b6a255c18f181632a20a2c0a1028912a67398e2b1d25007e2db85af0aea179c5fd805305d2007c0984493801e04f2247c48f11b210ac468448f885e10b4485448d9d662302054c0b1114101fe000803300fe02a2245cbe1067a32b2240c4a11af111ce0238d6c88df000c6fa446d8622324a22fc39d061e0baa22ec5a30b6e322222dcc8104f9114e19f8e551b8d10fe006843e88a317a43c8444f80860242226c4411aa905be0b7814c887f0b84631443780561502213c427086e1f5425787de886f12b425587d6884f1ef43dd84a90f65108e1e68e3a84770cf45f082e9072a0c2c11d441d80060b7c24d8d348837125c21d41ed83d207b470f4417847a036220ac4f9064610fa209c2dd1be90e6e253839a88231104763440f85c23a62204c2b919490f9e24c84e487c30db418243df893639ba1eec4f9093212ec1508e72842305c427d843a805f00bc74741d98322168c2db8131026a06140c1824303b2082410882af0ba10e961d2818f0322222a1ebc18f033625521eac095068633321cdc35507360e7c5b443d1831e20d21e7c3bd16f231e455e43c78a6209d21d4c36b1c59093e12780d6849309241d4426984d2063c0c888a0878b0ce460843bd877a081c10489f8877b2b544d042c7816202e450642bd858e0ae428b42818a5a126c25d82bd05020efc14e825907790b4e05c80b3130d0af624a849b0a5a0a0425d8259077e110c23182d303420fdc6e582bd066d0b4e1e283bf050214b4221846306b614b42218463053a06b41698ead1b950f1614083bf093614b425d825908860f1423183c71b7e00240d08405057a0b2407c43c787ee0cda1e2c4430a5a126c0fa8ce707d2146a1dfc52d08861a221dec65104310ea627a83cb0ac908ee7498c6d1b9d08d611d823505b50e96441819512890d1e1a3820b041222421c9c0451bfd0e3e2508392870f0cfc23043858c920d0404a85f70ada32621becd73182a34ea17ac17906420bd21bdc0b912a50de618d87c086ef14b4232431785c60c5a1bac0011e110dc60cd8cd686d32b8c1058ac086cb02c44ca427584ea145a042c2df05c202141b742b5856a20e20f8c53b05b5007600e80d4813307c404c8b5686ab276c4ef839713a90d464d28a0b0412276a1a3c8c71c6223ca1a2c017199d0a0624d8e82815702ac14081f702990cde24d84431d550cc61fa832e8577128415d4319852a1e4c6f68318864f01146b643199b3e0b6a178c3a7093a0bcc1788c42862f128469a431586220c0419683ad079a0bac1ca838c8627035c6b084e8860f360c0d94303839a34f217ec4a318590b9e01f80fe85af2a44546805b150501660b98058859b33d41f9804501120fdc19942bb876635e215bc3f5071d0ad6585815903e50ace0208e6885630a5462642ad8c8e0ff463942ab86360ecc183412982523a8c21442a7808235b214cc2b7028204fc1278d7480b3053416e83210022319401b8eb500fe0164054428f859e0b5c0ea428d8686065422d428b880a03ea142c3431af50a060438e0e84fb063c0c14279812a0d046664267867e2f9a12fc0951999097668f8aa51a4109561db83ea848b10ac4ca42419a7a08e416280d2845b10ac548422b9cc2293a114c42f14f107f60fe8132844f28e4112c42d14fd086e2178a24841b10ac50241f9831e37da0f1c33f0bce2fbc66d40f58bce03d20f0c3cd17d5077e2158ab683af0e3c1e68eee8387063c72b41bd85ae0b6410d419d847a38da0ccc5e717de1e84174419787722b920c5c343031506361368d0e8317066c696417f86723942091cad304122eea08ac3491ca1040e0da887481eb2fbc3c840f18a96111c24040cd86ea307a054c1ed015103261638550813b0e8c179838d0cda000c16e830319ba0be41c880010022107c251849d09420cd41b78071019203c4066847708fa021c04481d3020e02740ab8c57021e09ea04ec221013a040c07a8a81085e2912083c4631b7a119a07ac1b102c203d408a8107147e045e2178a7a822b1f2c3bd879d022a106a083c10706821f343e74107833222b207ac7d90f92141c3ee40cd86060dbc0668583015a12041698550819b0d7c04580cd023237cc6ed8481091210d404e80f50207289c52e8a8b149a389c54240f582c206c408380f5145a298c0818a951bf2294a083c85715321e3445c40f582c203d445488b5115e389c45640f581ea02c453040f5868219242908d4b08b902764c9898d1322223c4cb809d1309032606480f1875e36140e880ad1a810326064842f016a02bc4d840c9819202d4074c42d16f5032605789b4818f2ffc6d7825d09f90276290819504fa3544330409b832a04d42d185a117de2f7c30f809b065501ae220853903f101367718dfe8063366c2c0809c805b0314063871880570fe401582a505421edc15282a1005a1eb402687b906fa045c153879505361eac16a828105ae100c1ff87af0f660b9c1e180310f7e11f43d48de70c7a164c2e786170632032400d80e480570a94150802d0f5a01343dc8117054e1e5414d87ab05021ec41fc87b707fe) (ReplayFast.packedGroup 6 0xbf678182fd09da141417e44cb9b16376a1b6c0b914cd0bf617e84cb145e290c548851314aa138454f84cf152e143c1b644cf867a0644532826d1cee1e1454d83cd17b90db66298c0d06da133a295ce8d1a521132267ccf5099d14a619e89488a4b02c44c744d3801a134a267cc0d1be6376a265c2fd099610b450e8a45147a28cc267850f80060b8c69a8099093a0afc74581fa899710b450e8a45147a28cc26584cf947e28d471389828997143c5228a33143a136c5208a35044209b41048441092a132c10085bf0ab635c2265c4cf09960ed46068df30fd5146e2758a4e8a3310ac53c4513885e29fa287c42b1471141e530817d148d0bf617e84ed05fa14162168503817228d217ec0030a060bf45484503800610b417e8a3c813302646ed40db81ae054c06d450182d2053424c8d2308e213920fdc1fb1be1020618d8d1e80af003c0bc81b500ae325c78280811d91138627080b914b913960018c2489c3138454184e5090113ee76682da89ef36540b48345082913d66c28cf484330f7410c8e7289c32a24270842b14ed139654184e114ee0edc2158a88856f127415b8bdc89c32a0c1da8a8309c20aec54444e1950610b451d8c9b09bb37ec766811f06cd136e24e84ea89b30e541e6809e89a7000c61f44cd847a3a92261c3611b8224ca21fc003087d013619e804c8763102c1d8416b814605ac019400b8006002a25bc361182512d621789d6823702e408d44af8856285a246c0b11335114621789fa884f02cc4f0441990ba03fa1f2c219097d0f5e05c8a90874b24f41b08a88874706440c788f0872702bc4ec438f95f602dc51a438d815e270a1b4c42b173505562508e0107210136250804c825704ac0aa426b86d209ac7408a5084d709b41358a9886d32cbc5ca827114c10d9e1da8efa84a303941288c0c86c70ee406c432f865e350a0fbcef107f2370a06ec01500820372056c00305f9017e1fb83fd0719009e0fb805f004e02b2198c9f713fa14844fc426f84de2ca46fe8a4a84df0cc4137827116f90cc652d826d150109be137826b16910cbe20f839085e30bc4489818f15c10bc60ca820f1185098e1d18cdc83c30c6c17841d78006312a0d9c0031e0d062e43c809512d90586307810482ab127469a41039ace0edc1ca81e1071d03263008450809b0ecc0eb8dd8800f01cc05b844906ce12e475784b5060a346c0648435009a06cc6ff804702c206d4170839300e63b241988431000e10a425784190362122418583250206055451582cf091905560aa88b7085a22aa0aac2cf1276215451f809502b21dd2081c16107063b340a6811f036e136c252853d0986080c0818183115a287c0c58a50820716bc5fd813519fd02662708d8a80e70d9c2248103065e0ff41b18367020636cc1828449065e0c2c19c8047008201cc04c804d09720bec68d80c9069e100c2448435086206cc13181550986080c1eb436386ce040c6d9804701320e92081c4b502050cce05a825f815e276a081c1031bfe0d9c18280410972112412f8435036704f46c181b2856b0d0c26e426382aa098c5aa88e3041e0b3a131c2b506c6063c1678a8d179e09c47758a0882ab2b844618ab304c606540aa42cf8686055215ac919122a244c4598521041e307462e4103820637fc0038099009a11241708d1b094a10a212fcd1b0191040e0268dff008e01cc04c83f907ea0d9c182830b0082001c224839305c212d40da8c670192125c21884350986080c081814d036e097a081c103059e0b4410c425f89b2097c15a8343096d0ad605a8a8c84c72b841a188c284bf0e9412f83d71185083e0cd819111c507ce5ad852116ad05566a382e8819301341b384490906032423f41038aa2075424340f3832a388a039c07301330d9c629407386ce11240398333008e12bc1074073869e0ce40268367072637fc75784af008e2cec5d38967175a23ec536819504e206142db85750fca040a026c00305c235a425a83311a0a01341b38e2d09e901361c9844906ce12e47168eaf095e12d41988d05060a0f941978339080a100c70a804d036a0c2c0398ccf013203cc1b482e90bc615c421684e911a621843f2894a81e710646574099866234141b38e2d09d20e92039c099060a0c2c03982e90bc62f7c07981b70306098c26e8161032230e2079c21f0362120c24384311b22144c0aa4073843e06c418281b5014e13340398483090e10c46c88513084e03ac079407399ea06dc26985af17f6133410f82fb1cc6122423f80730a9a144c0f982a9026a04c426d82b480e713340398e6303ce1dfa131c5e317be061c04cc09909ca02cc13144e589ca238a27ac4f5151a02bc50444f5816602dc4c844ef99c60ba21b4c369016e13b6059899486d32d6448b8bab141a2a445ea839f032a39320aac4e901e70554213816101e60d44109836889d302cc05c80b7130d139659d8b551566293c72789ca89bf02cc4ee44dd982e2c3a26dc1c91a020b6a26cc8ef165a2e241a1825e89ab2c9c4ac81bf15e9083e1078b68883302dc77e43d79a5a06440c78912874b135459640cd874a22141eb893e80e71e7c3bf87d30fa2106403980cc89ab02d452744d3830613360ca8191117d0cc61b3844907fa0cc225cc0011bfd12de05a88b284bf097c0c78d2c84bf2b844a1825f10b512d61b384491aba))))) (q (q (q (ReplayFast.packedGroup 6 0x78400380b516e9078600383eb085a02d41db8b7a80d702c44c4404d83c201ac02684e109020b4c116832381721492116c4130646297c11e8d4f14c2299c1e9822d14b637ac0db8dc1126a0d845fb8189031e11341ac88ae864708b46f581b7146228a45128a21098639ea169c1e109023c04527422d9bd608f46908d0306c507860f0836514c907860f0842b0a090786169822d00d60784191838903fe2a4c52f84a5151e39dc1b6438983fe293a191c06b03fe28a20f0c1e106450db62768a8c845b0b4c03584e106da08b425184cf07120d94058898502fa26421b6c36d00d6138453f8a791496128c267817d14f50db6270806b06da01bc5278a9102fa2a321c4c50714c90db626784a30647149452f406b85a601aa16bc1c7071109ae0b98d77063e06d423b843c84570f847358435199501ae035822b14da013451484e105ae2a4c5278a5f1dfe09ac53c836d06462a321b6ce77081a2a3a191c23d1bd6370466281b7127206241b084d884d7297c5278a9305be39841358a8d0412155454742d7949e152c223849f1c2208f466284e7031206440c78433151a22cc1ad8466845712040354221867a0664653414b97de0c5207ac0f5194d03ae29a82da80d701ac16b806b01d629cc2158a6881d701ac11580eb009a052c54f8221152e29545328e271329088602684e1153e29fc1718a5514ca09b40958a9b04420c8c5f7832906720cfc65b8ecd089a068c45b4323841205c2110c35f1d2a0e920b8c5a30b8604cc67982008297052c215836c82970b8c0b8812b029615420b8c2e3029e3a940b8812b092a13f41918438822f054c0fd814e80d708ac075804d09c2045c53682211526293c52f8eff08f2362c1358209151e12542208ddb08fe06dc1af8c11067201aa23cc151198a06dc0c48d3f098e341a135c26d04d6088c10085bf0b822fec5ef8133190234fa135c14f02a2054c0db8133180634fa08bc22b01d6045c53a850314de136c5388a591cee292208bc04d045603ac28184e109b6146408b84f51cc22a5413582090402314c40885c306be0c2c23c44f58446054427a8c0c822f295c5288a530a4208241ed839f022d14665308e61148d136660884c78672113223cc5e717de0bac26c832c829707ec0a58098873b054c295422b845602b416bc519152108ae075804d09c208ac0378a6d073a0b5c527439d951e297c104849518620ebc2218cb709fa0b6c6f8853502a6118c09983391ca908ae02680eb09c2349c0378a6d044308ac54640eb945e28a423c80eb009a288c28184e114560e745188a2f143e0cf465b83b504423b4c27e805f0fd2131c3f34503809a12ce1d78441092a32dc76683b505b6017c29f846288f328a451784db01d50e76517806f01d710ac512404d809a140c07543759836348217ec5b50a1103ae1ce804d06ea287417e8a3d148a03ac5208479147e28cc73b8a3488f31284276439d809a140c026839d14790f6e5f0864309650e7617e84a105c6013450e8375148a28cc1ed8a41146a39dc1ce43db809a0bf450e8a3709c228cc25082e3081a0e762a88a3e86eb0bf40268375082628da1bac04d0a06013450e84ff10021ffc17e84e1147a06cc1ba8a3f14820dcc5194375836628fc2068a3285570dd4008c2dd0022002a026c04d05fa0aac217808119c90aae02682fd085e0aac0408a7885570b7423782ab062e28941b6ca81131629ec5258e2714b5045e4cb8993130e261473b899081d712841d38e9307f20e42026c04d1dfa013408b82fd09c20e741ed836d07a6348468f835f06160cb42fb85df192603aa1ceccff07060fcc270851b073a0f9e24c84e51a420ee423c83e68a371264110836d07a614c4217826f0e790f5e1cb8bec84370e645f6404d85fa013453682bb07ad0136270811704360bf40268a2915262a34527819104062a3c73b8a5e809b086c08b82fd09c2013415d839d885e2a0453d8a4b14b6064473b820314f9013602684e084370bf408b821b073a0c5c114439d85be14c428d83170aa2297c5478eff1cfe082449c8c19077216bc6fd8bfb0739146e52784a10a3514c616f8554843728a415d821a822f045c29883da8a270e5c28940038006316218bc003062d159e001864a82af000c0ab440f8006103a209c0030825159600186908ac7000c3b9455d80062f8a2adc00318d515660018c3689a3000c26845578006377a2aac0031bc5154e0018db08aa3000c69a454d800632522a4c0031869151e00187808a8b000c3bc4541800631da29ec00318a114e60018c668a6f000c6234533800616e2214c003085114c617e852f80060b7c6fa451f800635a2289cbe10917179c0ec440d8322080a1edc42f19c9045e17e848b022e29b45148a8f0452000c24f84e105be30d42898a8c873b3b9c4294373867a07642f38bef17c20ba46b5832b073a0dcc20683da8a27201c40284ff149e396c0ec411780060bf4783806f022e0f5c270850f867a040a254c191037e144a026ca2b009a086a245c50f0a5e08a2101c33d09520e54245859d0a3e080c6d3452f80060b7c6b445139cbe300c3e2450f80de10bc282c50514b512061db848087af10bc53442fd85fa28d4058898285fb0bf42168a6507ae10bc0ff8a7e8a0b02c44c541e186360e9c0f083f705e513b600182dd1a69133e00182dd1869) (q (ReplayFast.packedGroup 6 0x19241a08b0f00ea3262037c06f056e0ddc408831b07132bd405889b286ef204c03782b7076a13ac20f805f1e26125404fc41108c60fe404f42b782d20aec0a68cb718a6136c092c4fd08ee10ea02bc2df001e015c005406f80de049213bc2e504ed079628084f682bf07940af409b8682026a0b5c00d02d504ae171812a80070b8c00141ff88860dda039c12d00e504960ff812507122bc41da805f056e0c9405a80b1009a0f8c04f89c1136626f44cc8395082208244dd83db8a420f6a1c4c1ff064a03dc02683b509660e2465080b5165d0496192812509ba03dc283409d876a017c04e40f7876a03da26ec125064a141c09283b50b9a314c1af83e300be027c20883950a16137455187311551142e58687311645137605883b5056e0f8c02f809f137a104473b89ba835709b40c781aa85530f8c7674125864a049402683b51022314c185835f05520d9e1da84dc85532c0c2e683d904e2353457a8bf50a1606dc2a18afc824b0ed428880f79bf60ed415b8c53015603da04ec3e3013903de65b83b50b9a0b8c1d78ecd07c612cc02f82db013e087c1b3810f07fe049400c81b1001603dc1544125807e049407e451198a60d7c408830b076a173457a83e300be2f9c04f833d08222bf222dc33f08a6341c22d450d9972014a283c0b50099140e05789d4873710bc1ccc0b9016227d21aac0b909e909de1aa839b07322e2a040c4d916fd01ce039808104ee134e3d383ef05c6055a20ec0b113e510560a9841482af10040ab418181722d12039c181010209dc03984d3085e107227ac0b113fd107605889f506360b74021811907d20a2c0ab840105e50f0e059883e844f0ce40f54147867e063c66085a30b6e051a039c41d09a606045d4842f09ca02c403984f513ea272c16f822714120f0c0c88ee889eb2ed416f842d08de2f22272c0b110890606269841d04ee02042178b75191a0ee40c044d3885e10740408277017202cc4eb8c8d077210b44f0441d885e020420e84d3016239b44fa44d39cda2dd220ec081017202cc73689d686cb0d944ff80b116fd0e964f380b116cd0d9605980b913b109de056827700e60cce199804c85b300541bc42d38936139213bc073040b02dc02640e986b23562040c42f040a03a405c8277071610b40588081141909de16e842d016211bc4fd4205885e09dc0398365009a03a410284cf016224b4779842d126109de05c80e8840b10bc102827700e60d9402680e905a60b6405c80b109e90b6621780e9085a02c40398365009a0b64467806f076e27ea16cc0b1017227d416f822714120f0c1d242278886156411342d3817210bc058803f083a0b4c0c885af17f61f1416c441d816228040d989fe84ef09dc07443c39412396c4fa4277817202c4217827685b3210c26989f2840b03a405880e900e60d9402682050172227c46783b7085a2292102c0e900e60d9402682d9037e02e420e827d0b6e16bc2ba85e717f610b410289e91da227ba102c18f067e04d402a82ed05d2082410281050786183c1d044f593ca01bc4f4441d93fe128c27583b3885e27ca16cc0e9085e02e413bc9c700de272a078c42f165103a6217844701d213d40398365009a13fc07887f30fea256c4a7895f05be147c4b0817d12c6127c779854512ba144c4ac40f181d213d40398365009a03c420e827707660b4c0c882d90b5e2fec3e280ad10d90ece59688cf0766146220ec0ad16e903c622380e909ea01cc1b2804d01e20b7c20e850305a606440be85af17f61f1416c846f10e5140e16f842d084711bc599441d85be10b419bc46f172503c65bb8b2901e20b4c24f85450b6e2d942f38bef19f10b9e68b8b7485b30ab416985b705be06d42a6835f1cb63524474427780de2e22078cb77165205f45bd40e9885e03a44ad82df08de10b44b140e9815a03a4283818081d301cc1b2804d09ea1254221814301d2127c2a8854b0a8a03c46d584e516ca06dc1af8b29035a2de41cb81eb067211340c4850317ee09dc21141eb97d20ca20d6c4430a5a0cdc1fb846281d301cc1b2804d09ea1254221814301d20b7c272841d018e14640df81ad0906357c16c41ad86be143414782d903d609dc16282e7031206b45fb803f1d610b9e24a8443089a1194600851105cd143624a84431bb6155c2868d328a3310b459945078886127c27281b316e914166038e5e89eb10bc27a441b9bca07ea16cc495088e37a40ea837703d707ac16c84fd0835140e6f481a71ab913d60398b7305be11bc11744d981662762267c0b11251131e19e84c3820603a223cc42d176d0d9621780b506ca128c27583a888730cfc70543a9815e275a159c4470a8908a62168916844f10b450641e1885a2f22039c1e1075201ca0f0c073064e078421c80730896365c1144073856601ca0c0c42d171901f605889ca80e710bc21c82271c5a39441f8804706be36d423c84c305e2101407e80fb04c2044c03e807312d501f60df807d0301130e73e822688f339446da80731689089e0f0843900e6112c17081430ab2089a21cc42f017210e2233cd4500f510e60f08439008e001c52d4439816637fc4eb43e18166270a168c33906160624696411f85a2047a1d2c1bf0b6e397a1c4c0b5164d0db6215897686cb02d41b1c0b704bd078621780b703c10b4e0df8e5e845b1254083855683c3) (ReplayFast.packedGroup 6 0xf8c021811901f6113c1e6835f08d30cb42158bef08d22cca2a1c3e3055914fe2158a128a6b02c44e64531816227f21f1c027064a141c1028d8503a233f416b804302320f8c07d452f968614ae2158b508a4b0b8c28f4027840a00740138525004e081400e80b1140a10ac4f9452589ba2dca28dcba100ae2da21f4c17d1cc22dba04ec3e919ce027228cc28116f1144e2158b8c8a2310ac5ea450b832232c419e864f0f4514062158bc889ef10ac5d54227850230ec1ca822689d712ac19f8eec887312ac21c44e1977a05f45dc44dd88562e1226dc42b172513561d18cc48973271c4fb817d13f509d629a8274892710ac5994469994e2e4a230cb2d00ae2d2a1dac45b11dd0cce5648b3511ee116c5c3422b83a20464021808b1daa0532102c22b004e08141da8332840b009c1da820488ab10ac4e843b5876a07446bb43b59b8204641da44538856278220bc0a1001a00ca1fdc9c701622ca218fc2e1063d009e0138ea086d702c405a898e808b09a44e6819b1129009e022836b03a2009c6c943c59a32317a1dcc0b9084d0ede47784ab1659023e10b84c0804f023c013814c81f703fc62780fa876b0eec77d439187da055213fc27f04310c562f886010bd20c52014c3b7047a3844014831286af0edc6f58cf5082d0a2e02282e307da04641458157065d09ae1e68dd280c7018c1358a20863f111429c40db847a036c7084313894208f41db8312863b10ac4d5431b88562b72169c4a1072106e60dc82d1816202e44d242ad88562b1a135c0b1016a2602105c3ed1ba907c62908195012a1e0a008c0470021070e00a803f06ae39c20dac1f102e9047e0008378822712546b8410f87f603e202dcd1f023e348202bc057003a02c44d24057821e015c05881b500e60c9402d801d085a283450783b91a423994136835f125a3bec0898454836b00744dc41978aaa2832087c057021e065c00e85410b9a0de43ed831b00020d7c058889f031e331465580d106520cb419c83cd05e6100407d419780ae007416f8197038606d422d8309196e11042a883af092a3b3416d820b12321294136853b08ca118c0c483391841082e24a8441003a349c29a891509fa1194231820905a23a7a0dac057036a065c0e1801d05be23ec0c78309196e331411c8e87088215441d7849512ce0b6c04a81e1175a362c04c826d18d206dc083835f0789078624a84411a4e14d427e81fb08c63a7c0a98339061635ba0e1c32500b606ee65b80e50482068c6ab419780ae00740cb8e611751065e00e8196836b0c9402d801d09c9065e0588a0880fb15e403d4057803a01f201dc057032e00ec18f842d1a3e2e1202bc197007609ac57c403b855a015c1058197009a00ec16f854d0376070c18f81b503c20b4c66941e1885a347c47a41b5836a0d7c0a18abb11d201cc0c78b7107a62fdc73684d48387065c01d820b009a06ec0e18b27067e0782169c01d00e602cc4f183d31db210b413b828387ce27820f0c1e107a611842168b3107ce2cca114c0b313c5078655680731669070e16f854d11b506ee16f854d003a2da456088ef067e2cb40c78cc10b6e19c4736895c80770ab402b81bb038600ec66441bb83c20b7c105804d0a9a065c00d826b15ea203c4068947154223340c78453067e33042d185b7026a09f40c282430376070414185d483c3065c1358af08387065c00e8afb16d236540cb820b003a297c16f81c30a9a23ba0e1c01d032e2b0422d8b2c832f016c0cb80b9003a37ec1dc81e0832f02e402d801d04d62c4a02dc2ad0172016a0a3c2df1dbd016e02b82d3003a070c02d831d032e08a419f814715ce09b40da835f182206fc7368942845300746fd83b90451065e0398dfb003a10b40cb431d84160b7c2a6804c85a702e400e805b063e10b468f8b58838702e400e8ba880b709ac18e8469076a016c05c82df003a1534469833f0a5e070a02dc0b9003a0b7c2a68b1b11a60cfc02d81c3963a09b402b81b5154e0d7c772405b867e007402d8b170886015c1698aa7163208240e1446984d602e400e8af288bb02c44dc43b584d600741058367817228f218ec26b003a02e458342bb88ba2fbc32442b7807a0fdc1fd8e48807737ec18f81b500763a92105c0b5016e007412f417583460d6c234406b816a01aa087c3250a0d007600e83b5193503de1ec82711b75027608780fc807705cc6bb80cf0075021e00b800a80df0c74103820a80bf05d4249403b810e00ea00ec05f00de0ed407b80570972204400e8dc5102a04fa037c0471bfd017e02f806f09c20d9a02fc09d09ba0adc07b806f09c213ac15d8811083e2d44185805f037e2f2c15a890f0cae136c5c244e1885a0ada26ec06f07490ade03780f7056e12ce2598af889b702d427044b3816226da1b3c2bb12e108be69b82ea81ef01bc00384b301ee2be415d822e81ef03dc1b344b3800e01bc15d80b1140a02c4003806f096610b44db44b381ee001c283443b840e26da105c20b15550c764cc8209137909460588926823f0d7c1858266813f1254063406f80de13ac20f805f876a125402f809e813b314c1da831d013a0074128811f01c901be15d843b00de0ed44088c530b9a0c2c1af842d172632cc5b7443b857601bc21683b50b9a02c44088c5306160d7c5098cb313dd0dce05a837282df0b6c0e4816e86ef))) (q (q (ReplayFast.packedGroup 6 0x39600f804100fe039402b418d836e132a072c0b5009a02c44e389f313fa210413680e502560ef40bf889b0a8227940b885e703562fec6d0818c835709b42df85af040234fc1118cc2831b2fec1ce813282ff07e40c78c0481cb271c07289f713f20644653849d195615d42f3879106e22794091889a81f7192465c837080af007c1cc4041803e015c02080fb016a02c41cc898b07da11240b5ce011ba503ee02b801f00fe14c405a80b10732262c1f68dd713f203964fb8e77138d015e00f80570732037e224800280af02c400f889b003e01fc05a80b113fa015c0238a4b035629f202bc01f00fe02c405c89fd00ae0b84224842901be12847088b4502a6063206fc2e10016271c1de80191bf2033c4fb4057816202d41cc89c713f2262c73b804707da370c4fb401f803a015c06380fb00ae007416f807f000e007c16c80df01ca2dfc7308b89061232dc1d7855108823b340da84a481cb015c07d8007003e0b6406f803b0166276473081ba81bf0074053cb9f16d1007e00380fb00ae007403f80df003e0ed45bf401f8666007416f8309196e007c1e9845b1cc223c41d78ecd0aa2125422082db094a044c29d818908c60ce470c401f85ca0394184803b11da063c04a8cc51b16029c0b584950882376c0db810703060ce400f416b91da0b941ae81b117020d0c3be40e5807607fc43540df80ae001c01d80fb00fe007406f8b7f11de146c2e6811f0fb6276c1af80af009a32dc0728241031e331465580d1065a0f3420c40df81be08a208bccb919a9037e059811716ce23a41e9818f061233146558d8b065a0cac1af8cf701be099208bc7db13b2225c1af83d3031e32d207dc05704dd03d622082ac813f1254083407f813e01fc55e80b7803a06e204fc07f01f6027c0eb8b65022e2dcc05b8b75094606cc075c0f516ed02de07d809f00fe075c5b2811716e605ac47580b701d62dda05bc819103613fc0c8833d02fa2dec1018b79072e02dc24582ec82d7045c5b9816b16ee0a9c21c416b831e045c5b9817d03f62dec1cb820316f1045e08b8b75036609d45bb41179d4e2de440c881b09fe0e5c08b88eb02fe02dc0b581d916ed045e7538b79072e0b840fd8b770a92127c0bf85a3022e371a0bfc5e702fe0bb2153c395072e146213acd05054e0e5447581fb86863c64176417f82fe33ea0ebc07f013e03ec0eb81fb16ee06cc17341fb96e60b740be81e188de2dea0ebc07f013e134417341758752296a04fc09f1a4e007403f80fb02ea3a9c0eb8b8916d239845bf41d789b2137c18483e882eb159c04fc01d00fe027c063ce0512b9027e0eb832501f6007403f809f018e146c730845b171223bc075c443196e0ebc76680eb02e9031e00e82df06f211bc00a80c703f612545c4409f8612075c03f80fb013e02cc4f080b3064a00ec0be81e1037706ec4ee41e182fa078422d88f111e6110c65b84fd1d3e0c2c64985e91816044c6958df083c307fc5b588e9031e025465b8cc503c20ebc27d41ff864a00ec433845b1069027e0eb807f01f6027c1bc801509be07ee192803b02fa329c43988f50aea0dc20ebc01d00fe075c0038b7e83af01fc00384d882d7394c274410189360f1a03fc07f00ae02e40568ad2819f05cc0fd8ea480ff01fc02b80fb019e02e4080849b04ea05ac02c8ea51aee1e245ce82bf176a075c5dc852d1d7e068c1df41d782fa10345de416b82d6107405881ff13ee05f46a7823d1779048e00a8f08820302e4067807f00ae03ec27f841d016a013401f81d700b200340b98ea50f123ad41b484250202048a0ebc0cf00fe03ec02b80b9083a02d402681d709fe07fc68e836883ff02c418984b882d712546188211034607fa091c1fb0a96048c11a41019aee36740b584cd020103a600a803f06b203a420082f884eb01fc2834123888609d2067c07f00ae03ec27f80b902460f64482890311f21fc43f781b3120e0dcc067890887b3015c09180b901f601fc0c783e307c206cc5ce83d9094e13ac662835f047a106c6ae43e183620d7405683e087c702b45da43e1831e13fc5ce8369067e1bac28f43d9973a2eec140839508710da64148827173a2eec1b98bb885af02c444d4123817201fc02b80fb016227cc09181d783660e62091c2dd015a11bc27040cf82fa1034485407f80ae01fc05c896b016a11cc49b407f80ae01fc05c84d115a501fe03f82e10896075a03fc0b900ae03ec091843f02e63a946bb83991ada0fac067807e8247048c1538398824702d416b84d10246241453c818f1ca204d419c8ef685af21dc239885085670d2c72842ad8312044a02bc01d0172015c00384f481f703ec59480fb04df0074115c3e11659060600e80b10172015c4ff40fb815a03ec00380b908c103ee0568180812302c450a405d9b82009e102805d1996054c22381d1003a0f8c0488b29157a128c01382e301f62d9428581198aa22dda07dc05d07160812048c3e309260814013805d07c60ab425181d11996111c0a982b308562dbc28581b3172501761f18205003a024455e8b2903a2361466584cb1aee054c5bb8191197a09841378547023201741154091804e0c941f1820503a2361466584cb02a6150c07d804d06d20f6416b803d08d20d7c0488df301a2121c20f8d7885af124c13883a3197903ee6c281d10996150c67e82d7004e) (ReplayFast.packedGroup 6 0x2e44bc89770aaa05c2099c00b038202bc08d801101be07cc0998973025625bc713892a826724ac103813283e7037c4a841c1823607ca0b8c9751c4e24b2091c37b0237002c00881710236070409180b1085604ac0fa81fb036a0c4c50941fb8626212a0fac31313dd048e1b081231baa0f3419680b1195604ac13441c1838202c409589c5107a06d44e641c186c2048c058812b139a20f407d88948237002c0b8801101be046a0cbc4f9093a12ec1ee8ed682e30044005817101720d8405881c1085607d400882fb13d221145068197092a32dc1888ecd1bd600240028dcf0432099c1d782db05de383c709889e83eb27a442281b514110706008800b016202e416e81c103d710ac0cb41c1802206940e080b1017210ac507826d03d6088c65e41eb832228220e0c011015e002c0d2817101720d8424d80b10ace0704296828108860e544f4822703d6062419c8cc519563a4475f832d03ea0f3467541c18ace126c1b0842b03822f442a5823d1ce907060c88cb1198a08f45d541718016004405c80b113fe02e4058840f03fd04065e38e170a01036e1d680da812313e42a5810109ce0ebc11a400b80160244008814b816210ac189893082670fbc4a881b312de3244130842b1c7625c2005c0110016024409981c103f608241b080b1015a10ac1898a1b109627bc13681710b66179c0a541fb802202bc10480b1015a10ac1898541143605fc45241c1812202c40fd80108267004404880b106261152005c0110122002c08dc0b106260832054cda91ae502460f98011012202c405c80a906c2046c10489e9108a0c442158be7067607042d181330447054c7088a0c83830c442d9856b0bce2fbc180845f1c060cb41d6840b0762036c308882d105e175a084ccc5047a13da054c0b90162002c4ff40918022002c05780e705ba024405880b9023627fc5fe836104120b7405482290212168c21581350266063c0a98e11122d04262bd8bef065a227c04a817f021102a610480a90b4610ac09a818f05e23bd448b40a9815213fc1b0857b17de0ca4196833902120634489809510f9042603d80790382166a054c19102fa141409a81b70b4616842ba8bef17be0ddc6f5891681230b740578bfd02120824008800b01722d2c1b088e310ca02542158b591c2237ac0a981b708ce04ca005c0af0022024400580a8803310ac4be400b87da11cc120800b1bae00640588ddd044614fa00cc3ed1bae00640588849045a179c6538a1080330fb46eb847317662ebc71389ec8017011c1708019001509061f680b11bba1152116c31107da380c174839506720cba100c3ed1bba06ee2158b60815307cc04880a90236069405880b913d2080401f84a5141e39dc11e8cc5141206240dd420184120b841008229045a05fc48984450aa2125425281079bd60d3c083422d97a62464222818f037a32dc7668495075e0ce416d802b08c508a641b817f10fd08061048e77123221fc1a181bc834b02c40d240a9802202a405880b903ff10ac50641bd831e3be2054c44b05c234ba048c0af037a087c008804708e6026c13181ff04120804111809102fe02a2111ce7704070c4c058842b1435080629a820904c606c423980b1008a274c21b85210f7907fe05881fb862612ba0dec1bd03e702c405c892c837b06f400880af03f6011c05c81f3013607fc104820117a605fc0e18912840339dc0588a0e83ff0044057804703f606f405c81f301362f5c5e78df91c4e0d420f9c04705c2112c1f88e511b860ce41a682f103e6082409a85a30aea34bc66a842b122d07ce6978510837b0dec0578047013602e45aa80af03f607fc023809b01722d5c10481f3038606c4471820f012a10dc3c187bd037a02920ffc37b008e0fc46e18e51069a0ce405c8b5511c62d5c1078cd5041239620fdc0b909c902be00880af00ae13a452f842b06ae29920fbccc5047a12942a241d98a72144a0ebc8e903770d4c22641b586c20c4465941ab97062dfc2368b66834710ac5cb418d888608b20b5c35709b502be008816b00ae02bc1ab845281bb063c0c8883501ba21ba0b5c05706c503ae2158b6e81cb10ac47a40ab885621ca04dc49503ed01fe13b8e0280af0104283403f85c200fa020c0b5003e0b8400880b1089210a42508244807f1124214401f816a0c8a008c011003e115a010c09902a1007e05b801180fe007c0208b7d1652015c4eb80af14b600442a08b6501362dcc010849d025603aa010cecd0a822d9401f89d716f20f3c1cf8cb7075e0b6c08583db16ee11040d1844d092a0ce42328beb0536008204dc03f07da11246eb8de102d62ddc19c8b79079e06443f140118082007c4ad8b2900ae01fc475801110d20c4c0558b73013604ac5bb83710aea329a04dc18f13ae2df45bc83cf1a72026c66285a116ee2f7c0c6827c8157007c020895b00ae2ca44eb88eb002221a404a818f015e296c1f680470aca11246d98335003205ac055834b043e0f3c0d887768023010400f8b29031e275c0578a5b00ae03945b983ed008e0044224833516ca05ac19c85a516f103964eb818f00b22d9419f84ab08721694300839516f209ac7614057803e0b9c020c01f099e015c072801f0162010405a804d0f1201fc4f989fd138e226c0fc818f0b6e16bc2f38bef17f613244fc849d055627943c8812b13ed)) (q (ReplayFast.packedGroup 6 0x27344508a15052205fa012c011000a00ac00f8025016210fc056803f094212740228455194e179c05583471bf2229a055c34309560ba4317830b08b2122474e4025804a02a605889ea804b02c4056803f093a27144f88e7713d9007e00f802b000a00440128117015210ac2668b92815302a40c88ca717de14a406e40a9899a124a012c02516d22e24596843f11de0d0c1db8ca70bd215d41768e3d0182276a012c0b3099a114a00fc0110056001400f80b9004a0d84054842b015632c42668bd0815713345ac40a9974e2cec0c88108804b04045a5401f800a0b8400880b9003e10ac058854d139628340128e3481331914477407f86c20aea017c25f14bd00ae02c8004804b083c1788b54801700541ac841105f10016002800b00220094215831312c5009600280c700170014008800b004a00ac1b0802f025601fc0748311062a302c5f38339062610ac5cb844d031219ac4f0407f862e03aa017c01100560d840128005005e026c1888be7067210ac03f8b2d171a039c226407f80560044017800501360c441b080b3004a2f9c19c80a5089a062471a89c2805f002c00280a6805700940058011000a02bc017807f01320c5c26e8441008e0fb411683911a86375c2f183390ae210ac015409988822d9c023839101d501fe220886b008e02aa017c005005e0204012800500220c7c2898025063e052a017c011000a002c012809b005e01fc5c1842b170a38440a9837d13b101fe0088311000a009405780a901b634541af8277013201fa06dc011015e001401280a90882125408340a981520b84252855081530b841888e511ca60ce417485e30ae210ac237802a805f2d9c2158b6f164e38d40c4818f03ad00960058011000a009401780a9085604ca054c00b000a0044012802f015206d418980ea815310ac08d402f8152036c01740e7831238d206dc1b501f502a6433886f10da0cf4215894910e617dc2ef862917c208ec1cb8870804b002c002801105f60094054849d007e21ac5b38b8106221494595819109ba065c1ca84150b1902a60028011015204545c040a9804a0014008844905c2076422482e10a720292012c00b000a02bc00880db004a02a45c18b67170205b440f881d01ce13fc3d38b2b072a122c70140a9808e112423983ed02aa03ac2158b9717362e4c05489e0804b004405780050016036c091802482db2e1c05489d8804b045c0128b8b17122e3c05489da804b137c215831102da05c41cb8c93015214842f085e50bce15a431084b1049200940a98e11194e2cca0b8cb311c2e2e5a0b6cb351c2e2e6a07dc0fb164d048e073801109fe048c5c1881d103e2e040d5848b1655048e00882e11ca20ce408b83110856108c19b82e90bce329a08bcb2716d603ee21581911c6a2dba06dc86b008e112404d80ab872202aa04dc3c310d902662f085eb0ad2036a005c011000a02bc005809b01f604ac16e85670882155421480ab022e3b342a088ef165a02540c78495013232dc16d853b08c60ce42868948822f0b742aa80a481f7004404d83610016001405780fb074e37543d383cd032e11a207dc0110136002c00280af0246131408b80fb1712385c59640fb89be0d8407d823d0a82353c46d41238ace144c1b0842b0245026e0058011000a02bc04d83a7041609fc26e409b80160b740b68555002202bc002816d013613720b6c00b000a05b42078b811c2e2caa0b6c011000a144c0a5c011000a0296059845280572ccc78688f48017052c0028011015e002c05280e90a823b3427683170882068c2158b3313c223d424a8cb70132063c10982db037a00ac64740e9862e02aa052c011000a002c074836102da02bc10f83130a8206c41d780a501ca025407d8291165e0e8c3bb416d815e218c4378541057620d20a5c38b001504ce1898b9282370c4c43940e9800a02bc005801101220c4c26e4091808e0fb4224807d86920cd2005c005015e002c048807d023613b42528b2d01d206744774099839202646f6411b90da00441b082dd023602ba03ec0910022002c1b08005015e04cc27684a5029637ac2a081b700fa38d40c7864480fb2cd446d83d3012a01f4196414b90c638d42a083d082670d842158117024608f42a084d5165e03ec46d412397360f4c234411790de218c70b887281230b740488ef50022002c00280af015610ac59980e9031a23d419c818f022e252208dcb8901f62ff44774091800a0044005836105ba02bc048841308562e4c07d8bfd11e90246437886302fa104c439400b800a02bc005809101362cac27684a51c6a15040c788ec8137011c04d409185660202005c005001600be26f8b88801700bc00580050022024408acb2b0322037671a84dc812300142248091032207da048c0af166202440e18095033606c41d7821f1386029410987768123070c46d402f80160014435844910c603740fb400b800a02bc008800b022a2dfa005c42b088e0b746978426800b04cc08d800b015e0044091814b05f602441bd842b0172259c4bc897704da103424c84f912ea154424a8e9f1be2002400287990422054c0b6802f1b320b6c68782ef1c262222048c091085602e44b38977081a152c4ba84950359024624d842b088e02444ab41238236002c09183a7002210ac058827f1261048e16e811b001600442b381230856) (ReplayFast.packedGroup 6 0x266217842d003a2dec5b280cf0a1e2dda048c01d0265016e2998020805f0e6416f80b9005d008e01e8e248043008401180e706c9008e0108023003a10b402d8147058e10b400e82df020e02cc5c6405b803a024417b805a8123007417b80990056278c4ef89d502be276a015c01d013210b405980cd16d1008e010842d085e008c058842f02aa0c5c1cc402396f6275c18b8114804310b4010802b0046024416f8117013f02c40404023805610b4010809105be0bdc01180af020e027c05c8a08813f10b416f8107068202e4506825d013d041e23789e0815f041c44b4023885a02c40598022812300ac03fc42f078900ae010802b006f00740aa844701b900ae2178021085a02c400e82e303c100860158021006e0d5401b842f078a016e05c842d020e02c4506805b13d100de21783c5010210b401180b313c627544ef83d713b9008e5c48b69171a33dc12e4021885e00ac00e802100462cda010c01d085e01fc01b841d05ae02c419889fd004227da01bc01d16e623ac0578b64805700ac1c1842f05ee0f12015c02b05ee10bc1fd402b806e10bc01582f7177e2eec5dc890516ea05945da402b803a10bc01581750162048a03fc42f085a050c5bd8bc500fe123c0488bc302cb1484010402b803a005c16e8165016204cc4fb89f3108200ac44d4165802e0b745b9886911d62ddc29e802b12b50276009809c82bf0f4c1c34155885a11420a9c42f138d03b60768e3e82970ae402fc2db033e017a017c0b1005d04ce05a80b1125214f44c5412b801e05e41838dd0806f0bd400781791ba20c846c18c83006d048e05a898a821302e45d4402f821200ba08dc42f05cd045e2378a04822b02cc5ba4113802e3c22084c53d1259041e05c8d108203007407440fb89d200be1b5802e81d306941154021804201f2073c01d062e0242011c42f003a008c5a14025804a377206ec2e309423492011c42f003a008c05788de804b0f3401240db867a14242ff832a819f06a406340cd80b62e32063c441022502be19f810281530cfc5828ec2814b13f46f8409f88de2eaa04ec19f0279024e0e9811d01150246217847880ff10b42178bc080fb09b471f4023885a008a035c2d501390116035804480f7059c00240638086336202ec0470721016600682b680af01740024027804e0012020c2050009007e00f81b8805706fc13c402585fa3062010c6550cc1007e00e8457000a007c2178ca2803f10bc0028aa0802306246ab4005800a007c0208abf004200ac4a0801100ae2b24012812b158614a42fb85df0c5210ac11d8ac6804b2ab41b082e300b221646bb8025036e2b0c6a6833d14421f0c3c48cf080b306d42158ac3062e2b1a02bc005003e010455f802b155a06cc561817d09022b1a020c011000a007c015842b01562b1a010c02b000a007c4a0801100822aec0568059157e21641b08063155a150445e8095070a2b0c276802100fa06dc19c807b0af20ca2020c005003e2aec002802b0122018a015c0050371007e002891f000a01fc020801f0056004405a804d00ae027c24680af099a007c3c480050082004405480a504da10ac56e80931aed02be18980b1063902a61b0831a814b10ac56e833f1191027e058899e80fb110404f802080af02c44d640418892007c0208047072202c40088005063900ae02c802b002a015c16e85370a0d00ae00f8011000a00ac058807c812706dc608407d862e0c72015c057003e0044002831300fa0d840ef842b119200ac575407d8162268a02bc449003e015c02383ed00f901fe056801e80570e1442f401f85a2001600f8093000a133403f8011000a007c052802b04a202a4215897112ae08844bd40a580fe0294055c4a1007d0296002807f01520014052801f0156006c008843f019a10ac4bf888d12f6255c0fc834302c902ae00f802b04a10296056807f803e01fc049c00500221334703407f800a007c00880b9099a0db200fc005003e02a4049801f002200140528173092a01fc6918512814b001400f8093002201fc05580a48127007c002809301530b8c054409380220014015801f012602c405c89ff06c211044f481731d4a35dc24a8e8d1be20afc185825302de01fc29d8d3108c502ae0b984f91be1024e00f8011000a0b8404980a982560092049c0b901620b840f582e1004b00942a8407f899a033a012c1731d4a033c26b8df0803f00ac0028011003e009403f8b6b165e024c5c0836109d623c43c4816a81272cbc21f83a3085638d45c9407f8056009400f8005002202a4055807f194e15d42f38bef0a52024c476878907260132049c3431c7a0bb406089d880ff2cac1b0833d0a522f9c2fc85f702e635dc1858c0f0ada177c0db8be100f6024c01b800d138601fc46d40ab964e2d9c1b082bb11d21e2402240a98056009400f8011000a03ec054843f0322006c0a18d77036e397c2d78bfb026a04c42158243015638d447a40ab86860ad40af8e62815311240548003166102a621f88db0686066c2d289c280ff030471e40458a062962012c01f002200ac002802500fe011405a80b1009a1e245008361139a13ac450404580fe02d4058804d0f1201140548361196210ac26689d08153272444e8ca70bce02aa03fc0a9016a02c40268789138a279c03f8898804b001400f8025016210fc056803f093a)))) (q (q (ReplayFast.packedGroup 6 0x19c051842100960164241803500e2002406984951b2206bc086803981fa0fdc036402d8046153c03380a305b60034004802d043e01a41fe83dc805b008c2a7806701460b6c006802d0072108402580590906152c01a8071003e0404171808105ba0b7c00482e100d6023403682a50862369c08a806e811b01c400f82e305ba109416f82e1080602261fe8073898201be58587190ea60f3c1b0812280d7042c41180e680d336fc6be402d8046153c03380a302f60b6c0888421009601642418433098a04041718081001a0b8c16e8115022e2c2c10f86b10ec21a5c016824880cf108402580590906008c2a5810105c60204004800d18fe125424b819305c6109400482e108060fdc1fe8405097601940d7829701fa04ba02cc0230a9e00d403882e30102002400681d503d2028c70f40358046012c08082e30102002421082e10036033c0508bf9011a327401a854b00b20b3458a8684806b012c00480a1011a1084006847f00ce032c01a40678842012c23f80a1004610940068c7f09cd016617082e30842152c23a82cd162a00c43b44023809601a45fc81d30396028408082e301020b74212842105c2003464e810901c60b6c0a2802308fe31fc201811501e22c2c02c875b0a2a2c52011c06900962fe40e981cb0212038c16d8145001202840468c9d02020b8c0408421001a37cc03384fd0222372c756802280d3012c0048421001a01a424b81ed090501a603482e305be01bc07183bb00d60b2416180d880d70b8c16f83bb0102002411f82db01b236440358df280df0b8c16f808901ae01a46f9806f003e0b8c040823f04a60934068810700e50226034806f003e0b8c04080d301aa08fc129824d09c605ec039406f85920b0c0694035806a10d4019406985c602040258421090e11fc0f78e4303aa0b1408c404b82020b8c040804b0049019e17182dd022a045c585821f00dd012e16f82e100ce012c0048cef034d012e02582df05c202241b7404b85be0b84025806781420dba025c2df05c20dbc025847708fa0b7c004842105c200340f6836f0262019c0348e13080e118c0d7413180b204041718081084a1084170800d080a0d6c1fe84030046386c2608515025f2c5408d40e785c60b841f98b1501cd04a622e8afa824710ec57c411b85c60b7458583ab0eb501ce17182dd00e60f7c1d5407382020b8c04082dd084a12fc58580730e321b5c09786f081af0eec06b406f80de1c6208cc2e305be0eec06c410981420b8c040841709e6035c083808b047d029e08480a6822f109407883e4822b0b8c16e842500120eac20083fd07fe01b46df84bc820f038c127410185c60b7c08d82e305be0e6a078c425097e0a8425d40e78e3e1b6c09786f681c30a7c011408b80120afc160808a81bb091c2c480e10596056a04ccecd0131006600c842f129a3b2c00240cf924202c44a3409f8896027a066cce11d9a0b6c11980cc812308cc04840cd9d9a058c0a740c580820c4c013408785ba021a057c25704b604fa04fc4a3064e04a4002409b839e31d204cc01319d212b404e406f80de00ea039c21f0082003420b8033003e208c0398b0b0e321a5c358806f018a26c202dc16900b5024611c81a081033654020405b9be2363c052404b80b2334201dccc715f500961c780b506cd00462168025003a00442138b8c80230094003801d0102009402d803b00223994059804b124a06fc25487e10312355c4ee404b80b600ec0ac8011004a3994048805b00e600940c7804b026206fc2d1896517de0f4c1ba4091910e06fc25487e101ea23c2008c05b00760564012801d1cca25740df84a900961f845c4801111dd00ee01280070076007404d405b804a008400f842d1cca2b1a025c18f197d00be2178021157900ae0b083a0804b046c240802a80430094003802f02aa00942078020805f02c40178007004900be0128021081e00ae216804a804b00bc02d8025005610bc0aa844101ba0e62012c02b004a2764048802b004a0eca048c01d06a90096012802f803a02440158021085a02e41f38a0c804b00ac0128091073600bc015842f13ca0cf40818154805f0244017839a812300ac21789d7085a0a0c010405b896a00ae02d801d013e016c048805b05ee02c40154091803a024203fc2bf0f2d016e02d842f00fd016e058842f00b60b9c01082e3093a046401080131e12131c5b2405b885e016c03fc0b116e5016e058811b015a10bc02d80b105cd016e02d8021093a0b8c2a8405b80b610bc05888eb16ca2df45bb807f04362dd203fc33f0985016e05980b1002e00842178f0916e900de0bb8214805f005c7848020804b10bc4fb40218042001c017839b004900be0128021003a02c40558154804b0084216842f004a00740558b7a804b0084217800705cd008601280210201009601080250162054a012c0f100430084012801d005e0d544ec402f803a027a012c42f00fd008602d802f0042009401b80918cae03ea01bc42f073202ba012c099004a02c401b4025803a10bc058815513f224a44fe831704da00944fb407f883a2dca02dc02100b601fc009837880b7098c010402f8042004c017855d002601c402d842f07322dca02dc42f05c600740998b72805f016c0108091019a01c4009842f005d02460668071085e004c1718090819b004c2ae80af8236) (q (ReplayFast.packedGroup 6 0x14840f383a119da182a007c00b0006120426d400d80061204249400b8016003c004400b8006002c00e802f001a003e007849d0942016c02b400f80ae0b8c770400b885e04b402b842b0006002a006c42b00170c5c5804009800600ca002c1c7039a0b6a001c003004202c400e800b136a003400b89e5001e0c4c00489f3000a0b8c320889b067e05a465b89c7000202b405289f9006a017c4fb400d80060084058801d0016333c4da400b8012000c01080b10016006c4d7400b8162001400683ef0012000c00083cd00420054012806d00d2008c13680db1e260c5c00540258162002400d8002802b02c4002800d07de00240018001079a0b8c00a801b9b2a0c4c0054015804202c40368069004626cc13680170a7a033c1b0832d0bfa180432c855f0a12061407a8f12801b002400180b11bba002e010842b137e274450280011d9a32dc0b48d9518ea02740528ccb109606dc4528a1304f224c2004c00500060084058804707da3774005842b001226fa005cddd004200744da8009996e05a463a80df024a36ca002c0050006008405880b5130636541898244800b02c405a801d1315000e05a801d00060134004800b1472009c00280290ab5002e00e80ab0449002600180b500ae01342178066800702c400e80030902009c0254003885e000c02b8eb68007015c217800307da377405880368007000c02b842f036e02c44cc800b019e12cc1b08009001a00546ee8036802b0f341f7832d00d218042af81f8801b033c058883b001a26cc1318892801b0d84058831117ce10ac03b831700e5002602b842f000606dc0588999001612cc004800d015a01a2006c0cf001a0d841368ee5067231941c4400d86c20cfc7728103085609b40568b248013002421780570162224a005c0b10516322c15484b306be008c269820900d205fc13680251366354c0c4800b10760034449400b86222f9c19c844d00ed000e217800300ae02c44cc89af016220ec0588009112609f42db85af0bce2fbc5fd8f150046005424e89b3015200fc2594003885e015c05889af085e006c05680570162266402780570006061c2db85e70162002c4d98e03072a10ac6b380728017011400181870b5e2fec0588015004639dc78a8f130016224a027c0c50006061c2d78bfb0b62169c058801d108202c400e804f134205640fe8148809f00744da4045816200744fe803500ae10bc0344035804200d2001c26d000600d603480b1003a080c4fe400384da00d2000c49d002a007417185510006013c03781e5013205a46ca8c7506ba332c6f781b708f611c403d8189054a36b4047830b072a000404580b1008a280442388a113ee24bc04a833f06c21e1a022c01d05d6178c5ef85fb0306248c4e385290089022e045822f0305022e00e894f165e218c59481b5008b00742974001802a0e94171851f002a013c03781691bde0a8c04c8ccb196e31d420481b7199e00046ca849d0aa2007402280fd079a022c4e289d513ca27c4493826d096d022e00a808b01622daa045c0150162219c4ac8b2704f223a2027c021002a0e24171802100da12742a8801d01160cf40278103006e26d2045c0211e25013e010833d02060074058804e808b00540224033803a00cc5944089803a256a040c19b0186030409a8e411c7901fe158829880ef0cf44dd4073816226fa038c0b5002101be066805680db0084259406b82f23a3421e8497025501a658180b11381019e21580ab1485018609b814f01de053202fc521032a17bc03e405984663b6a021c0430d4900de21589be802b005424e8d5a802b0e9c33680151ace009a00ac3a705e6375430e80150cda037c01b849d07f20aa46db84bb098201342188dbf08d602d402c84b315fa2bc407b88cc80b300441c6404b82aa26d201bc037074e359c0898026806f02b401b83a7003a2c446b3842b164900de056801d085e2df401ac01d085e14c2019c01115ed00b62158b00804b14cc4494023937a02c457f40098012153200fc1951c960bb42f1857117be326466a81831c7e025c6cd82af0cb500362a98009801a012400d82dd05c6020400f812d004200240bb80af1b1200dc6c3803300c20eac58582590d621a5c36b8761079602ec06e4009803e00b400484210046009416282c9034e121a012c00900460b7c170802501b20afc161836f0842121a012c00909e5008e050811d01160462004c00900460284049801f001a067c02f80e10281008e00f8023004a00b60bc809c804b0b7c21082e10a9e0092011c023003e00841718081084a0024170828f006a017c162807f005a03fc58a84f9023500b6171800905c20fcc08680f880471094210854b005a00d4011851c806b007c1718081051e052a016c2df08420b842a5802586de121a011c421084a152c1fc8516803f0b8c040842508420404025803500e2007c243847f03de075416282b9004614741fc82bc80470b8c00482e10046043c1f9402385c6002407f8024803f008c2a780670146003401680e305b601642a5803500e2012c08082e301020024170811100d2007c07e8d91162a1d5438480770d91007e0888071003e0b8c16e842505be00241708297052a0a6c044806c80d301c400f82e305ba109416f800905c20fdc1fa83f900d201ca016c023005a08dc011854b0a9e00b416a827b001a) (ReplayFast.packedGroup 5 0x4e40db81d1001e000c43488eb16ca022459483d516ed003e001807b004e00040568d95002a0036007800d01c9003e215800e802b002c593886716d623a45b6895903e22dc2000c49d007e0002007c00b09022e4a006c00d002e003c00d839f00322c3c00a8e3e803306541a185b70b5e15d43148c9900aa0a3422c8d9b0a46193200ac00d032a005c1a1800f055e00642b885750bc618b4174828d08b20c34290852303ba00542484019855e06dc00b801b073e10ac217800d032a0d0c0078c9900aa076c14381050b1616442de8639038a366c3f284590c5a000c0cc80231aee2c04259801f0031008e4358873109e007e224805c803700340ca80170686003c1768e4b0bc615c45ef861f193201545878e3f051a366c14982af0a42005600a86328033004451a4017801e005c0118a53003208045a74019802e0d0c00d839505da178c2fd8023001e294c00f82e31292055c00c4023801e008c192800105520132011c01b06860e5400b80df139200045958ab1040e316a00dc34300360ba400b85e30bf6008c6e983cd17e6003c0128003148d00966e9800b0f4e0fb40cb852a8047003c529801f05a606ea00fc3cd07da3b0c5a7401b802e006c0018b3080370124007830b06221274154884d00d600fc026401786860e0c0ca8017003613bc02a8311061e0c342b785730aea303c2db862d161e38fc146845918460a2415781dd092218cc31e863f0c6a18dc31c85bd0b8a18342d6865f0ac20e84293807d0856004427881c505fe030c04080bd02ba08c412585c70242049c03c401b802e0d0c007838300360a34316862f0bce157c1748e3f061e0a1c00f401b852606541a180251932006c01182ce804b0a4c1a185710bc60ba4011c30f003f0304015401b8526366c31e85930182041200bc1950686003c1768e4b0bc2178c2f485e70bda15c45ef861f181632640288055161e38fc14681e707020a4c157842b002e01f40088d9b003e309c319863d0c7e18dc01885c50b2616b42b08075020a02fc05d82311e2205742e484f107820f2418040178526368c32e80158b96000c139400f8856003c240800b00062e4a007c01700360054011800f0946005c24080250b6e078c04f887a804b03cc439402386860654012400f89020054007800b17b206541a180231102009614283110bc613bc5ef80ec8047005c00dcd9500ad005e00a8071001e01a400b84b304aa000c5804017801e01a42518015067e040c0058b21160203242af80f2802b10bc0018af10bb6003c0018b34801f0e0c0068271001e06541a18e3f0b6e16bc2ba85e70c52014c5f282e905da0a3422c837f061e))) (q (q (ReplayFast.packedGroup 4 0x7e0028059043a0a5414f80430027000407d4005800205a409d805918ea001415180130812010c07d401380260c0c74d40138002016407d80610026007c01e831902a2001414f8065010603e200fc01300c204f466f803d00fe007c0318163053e00e200fc0130ac6018409e803d003e0a7c032808501f1007e04d8162803b0004053401b8032006c00c80211991006e00080210251006600081b8802f0004074401599920004094400f8006003600083c4801700040208169029a0c1423b8dac801302c400081a50002002c004804105ee000400683650002002c00482df008202e4007889f0c8203ea007c001001202e400589e900820cfc6838c75036e060c5878189018e2822006c0010006001c1cc400b8002000c1cc800b000e00840c0400980020e64001c003085e0024005c0b900021172004c001000610bc01d40038002010476580010856000c50680b11719000e21583b880031204005800900060004016400980020022005c001085e0022000c481004e00040b48d95015a332c006800f002a000c005801d16fa23ac594886916f22ddc0448b65068614843f2857705190036007800d002a000c0754015868a009a006c0030019003e76680271d36009c6c08027068a009c667802700023654126821d05420a74005801d0026) (ReplayFast.packedGroup 2 0x1e6ca8021000e000416f80130c82344a003c01700020ad40128195068606dc24482e90bc615c42fd8053000e12141af8d6b0315009600b8195059d008601080238122031a010c2df004219040094021801631d418581b7002e02e40598897056a277200fc0191b02006a002c01b0032001400f821700dd)) (q (ReplayFast.packedGroup 1 0x5a000c01500ae04b4001800d016e000404380010006047c0064001801e006c00f80050032007400080070042008c50480b11711001e003830b0015) (ReplayFast.packedGroup 0 0x480010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24727 : (runProg 6 (evenMask 217) (s24727,get4 s24727 0) p24727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h110 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24727 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z6299,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z7267 u74 74),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 (R u110 Z2387 110) 112),Z3670⟩,⟨⟨Z330,Z6883,Z330,Z330⟩,⟨Z1519,Z7460,Z1519,Z1519⟩,(R u119 (R Z2835 u115 115) 119),Z4022⟩,⟨⟨Z676,Z7000,Z676,Z676⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7586 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3108,Z4378⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7188 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2050 48),(R Z7707 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3397,Z4810⟩⟩,⟨⟨⟨Z161,(R Z6529 u89 89),Z161,Z161⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7400 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u113 Z2516 113),Z3761⟩,⟨⟨Z380,(R Z6912 u74 74),Z380,Z380⟩,⟨(R u96 Z1558 96),(R Z7490 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2933 113),Z4134⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7040 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1860 116),Z7625,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3163,Z4454⟩,⟨⟨Z1134,(R Z7206 u74 74),Z1134,Z1134⟩,⟨(R Z2159 u46 46),Z7741,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3491,Z5236⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6755 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,Z7420,Z1413,Z1413⟩,(R u119 (R u113 Z2708 113) 119),Z3847⟩,⟨⟨(R u9 Z466 9),Z6951,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1604 96),(R Z7515 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2997 u114 114),Z4210⟩,⟨⟨(R Z934 u114 114),(R Z7084 u89 89),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1934,(R Z7651 u85 85),Z1934,Z1934⟩,(R Z3206 u128 128),Z4546⟩,⟨⟨Z1162,(R Z7226 u74 74),Z1162,Z1162⟩,⟨(R u48 Z2248 48),Z7789,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3557,Z5450⟩⟩,⟨⟨⟨Z287,Z6811,Z287,Z287⟩,⟨Z1466,(R Z7439 u89 89),Z1466,Z1466⟩,Z2776,Z3875⟩,⟨⟨Z591,(R Z6974 u85 85),Z591,Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3038,Z4318⟩,⟨⟨(R Z1015 u52 52),(R Z7125 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1990,(R Z7685 u85 85),Z1990,Z1990⟩,Z3333,Z4664⟩,⟨⟨(R u32 Z1216 32),(R (R Z7246 u74 74) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u110 Z2327 110),Z3633,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6345,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1316,(R Z7273 u74 74),Z1316,Z1316⟩,(R u110 Z2399 110),Z3688⟩,⟨⟨Z346,Z6894,Z346,Z346⟩,⟨(R u32 Z1523 32),Z7466,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2840,Z4058⟩,⟨⟨(R Z697 u46 46),Z7006,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7592,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3130 u53 53) u57 57),Z4404⟩,⟨⟨Z1095,(R Z7192 u74 74),Z1095,Z1095⟩,⟨(R u9 Z2096 9),(R Z7713 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3437,Z4869⟩⟩,⟨⟨⟨Z181,Z6575,Z181,Z181⟩,⟨Z1373,Z7404,Z1373,Z1373⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3810⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6932,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1570,Z7496,Z1570,Z1570⟩,Z2958,Z4150⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7044 u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7634 u85 85) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3182 u46 46),Z4478⟩,⟨⟨Z1140,(R Z7212 u74 74),Z1140,Z1140⟩,⟨(R u110 Z2179 110),Z7751,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3510,Z5418⟩⟩,⟨⟨⟨Z247,(R Z6761 u74 74),Z247,Z247⟩,⟨(R u32 Z1432 32),(R Z7424 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3854⟩,⟨⟨Z478,Z6957,Z478,Z478⟩,⟨(R u96 Z1608 96),(R Z7521 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u51 Z3016 51),Z4236⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7097,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u110 Z1955 110),(R Z7659 u85 85),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R Z3236 u55 55),Z4602⟩,⟨⟨(R u119 Z1181 119),(R (R Z7230 u74 74) u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2259 48),Z7801,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3586,Z5460⟩⟩,⟨⟨⟨Z296,(R Z6830 u89 89),Z296,Z296⟩,⟨Z1481,Z7444,Z1481,Z1481⟩,(R Z2785 u114 114),Z3879⟩,⟨⟨Z621,(R Z6982 u89 89),Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7558,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z3049 u115 115),Z4334⟩,⟨⟨(R u116 Z1019 116),Z7132,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2016,(R Z7690 u89 89),Z2016,Z2016⟩,Z3352,Z4696⟩,⟨⟨(R u96 Z1229 96),(R Z7250 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2331 110),Z3641,Z5722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6413,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1325,(R Z7284 u74 74),Z1325,Z1325⟩,(R u48 Z2405 48),Z3716⟩,⟨⟨(R Z352 u67 67),(R Z6903 u74 74),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1534 32),Z7472,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2865 u52 52) u55 55),Z4080⟩,⟨⟨(R u110 Z717 110),Z7015,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1822,Z7604,Z1822,Z1822⟩,Z3137,Z4430⟩,⟨⟨Z1102,(R Z7197 u74 74),Z1102,Z1102⟩,⟨(R Z2134 u73 73),(R Z7724 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3455,Z4963⟩⟩,⟨⟨⟨Z187,Z6716,Z187,Z187⟩,⟨(R Z1386 u11 11),Z7410,(R Z1386 u11 11),(R Z1386 u11 11)⟩,(R u116 Z2671 116),Z3823⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z6938,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1575 32),(R Z7504 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2967 u50 50) u57 57),Z4164⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7051 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1919,(R (R Z7640 u85 85) u89 89),Z1919,Z1919⟩,Z3191,Z4510⟩,⟨⟨(R Z1144 u85 85),(R (R Z7216 u74 74) u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2212 u11 11),Z7762,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3519,Z5435⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6784,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),(R Z7429 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2749,Z3861⟩,⟨⟨(R u75 Z557 75),Z6962,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1644 96),Z7528,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3022 u57 57),Z4270⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7110 u85 85),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u110 Z1959 110),(R Z7665 u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R Z3260 u111 111) u128 128),Z4618⟩,⟨⟨(R u119 Z1193 119),(R (R Z7236 u74 74) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2309,Z7825,Z2309,Z2309⟩,Z3614,Z5481⟩⟩,⟨⟨⟨Z300,(R Z6836 u89 89),Z300,Z300⟩,⟨Z1486,Z7450,Z1486,Z1486⟩,(R u119 Z2817 119),Z3885⟩,⟨⟨Z628,(R Z6987 u89 89),Z628,Z628⟩,⟨Z1756,(R (R Z7567 u85 85) u89 89),Z1756,Z1756⟩,(R Z3073 u52 52),Z4344⟩,⟨⟨(R u116 Z1024 116),Z7150,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2032 48),(R Z7696 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3375,Z4730⟩,⟨⟨(R u96 Z1238 96),(R Z7256 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2341,Z3651,Z6067⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6497 u89 89),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7291 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u48 Z2410 48),Z3756⟩,⟨⟨Z374,(R Z6907 u74 74),Z374,Z374⟩,⟨(R u96 Z1548 96),Z7482,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2921 113),Z4102⟩,⟨⟨(R u75 Z761 75),Z7021,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1844 u52 52),Z7615,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3155,Z4444⟩,⟨⟨Z1108,(R Z7202 u74 74),Z1108,Z1108⟩,⟨Z2145,(R Z7731 u89 89),Z2145,Z2145⟩,Z3464,Z5122⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6750 u74 74),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u75 Z1403 75),Z7414,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3829⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z6945,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1600 96),(R Z7511 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2988,Z4182⟩,⟨⟨Z923,Z7075,Z923,Z923⟩,⟨Z1924,(R Z7644 u85 85),Z1924,Z1924⟩,(R u110 Z3201 110),Z4530⟩,⟨⟨Z1149,(R Z7220 u74 74),Z1149,Z1149⟩,⟨(R u75 Z2235 75),Z7777,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3525,Z5439⟩⟩,⟨⟨⟨Z277,(R Z6795 u89 89),Z277,Z277⟩,⟨(R u96 Z1452 96),(R Z7434 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2757 u50 50) u53 53),Z3870⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6969,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1652 96),Z7541,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3031,Z4294⟩,⟨⟨Z992,(R Z7118 u89 89),Z992,Z992⟩,⟨Z1969,(R Z7671 u85 85),Z1969,Z1969⟩,(R u48 (R u32 Z3284 32) 48),Z4654⟩,⟨⟨(R u32 Z1206 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2315,Z7848,Z2315,Z2315⟩,Z3618,Z5499⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6856,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7454,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u119 Z2827 119),Z3990⟩,⟨⟨(R Z665 u73 73),Z6992,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1763 u114 114),(R Z7580 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u116 Z3080 116),Z4354⟩,⟨⟨(R u116 Z1031 116),Z7157,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2044 48),(R Z7702 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3384,Z4801⟩,⟨⟨(R u96 Z1247 96),(R Z7262 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3663,(R Z6205 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6307 u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R Z7269 u74 74),Z1307,Z1307⟩,(R u112 (R u110 Z2388 110) 112),Z3672⟩,⟨⟨Z334,Z6887,Z334,Z334⟩,⟨(R u32 Z1520 32),Z7461,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 (R Z2836 u115 115) 119),Z4030⟩,⟨⟨Z692,Z7001,Z692,Z692⟩,⟨Z1796,(R Z7587 u89 89),Z1796,Z1796⟩,Z3109,Z4386⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7189 u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2083,(R Z7709 u89 89),Z2083,Z2083⟩,Z3433,Z4811⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6541,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1360,Z7401,Z1360,Z1360⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z391,(R Z6914 u74 74),Z391,Z391⟩,⟨(R u96 Z1559 96),Z7491,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2936 113),Z4138⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7041 u74 74) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7626,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3176,Z4458⟩,⟨⟨Z1137,(R Z7207 u74 74),Z1137,Z1137⟩,⟨(R u110 Z2167 110),Z7745,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3495,Z5242⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6756 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1424 32),Z7421,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2712 113),Z3848⟩,⟨⟨(R u9 Z469 9),Z6952,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1605 96),(R Z7517 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2998 u114 114),Z4212⟩,⟨⟨Z936,Z7088,Z936,Z936⟩,⟨Z1943,(R Z7652 u85 85),Z1943,Z1943⟩,Z3211,Z4550⟩,⟨⟨(R Z1172 u55 55),(R (R (R Z7227 u74 74) u85 85) u89 89),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2253 48),Z7794,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3560,Z5451⟩⟩,⟨⟨⟨Z289,(R (R Z6818 u85 85) u89 89),Z289,Z289⟩,⟨Z1477,(R Z7441 u89 89),Z1477,Z1477⟩,(R Z2781 u114 114),Z3876⟩,⟨⟨(R u75 Z599 75),(R Z6975 u85 85),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3044,Z4320⟩,⟨⟨Z1016,(R Z7126 u89 89),Z1016,Z1016⟩,⟨(R Z2001 u55 55),(R Z7686 u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3335,Z4666⟩,⟨⟨(R u32 Z1218 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u110 Z2328 110),Z3635,Z5603⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z6347,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1317,(R Z7275 u74 74),Z1317,Z1317⟩,(R u48 Z2402 48),Z3712⟩,⟨⟨(R Z347 u67 67),Z6896,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1531 32),Z7467,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2861 u52 52) u55 55),Z4062⟩,⟨⟨Z705,Z7007,Z705,Z705⟩,⟨Z1818,Z7594,Z1818,Z1818⟩,(R (R Z3131 u53 53) u57 57),Z4414⟩,⟨⟨Z1096,(R Z7193 u74 74),Z1096,Z1096⟩,⟨Z2130,(R Z7715 u89 89),Z2130,Z2130⟩,Z3451,Z4953⟩⟩,⟨⟨⟨Z184,Z6641,Z184,Z184⟩,⟨Z1375,Z7406,Z1375,Z1375⟩,(R u51 (R u49 Z2589 49) 51),Z3813⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6933,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1572,Z7498,Z1572,Z1572⟩,Z2959,Z4154⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7045 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7635 u85 85) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z3184 u46 46),Z4486⟩,⟨⟨Z1141,(R Z7213 u74 74),Z1141,Z1141⟩,⟨(R (R Z2186 u74 74) u108 108),Z7752,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3512,Z5432⟩⟩,⟨⟨⟨Z261,(R Z6762 u74 74),Z261,Z261⟩,⟨Z1437,(R Z7425 u85 85),Z1437,Z1437⟩,(R u113 Z2724 113),Z3855⟩,⟨⟨(R u75 Z544 75),Z6958,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1633 32),Z7523,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 Z3017 51),Z4246⟩,⟨⟨Z967,Z7100,Z967,Z967⟩,⟨Z1956,(R Z7660 u85 85),Z1956,Z1956⟩,(R u119 Z3248 119),Z4606⟩,⟨⟨(R u119 Z1184 119),(R (R Z7231 u74 74) u85 85),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2261 48),Z7810,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3589,Z5463⟩⟩,⟨⟨⟨Z297,(R Z6831 u89 89),Z297,Z297⟩,⟨Z1483,Z7445,Z1483,Z1483⟩,(R Z2786 u114 114),Z3880⟩,⟨⟨Z622,(R Z6983 u89 89),Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7559,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z3050 u115 115),Z4336⟩,⟨⟨Z1021,Z7138,Z1021,Z1021⟩,⟨(R u119 Z2019 119),(R Z7692 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3357,Z4702⟩,⟨⟨(R u96 Z1232 96),(R Z7252 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2338,Z3642,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R Z7285 u74 74),Z1327,Z1327⟩,(R u48 Z2406 48),Z3733⟩,⟨⟨Z353,(R Z6904 u74 74),Z353,Z353⟩,⟨(R u32 Z1535 32),Z7473,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2866 u52 52),Z4086⟩,⟨⟨Z724,Z7017,Z724,Z724⟩,⟨Z1831,Z7605,Z1831,Z1831⟩,Z3144,Z4434⟩,⟨⟨Z1104,(R Z7199 u74 74),Z1104,Z1104⟩,⟨(R Z2135 u73 73),(R Z7725 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3456,Z5060⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6719 u85 85),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u75 Z1394 75),(R Z7411 u85 85),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u116 Z2672 116),Z3826⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6939,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1576 32),(R Z7505 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2971 u50 50) u57 57),Z4170⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7068,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1920,(R (R Z7641 u85 85) u89 89),Z1920,Z1920⟩,(R u110 Z3192 110),Z4518⟩,⟨⟨(R Z1145 u85 85),(R Z7217 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2229,Z7767,Z2229,Z2229⟩,Z3521,Z5436⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6786,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),(R Z7431 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2754,Z3863⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6964,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z7532,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3026,Z4278⟩,⟨⟨Z989,(R Z7111 u85 85),Z989,Z989⟩,⟨Z1960,(R Z7666 u85 85),Z1960,Z1960⟩,(R u48 (R u32 Z3274 32) 48),Z4624⟩,⟨⟨(R u119 Z1194 119),(R (R Z7237 u74 74) u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2312,Z7826,Z2312,Z2312⟩,Z3615,Z5490⟩⟩,⟨⟨⟨Z309,(R Z6837 u89 89),Z309,Z309⟩,⟨Z1489,Z7451,Z1489,Z1489⟩,(R u119 Z2821 119),Z3974⟩,⟨⟨Z634,(R Z6989 u89 89),Z634,Z634⟩,⟨(R Z1759 u114 114),(R Z7571 u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3075,Z4346⟩,⟨⟨(R u116 Z1025 116),Z7151,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2035 48),(R Z7697 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3376,Z4775⟩,⟨⟨(R u96 Z1241 96),(R Z7257 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2347 u111 111),Z3654,(R Z6125 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6499 u89 89),Z141,Z141⟩,⟨(R Z1355 u89 89),(R Z7292 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2411 48),Z3758⟩,⟨⟨Z377,(R Z6908 u74 74),Z377,Z377⟩,⟨(R u96 Z1549 96),Z7486,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2924 113),Z4114⟩,⟨⟨Z764,Z7028,Z764,Z764⟩,⟨(R u116 Z1847 116),Z7616,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3156,Z4446⟩,⟨⟨Z1114,(R (R Z7203 u74 74) u85 85),Z1114,Z1114⟩,⟨Z2146,(R Z7732 u89 89),Z2146,Z2146⟩,Z3467,Z5209⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6751 u74 74),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1404,Z7415,Z1404,Z1404⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3830⟩,⟨⟨(R u9 Z460 9),(R Z6947 u85 85),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1601 96),(R Z7512 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2993 u114 114),Z4186⟩,⟨⟨(R Z931 u114 114),Z7077,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1925,(R Z7645 u85 85),Z1925,Z1925⟩,Z3202,Z4534⟩,⟨⟨Z1151,(R Z7222 u74 74),Z1151,Z1151⟩,⟨(R (R Z2236 u108 108) u111 111),Z7779,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3531,Z5440⟩⟩,⟨⟨⟨Z283,Z6799,Z283,Z283⟩,⟨(R u96 Z1456 96),(R Z7435 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2759 u50 50) u53 53),Z3871⟩,⟨⟨Z565,(R (R Z6971 u85 85) u89 89),Z565,Z565⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7543,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3032,Z4296⟩,⟨⟨Z1010,(R Z7119 u89 89),Z1010,Z1010⟩,⟨(R u110 Z1970 110),(R Z7672 u85 85),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3318,Z4656⟩,⟨⟨(R u32 Z1209 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2318 u46 46),Z3619,Z5503⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6861,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7456,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u119 Z2829 119),Z3998⟩,⟨⟨(R Z666 u73 73),Z6994,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1765,(R Z7581 u89 89),Z1765,Z1765⟩,(R u116 Z3093 116),Z4362⟩,⟨⟨(R u116 Z1035 116),Z7165,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2045 48),(R Z7703 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3388,Z4802⟩,⟨⟨Z1255,(R Z7263 u74 74),Z1255,Z1255⟩,(R u112 (R u110 Z2378 110) 112),Z3665,(R Z6221 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1312,(R Z7270 u74 74),Z1312,Z1312⟩,(R u112 (R u110 Z2389 110) 112),Z3675⟩,⟨⟨Z335,(R Z6889 u85 85),Z335,Z335⟩,⟨(R u32 Z1521 32),Z7463,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u119 (R Z2838 u115 115) 119),Z4032⟩,⟨⟨(R Z694 u46 46),Z7002,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7588,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3115,Z4394⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7190 u74 74) u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2084,(R Z7710 u89 89),Z2084,Z2084⟩,Z3434,Z4817⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6557,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1362,Z7402,Z1362,Z1362⟩,(R u113 Z2518 113),Z3763⟩,⟨⟨(R Z400 u80 80),(R Z6915 u74 74),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1560 96),Z7492,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2942 u89 89),Z4142⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7042 u74 74) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,Z7632,Z1871,Z1871⟩,(R Z3179 u46 46),Z4462⟩,⟨⟨Z1138,(R Z7208 u74 74),Z1138,Z1138⟩,⟨(R u110 Z2168 110),Z7747,(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3496,Z5314⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6757 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1426 32),Z7422,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2713 113),Z3852⟩,⟨⟨Z471,Z6954,Z471,Z471⟩,⟨(R u96 Z1606 96),(R Z7519 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2999,Z4218⟩,⟨⟨Z941,Z7090,Z941,Z941⟩,⟨(R Z1948 u46 46),(R Z7653 u85 85),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3234,Z4562⟩,⟨⟨(R Z1173 u55 55),(R (R Z7228 u74 74) u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2254 48),Z7796,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3572,Z5452⟩⟩,⟨⟨⟨Z294,(R Z6822 u85 85),Z294,Z294⟩,⟨Z1479,(R Z7442 u89 89),Z1479,Z1479⟩,(R Z2782 u114 114),Z3877⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6977 u85 85),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1712,Z7550,Z1712,Z1712⟩,(R Z3046 u115 115),Z4326⟩,⟨⟨Z1017,(R Z7127 u89 89),Z1017,Z1017⟩,⟨(R Z2002 u55 55),(R Z7688 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3337,Z4674⟩,⟨⟨(R u32 Z1219 32),(R Z7248 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u110 Z2329 110),Z3637,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6405 u89 89),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1321,(R Z7276 u74 74),Z1321,Z1321⟩,(R u48 Z2403 48),Z3713⟩,⟨⟨(R Z348 u67 67),Z6899,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),Z7469,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2862 u52 52) u55 55),Z4070⟩,⟨⟨(R u110 Z706 110),Z7011,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1819,Z7596,Z1819,Z1819⟩,Z3132,Z4422⟩,⟨⟨Z1099,(R Z7194 u74 74),Z1099,Z1099⟩,⟨(R Z2131 u73 73),(R Z7716 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3452,Z4957⟩⟩,⟨⟨⟨Z185,Z6645,Z185,Z185⟩,⟨Z1378,Z7408,Z1378,Z1378⟩,(R u51 (R u49 Z2590 49) 51),Z3816⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z6934 u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1573 32),(R (R Z7501 u85 85) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2962,Z4158⟩,⟨⟨Z883,(R Z7046 u74 74),Z883,Z883⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7636 u85 85) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3189,Z4494⟩,⟨⟨(R Z1142 u85 85),(R Z7214 u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2189,Z7753,Z2189,Z2189⟩,Z3515,Z5433⟩⟩,⟨⟨⟨Z262,(R Z6781 u85 85),Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z7426 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2734,Z3859⟩,⟨⟨(R u75 Z545 75),(R Z6960 u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1642 32),Z7524,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3018,Z4254⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7104,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1957,(R Z7662 u85 85),Z1957,Z1957⟩,(R u119 Z3252 119),Z4610⟩,⟨⟨Z1191,(R (R Z7233 u74 74) u85 85),Z1191,Z1191⟩,⟨Z2295,Z7811,Z2295,Z2295⟩,Z3591,Z5476⟩⟩,⟨⟨⟨Z298,(R Z6832 u89 89),Z298,Z298⟩,⟨Z1484,Z7446,Z1484,Z1484⟩,(R u119 Z2815 119),Z3881⟩,⟨⟨(R u9 Z624 9),(R Z6984 u89 89),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7560,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z3051 u115 115),Z4338⟩,⟨⟨(R u116 Z1022 116),Z7145,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u119 Z2022 119),(R Z7694 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3372,Z4706⟩,⟨⟨(R u96 Z1235 96),(R Z7254 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2339,Z3644,(R Z6035 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6421,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,(R Z7286 u74 74),Z1348,Z1348⟩,(R u48 Z2408 48),Z3735⟩,⟨⟨Z354,(R (R Z6905 u74 74) u85 85),Z354,Z354⟩,⟨(R u96 Z1546 96),Z7480,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R u116 Z2867 116) 119),Z4094⟩,⟨⟨(R Z747 u11 11),Z7019,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1840,Z7611,Z1840,Z1840⟩,Z3152,Z4438⟩,⟨⟨Z1105,(R Z7200 u74 74),Z1105,Z1105⟩,⟨Z2136,(R Z7726 u89 89),Z2136,Z2136⟩,Z3458,Z5089⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6720 u89 89),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1395,(R Z7412 u89 89),Z1395,Z1395⟩,(R u116 Z2673 116),Z3827⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6941,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1582 32),(R Z7509 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2973,Z4174⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7071 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1922,(R (R Z7642 u85 85) u89 89),Z1922,Z1922⟩,Z3193,Z4522⟩,⟨⟨(R Z1146 u85 85),(R Z7218 u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u75 Z2230 75),Z7769,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3522,Z5437⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6788,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7432 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2755 u50 50) u53 53),Z3866⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6966,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),Z7536,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3028,Z4286⟩,⟨⟨Z990,(R Z7113 u85 85),Z990,Z990⟩,⟨(R u110 Z1967 110),(R Z7668 u85 85),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4632⟩,⟨⟨(R Z1195 u85 85),(R (R Z7238 u74 74) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2313,Z7830,Z2313,Z2313⟩,Z3616,Z5491⟩⟩,⟨⟨⟨Z310,Z6841,Z310,Z310⟩,⟨Z1502,Z7452,Z1502,Z1502⟩,(R u119 Z2822 119),Z3978⟩,⟨⟨(R u9 Z637 9),(R Z6990 u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R Z1761 u114 114),(R Z7578 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z3077 u52 52),Z4350⟩,⟨⟨Z1027,Z7153,Z1027,Z1027⟩,⟨(R u48 Z2038 48),(R Z7698 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3378,Z4784⟩,⟨⟨(R u96 Z1242 96),(R Z7258 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2375 110) 112),Z3658,(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6501 u89 89),Z158,Z158⟩,⟨(R (R Z1356 u74 74) u89 89),Z7398,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 (R Z2471 u46 46) 48),Z3759⟩,⟨⟨Z378,(R Z6909 u74 74),Z378,Z378⟩,⟨(R u96 Z1556 96),Z7487,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2927 113),Z4126⟩,⟨⟨(R u75 Z767 75),Z7030,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1848,Z7617,Z1848,Z1848⟩,Z3157,Z4450⟩,⟨⟨Z1121,(R (R Z7204 u74 74) u89 89),Z1121,Z1121⟩,⟨Z2150,Z7734,Z2150,Z2150⟩,Z3488,Z5211⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6752 u74 74) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u75 Z1406 75),Z7416,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3831⟩,⟨⟨(R u9 Z463 9),(R Z6948 u89 89),(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1602 96),(R Z7513 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2994 u114 114),Z4194⟩,⟨⟨(R Z932 u114 114),Z7080,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1930,(R Z7647 u85 85),Z1930,Z1930⟩,(R u110 Z3203 110),Z4536⟩,⟨⟨Z1159,(R Z7224 u74 74),Z1159,Z1159⟩,⟨(R u48 Z2243 48),Z7780,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3536,Z5441⟩⟩,⟨⟨⟨Z284,Z6803,Z284,Z284⟩,⟨(R u96 Z1457 96),(R Z7436 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2760 u50 50),Z3873⟩,⟨⟨(R Z588 u11 11),(R Z6972 u85 85),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7544,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3035,Z4306⟩,⟨⟨(R Z1012 u52 52),(R Z7121 u89 89),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1973 u104 104),(R Z7679 u85 85),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3322,Z4658⟩,⟨⟨(R u32 Z1210 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2319 u46 46),Z3620,Z5505⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6864,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7458,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u119 Z2833 119),Z4006⟩,⟨⟨(R Z669 u73 73),Z6996,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1770,(R Z7583 u89 89),Z1770,Z1770⟩,(R (R Z3101 u108 108) u128 128),Z4366⟩,⟨⟨Z1036,Z7170,Z1036,Z1036⟩,⟨(R u48 Z2047 48),(R Z7704 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3393,Z4804⟩,⟨⟨(R u9 Z1257 9),(R Z7264 u74 74),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 (R u110 Z2385 110) 112),Z3666,(R Z6223 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,(R Z7271 u74 74),Z1315,Z1315⟩,(R u112 (R u110 Z2390 110) 112),Z3680⟩,⟨⟨Z336,(R Z6890 u89 89),Z336,Z336⟩,⟨(R u32 Z1522 32),Z7465,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 (R Z2839 u115 115) 119),Z4050⟩,⟨⟨(R Z695 u46 46),Z7004,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7590,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3121,Z4402⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7191 u74 74) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u9 Z2090 9),(R Z7711 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3436,Z4868⟩⟩,⟨⟨⟨Z179,Z6573,Z179,Z179⟩,⟨Z1371,Z7403,Z1371,Z1371⟩,(R u113 Z2519 113),Z3764⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z6916 u74 74),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1561 96),Z7494,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2946,Z4146⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7043 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R (R Z7633 u85 85) u89 89),Z1873,Z1873⟩,(R Z3181 u46 46),Z4466⟩,⟨⟨Z1139,(R Z7210 u74 74),Z1139,Z1139⟩,⟨Z2170,Z7749,Z2170,Z2170⟩,Z3500,Z5318⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6759 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1430 32),(R (R Z7423 u85 85) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u119 (R u113 Z2718 113) 119),Z3853⟩,⟨⟨Z472,Z6956,Z472,Z472⟩,⟨(R u96 Z1607 96),(R Z7520 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u51 Z3007 51),Z4234⟩,⟨⟨(R u51 Z943 51),(R Z7096 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1950 u46 46),(R Z7658 u85 85),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z3235 u55 55),Z4594⟩,⟨⟨Z1180,(R (R Z7229 u74 74) u85 85),Z1180,Z1180⟩,⟨(R u48 Z2255 48),Z7798,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3585,Z5455⟩⟩,⟨⟨⟨Z295,(R Z6829 u89 89),Z295,Z295⟩,⟨Z1480,(R Z7443 u89 89),Z1480,Z1480⟩,(R Z2783 u114 114),Z3878⟩,⟨⟨Z618,(R Z6981 u85 85),Z618,Z618⟩,⟨Z1723,Z7551,Z1723,Z1723⟩,(R Z3047 u115 115),Z4330⟩,⟨⟨Z1018,Z7130,Z1018,Z1018⟩,⟨(R u119 Z2015 119),(R Z7689 u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3339,Z4686⟩,⟨⟨(R u32 Z1221 32),(R Z7249 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2330 110),Z3639,Z5719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6407 u89 89),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,(R Z7277 u74 74),Z1322,Z1322⟩,(R u48 Z2404 48),Z3715⟩,⟨⟨(R Z349 u67 67),(R Z6902 u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),Z7471,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2864 u55 55),Z4078⟩,⟨⟨(R u110 Z707 110),Z7014,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1820,Z7598,Z1820,Z1820⟩,Z3135,Z4426⟩,⟨⟨Z1101,(R Z7195 u74 74),Z1101,Z1101⟩,⟨(R Z2133 u73 73),(R Z7717 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3454,Z4959⟩⟩,⟨⟨⟨Z186,Z6647,Z186,Z186⟩,⟨(R Z1381 u11 11),Z7409,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u51 (R u49 Z2591 49) 51),Z3817⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6935 u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1574 32),(R Z7502 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2965,Z4162⟩,⟨⟨Z894,(R Z7048 u74 74),Z894,Z894⟩,⟨Z1918,(R (R Z7638 u85 85) u89 89),Z1918,Z1918⟩,(R u110 Z3190 110),Z4506⟩,⟨⟨(R Z1143 u85 85),(R (R Z7215 u74 74) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2203,Z7760,Z2203,Z2203⟩,Z3517,Z5434⟩⟩,⟨⟨⟨Z267,(R Z6782 u89 89),Z267,Z267⟩,⟨(R u96 Z1444 96),(R Z7427 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2748,Z3860⟩,⟨⟨(R u75 Z548 75),Z6961,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1643 96),Z7526,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u51 Z3019 51),Z4262⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z7107 u85 85) u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u110 Z1958 110),(R Z7664 u85 85),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u119 Z3255 119),Z4614⟩,⟨⟨(R u119 Z1192 119),(R (R Z7235 u74 74) u85 85),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2307,Z7824,Z2307,Z2307⟩,Z3613,Z5480⟩⟩,⟨⟨⟨Z299,(R Z6834 u89 89),Z299,Z299⟩,⟨Z1485,Z7448,Z1485,Z1485⟩,(R u119 Z2816 119),Z3882⟩,⟨⟨(R u9 Z625 9),(R Z6985 u89 89),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1749,Z7565,Z1749,Z1749⟩,Z3052,Z4342⟩,⟨⟨Z1023,Z7147,Z1023,Z1023⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7695 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3373,Z4722⟩,⟨⟨(R u96 Z1236 96),(R Z7255 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2340,Z3649,Z6065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6489 u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,(R Z7290 u74 74),Z1351,Z1351⟩,(R u48 Z2409 48),Z3741⟩,⟨⟨Z365,(R (R Z6906 u74 74) u89 89),Z365,Z365⟩,⟨(R u96 Z1547 96),Z7481,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u119 (R u116 Z2873 116) 119),Z4096⟩,⟨⟨Z748,Z7020,Z748,Z748⟩,⟨(R Z1843 u52 52),Z7613,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3153,Z4442⟩,⟨⟨Z1107,(R Z7201 u74 74),Z1107,Z1107⟩,⟨Z2144,(R Z7730 u89 89),Z2144,Z2144⟩,Z3460,Z5116⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6724,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u75 Z1396 75),Z7413,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u116 Z2674 116),Z3828⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6944,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1599 96),(R Z7510 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2985,Z4178⟩,⟨⟨Z920,Z7073,Z920,Z920⟩,⟨Z1923,(R Z7643 u85 85),Z1923,Z1923⟩,(R u110 Z3194 110),Z4526⟩,⟨⟨Z1148,(R Z7219 u74 74),Z1148,Z1148⟩,⟨(R u75 Z2231 75),Z7774,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3524,Z5438⟩⟩,⟨⟨⟨Z276,Z6792,Z276,Z276⟩,⟨(R u96 Z1451 96),(R Z7433 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2756 u50 50) u53 53),Z3868⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6968,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1649 96),Z7539,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3029,Z4288⟩,⟨⟨Z991,(R Z7116 u85 85),Z991,Z991⟩,⟨(R u110 Z1968 110),(R Z7670 u85 85),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u48 (R u32 Z3283 32) 48),Z4642⟩,⟨⟨(R u32 Z1203 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2314,Z7831,Z2314,Z2314⟩,Z3617,Z5492⟩⟩,⟨⟨⟨Z320,Z6849,Z320,Z320⟩,⟨Z1508,Z7453,Z1508,Z1508⟩,(R u119 Z2823 119),Z3986⟩,⟨⟨Z658,(R Z6991 u89 89),Z658,Z658⟩,⟨(R Z1762 u114 114),(R Z7579 u89 89),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R Z3078 u52 52),Z4352⟩,⟨⟨Z1029,Z7156,Z1029,Z1029⟩,⟨(R u48 Z2041 48),(R Z7700 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3380,Z4800⟩,⟨⟨(R u96 Z1244 96),(R Z7260 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2376 110) 112),Z3661,(R Z6193 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6503 u89 89),Z160,Z160⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7399 u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u113 Z2515 113),Z3760⟩,⟨⟨Z379,(R Z6910 u74 74),Z379,Z379⟩,⟨(R u96 Z1557 96),Z7488,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2930 113),Z4130⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7039 u74 74),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u116 Z1854 116),Z7624,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3158,Z4452⟩,⟨⟨Z1133,(R Z7205 u74 74),Z1133,Z1133⟩,⟨Z2156,Z7738,Z2156,Z2156⟩,Z3489,Z5215⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6753 u74 74) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1408 u89 89),Z7418,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3832⟩,⟨⟨(R u9 Z465 9),Z6949,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1603 96),(R Z7514 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2996 u114 114),Z4202⟩,⟨⟨(R Z933 u114 114),(R Z7083 u85 85),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1931,(R Z7649 u85 85),Z1931,Z1931⟩,(R u110 Z3204 110),Z4538⟩,⟨⟨Z1160,(R Z7225 u74 74),Z1160,Z1160⟩,⟨(R u48 Z2247 48),Z7781,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3553,Z5442⟩⟩,⟨⟨⟨Z286,Z6804,Z286,Z286⟩,⟨(R u96 Z1458 96),(R Z7437 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2775,Z3874⟩,⟨⟨(R Z590 u11 11),(R Z6973 u85 85),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7545,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3037,Z4314⟩,⟨⟨(R Z1014 u52 52),(R Z7123 u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1977,(R Z7681 u85 85),Z1977,Z1977⟩,Z3328,Z4662⟩,⟨⟨(R u32 Z1212 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u110 Z2326 110),Z3632,Z5506⟩⟩,⟨⟨⟨Z329,Z6868,Z329,Z329⟩,⟨(R (R Z1518 u85 85) u89 89),Z7459,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u119 (R Z2834 u115 115) 119),Z4014⟩,⟨⟨(R Z670 u73 73),Z6998,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u51 Z1771 51),(R Z7585 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z3105,Z4370⟩,⟨⟨Z1044,Z7172,Z1044,Z1044⟩,⟨(R u48 Z2048 48),(R Z7705 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3395,Z4806⟩,⟨⟨(R u9 Z1260 9),(R Z7265 u74 74),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 (R u110 Z2386 110) 112),Z3668,Z6297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24727 ok24727)
